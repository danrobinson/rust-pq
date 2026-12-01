#!/usr/bin/env python3
"""Link cached signing to both scalar verifiers extracted for each portable target."""
import argparse
from pathlib import Path
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE / 'check-cache-endtoend.py'))
facade, LEAN = shared['facade'], shared['LEAN']
HOSTED, SERIAL = facade['PORTABLE_HOSTS'], facade['PORTABLE_TARGETS']
AXIOMS = '[propext, Classical.choice, Quot.sound]'


def extract_verifiers(target, scratch, features):
    extract = shared['extract_target']
    sha2 = extract(target, scratch / 'sha2', ('crate::slh::slh_verify',), (), features=features)
    shake = extract(target, scratch / 'shake', ('crate::shake::api::verify',), (), features=features)
    parse = shared['generated_declarations']
    installed = parse(LEAN.parent / 'lean/Slhdsa/Types.lean', 'slhdsa')
    installed.update(parse(LEAN / 'Segmented/Types.lean', 'SegmentedRust'))
    installed.update(parse(LEAN / 'Segmentedapi/Types.lean', 'SegmentedApiRust'))
    for package in (sha2, shake):
        actual = parse(package / 'Types.lean', 'CacheopsRust', strict=True)
        missing = sorted(name for name, decl in actual.items() if installed.get(name) != decl)
        if missing:
            raise ValueError(f'{target}: unmatched verifier types {missing}')
        if list(package.glob('*External*')):
            raise ValueError(f'{target}: {package.parent.name} verifier reached an opaque dependency')
    return sha2, shake


def check(target, scratch, features):
    sha2, shake = extract_verifiers(target, scratch, features)
    body = facade['common']['body']
    if features == 'parallel':
        round_trip = '''def round_trip {N : Usize} (runtime : CacheRuntime N)
    (p : CacheopsRust.params.Params) (pn : PN (CacheopsRust.toSlhParams p) N) :=
  (portable_parallelSigningSessionsWith runtime p pn (verifier N) (verifier_correct N)).2.2'''
    else:
        round_trip = '''def round_trip {N : Usize} (eager : Bool)
    (p : CacheopsRust.params.Params) (pn : PN (CacheopsRust.toSlhParams p) N) :=
  PortableSession.CacheopsRust.Public.scalar_keygen_sign_verify_using
    eager (verifier N) (verifier_correct N) p pn'''
    source = f'''import Parallel.CacheParallelSession
import Cachepath.PlatformPortable
open Aeneas Aeneas.Std Result ControlFlow Error slhdsa
open CacheopsRust.Public CacheopsRust.cache.parallelSign CacheopsRust.NativeSession
open slhdsa.cache.endtoend
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
namespace FreshSha2
abbrev slh.message.MessageHash := SegmentedRust.slh.message.MessageHash
abbrev slh.message.Sha256 := SegmentedApiRust.slh.message.Sha256
abbrev slh.message.Sha512 := SegmentedApiRust.slh.message.Sha512
{body(sha2 / 'Funs.lean', 'CacheopsRust')}
end FreshSha2
namespace FreshShake
abbrev shake256.Sponge := ShakeAbsRust.shake256.Sponge
{body(shake / 'Funs.lean', 'CacheopsRust')}
end FreshShake
run_cmd do
  Lean.Elab.Command.liftCoreM <| PlatformProof.bindEntry
    `PortableMessage.slhdsa.SegmentedApi.verify_spec
    `PortableMessage.slhdsa.SegmentedApi.Program.slh.slh_verify
    `FreshSha2.slh.slh_verify `FreshSha2.slh.slh_verify_fips
  Lean.Elab.Command.liftCoreM <| PlatformProof.bindEntry
    `PortableSegmented.SegmentedPublic.slhdsa.Shake.api_verify_spec
    `PortableSegmented.SegmentedPublic.slhdsa.shake.api.verify
    `FreshShake.shake.api.verify `FreshShake.shake.api.verify_fips
namespace PortableTarget
noncomputable def verifier (N : Usize) : CachedVerifier N
  | .Sha2,p => FreshSha2.slh.slh_verify N (CacheopsRust.toSlhParams p)
  | .Shake,p => FreshShake.shake.api.verify N (CacheopsRust.toSlhParams p)

theorem verifier_correct (N : Usize) : CachedVerifierCorrect (verifier N) := by
  intro family p pn
  cases family
  · exact FreshSha2.slh.slh_verify_fips _ pn
  · exact FreshShake.shake.api.verify_fips _ pn

{round_trip}
end PortableTarget
#print axioms FreshSha2.slh.slh_verify_fips
#print axioms FreshShake.shake.api.verify_fips
#print axioms PortableTarget.round_trip
'''
    path = scratch / 'PortableRoundTrip.lean'
    path.write_text(source)
    result = subprocess.run(['lake', 'env', 'lean', path], cwd=LEAN, capture_output=True, text=True)
    if result.returncode:
        raise ValueError(f'{target}: could not bind the verifier programs\n{result.stdout}{result.stderr}')
    for name in ('FreshSha2.slh.slh_verify_fips', 'FreshShake.shake.api.verify_fips', 'PortableTarget.round_trip'):
        if f"'{name}' depends on axioms: {AXIOMS}" not in result.stdout.splitlines():
            raise ValueError(f'{target}: unexpected axiom audit for {name}\n{result.stdout}')
    print(f'{target} with {features}: both extracted scalar verifiers and cached round trip checked', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', action='append', choices=SERIAL)
    parser.add_argument('--features', choices=('platform-sha2', 'parallel'), default='parallel')
    args = parser.parse_args()
    targets = HOSTED if args.features == 'parallel' else SERIAL
    if args.target and set(args.target) - set(targets):
        parser.error('use platform-sha2 to check the serial cache round trip on bare-metal targets and WebAssembly')
    facade['run'](['lake', 'build', 'Parallel.CacheParallelSession', 'Cachepath.PlatformPortable'], LEAN)
    with tempfile.TemporaryDirectory(prefix='portable-cache-verify-') as work:
        for target in args.target or targets:
            check(target, Path(work) / target, args.features)


if __name__ == '__main__':
    main()
