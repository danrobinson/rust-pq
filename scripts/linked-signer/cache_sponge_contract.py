"""Bind the public SHAKE call trace to both decoded permutation implementations."""
from functools import lru_cache
from pathlib import Path
import re
import subprocess

from absorb import verify as check_absorb
from bulk import decode as decode_blocks
from cache_single import decode as decode_single
from check import certificate
from finish import verify as check_finish
from image import require


LEAN = Path(__file__).resolve().parents[2]/'lean'


def audit(proof,*names):
    report = subprocess.run(['lake','env','lean','--stdin'],cwd=LEAN,input=proof,text=True,
                            capture_output=True)
    require(report.returncode==0,report.stdout[-4000:]+report.stderr[-1000:])
    for name in names:
        match = re.search(r"^'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]$",report.stdout,re.M)
        require(match and set(match[1].split(', '))<={'propext','Quot.sound','Classical.choice'},
                'missing or nonstandard axioms in '+name)


@lru_cache(maxsize=1)
def sponge_primitives(image):
    subprocess.run(['lake','build','Spec.AppleShakeDigest','Spec.ArmSha3Binary','Spec.ArmRateBlocks'],
                   cwd=LEAN,check=True,stdout=subprocess.DEVNULL)
    check_finish(image,b'4sha36single')
    require(check_absorb(image,b'4sha36single')>0,'missing linked absorb transitions')
    audit(certificate(*decode_blocks(image),bulk=True),'LinkedArmBulk.blocks_eq')
    return certificate(*decode_single(image),single=True)


@lru_cache(maxsize=1)
def certified_single(image):
    proof = 'import Spec.AppleShakeDigest\n'+sponge_primitives(image)
    audit(proof,'LinkedArmSingle.permutation_eq')


@lru_cache(maxsize=4)
def certify_digest(image,randomizer_fields,digest_fields):
    """Use only the field identities established at the live native absorb calls."""
    variables = {'prf':'prf','rand':'rand','seed':'seed','root':'root','R':'r',
                 'domain':'(toByte 0 1 ++ toByte ctx.length 1)','ctx':'ctx','msg':'msg'}
    def fields(trace):
        return '['+', '.join(variables[tag] for tag in trace)+']'
    theorem = '''
namespace LinkedArmSingle
open Spec Spec.Keccak LinkedArm.Digest
theorem publicDigest (scratch : Lane → Spec.ArmSha3Binary.Registers)
    (absorb : State × Nat → Bytes → State × Nat)
    (step : ∀ pre field : Bytes, field.length < 2^63 →
      (pre.foldl feed initial).1.size = 25 → (pre.foldl feed initial).2 < 136 →
      absorb (pre.foldl feed initial) field = (pre ++ field).foldl feed initial)
    (p : Params) (hf : p.family = .shake) (hn : p.n ≤ 136) (hm : p.m ≤ 136)
    (prf rand seed root ctx msg : Bytes)
    (kp : prf.length = p.n) (kr : rand.length = p.n) (ks : seed.length = p.n)
    (kt : root.length = p.n) (cc : ctx.length ≤ 255) (mc : msg.length < 2^63) :
    let finish := finishWith (linkedConstants.foldl (machineRound scratch))
    let r := finish (PRF_FIELDS.foldl absorb initial) p.n
    let h := finish (HASH_FIELDS.foldl absorb initial) p.m
    (r,h) = (PRFmsg p prf rand (withContext msg ctx),
      Hmsg p (PRFmsg p prf rand (withContext msg ctx)) seed root (withContext msg ctx)) := by
  dsimp only
  have dom : (toByte 0 1 ++ toByte ctx.length 1).length = 2 := by simp [toByte]
  have valid : ∀ b ∈ PRF_FIELDS, b.length < 2^63 := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h|h|h|h|h <;> subst b <;> omega
  rw [(hashFields_eq _ (fun a => permutation_eq a scratch) _ step _ valid _ hn).2]
  have rsize := shake256_length PRF_FIELDS.flatten p.n
  have bounded (r : Bytes) (nr : r.length = p.n) : ∀ b ∈ HASH_FIELDS, b.length < 2^63 := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h|h|h|h|h|h <;> subst b <;> omega
  rw [(hashFields_eq _ (fun a => permutation_eq a scratch) _ step _ (bounded _ rsize) _ hm).2]
  simp only [PRFmsg,Hmsg,hf,withContext,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.append_assoc]
#print axioms publicDigest
end LinkedArmSingle
'''
    proof = 'import Spec.AppleShakeDigest\n'+sponge_primitives(image)+theorem.replace(
        'PRF_FIELDS',fields(randomizer_fields)).replace('HASH_FIELDS',fields(digest_fields))
    audit(proof,'LinkedArmSingle.permutation_eq','LinkedArmSingle.publicDigest')
