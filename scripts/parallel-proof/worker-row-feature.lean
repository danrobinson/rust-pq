namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result

/-- The hardware condition of every grouped ticket follows from the same probe
whose successful result selected its production planning path. -/
theorem prepared_row_features {N} (p : params.Params) (valid : _root_.slhdsa.PN (nativeParams p) N)
    (md : Slice U8) (tree : U64) (leaf : U32) (bound : leaf.val<2^p.hp.val)
    (pol : WorkerSetup.Policy) (d : WorkerSetup.Draft)
    (built : WorkerSetup.prepare N p md tree leaf=ok (some (pol,d))) :
    ∀ item∈d.jobs.val, RowFeature item := by
  TARGET_PROOF

end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.prepared_row_features
