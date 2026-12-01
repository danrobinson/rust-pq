import Parallel.PoolProgress
import Parallel.WorkerPoolRuntime

namespace ParallelWorkerPool
open ParallelPool ParallelPool.Borrow ParallelPool.Lease ParallelPool.Publication
open ParallelWorkerInterleave

/-- A helper contributes its observed job only after the publication protocol
has admitted it to read the cell. The caller contributes its own callback. -/
def currentParticipants (epochs : (e : Nat) → Epoch e) (e : Nat) (object : Nat → Object)
    (cb : Program H A) (trace : Nat → Nat → State) (seen : Fin (epochs e).workers → Nat → Option Write)
    (time : Nat) :=
  participants object e (epochs e).workers cb fun w =>
    if (trace w time).1=.reading then seen w time else none

/-- On fair per-helper publication traces, there is a common time after which
every participant resolves to the installed callback. The memory visibility
contract is needed only at a read. Before that instant the helper can still
be parked or contending for the dispatch mutex. -/
theorem fair_dispatch {H A : Type} (epochs : (e : Nat) → Epoch e) (co : Coherent epochs)
    (e : Nat) (object : Nat → Object) (cb : Program H A) (trace : Nat → Nat → State)
    (seen : Fin (epochs e).workers → Nat → Option Write)
    (schedule : ∀ w<(epochs e).workers, Schedule (trace w))
    (fair : ∀ w<(epochs e).workers, Fair (trace w))
    (visible : ∀ (w : Fin (epochs e).workers) t,(trace w t).1=.reading → Visible epochs (.copyJob e w) (seen w t)) :
    ∃ k,∀ t≥k,currentParticipants epochs e object cb trace seen t =
      some (List.replicate ((epochs e).workers+1) cb) := by
  obtain ⟨k,reading⟩ := all_fair_readers (epochs e).workers trace schedule fair
  refine ⟨k,?_⟩
  intro t later
  apply exact_callbacks epochs co object e cb
  intro w
  have ready := reading t later w w.isLt
  simpa only [ready,ite_true] using visible w t ready

end ParallelWorkerPool
