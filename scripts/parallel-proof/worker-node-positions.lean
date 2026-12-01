namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std ParallelWorkerHeap
noncomputable section
local instance : Inhabited address.Adrs := ⟨⟨0#u32,0#u64,0#u32,0#u32,0#u32,0#u32⟩⟩

/-- A hash's public position in the signature tree, independent of its byte value. -/
inductive NodePosition
  | xmss (base : Spec.Adrs) (index height : Nat)
  | fors (index height : Nat)
  | secret (index : Nat)

def positionField (p : _root_.slhdsa.params.Params) (choices : alloc.vec.Vec U32) (t : Nat) : Nat → NodePosition
  | 0 => .secret (_root_.slhdsa.ParallelLowFors.absolute choices p.a t)
  | j+1 => .fors (_root_.slhdsa.ForsDriver.sibling choices.slice p.a t j) j

def positions (d : WorkerSetup.Draft) (item : shake.slh.parallel.WorkItem) : List (Key × NodePosition) :=
  let xnode := fun (l : U16) (i z : Nat) => NodePosition.xmss (_root_.slhdsa.adrsS (nativeAddress d.layers1.val[l.val]!.1)) i z
  let field := positionField specialization.p d.fors_indices
  let path := fun t j => _root_.slhdsa.ForsDriver.sibling d.fors_indices.slice specialization.p.a t j
  let direct := fun t c => Key.forsDirect (t*d.fors_stride.val+c)
  match item.kind with
  | .XmssSubtree l i z s => [(.xmssSlots s.val,xnode l i.val z.val)]
  | .XmssLeafPk l => [(.leafPks l.val,xnode l d.layers1.val[l.val]!.2.val 0)]
  | .ForsNodeDirect i z s => [(.forsDirect s.val,.fors i.val z.val)]
  | .ForsNodeSplit i z s => [(.forsSplit s.val,.fors i.val z.val)]
  | .ForsTreeLow t low => [(direct t.val 0,field t.val 0)] ++
      (List.range low.val).flatMap (fun j => [(direct t.val (j+1),field t.val (j+1))])
  | .ForsShakeLow first active low =>
    let column := fun c => (List.range active.val).flatMap fun l => [(direct (first.val+l) c,field (first.val+l) c)]
    column 0 ++ (List.range low.val).flatMap (fun j => column (j+1))
  | .ForsShakeDirect f n z => (List.range n.val).flatMap fun l =>
    [(direct (f.val+l) (1+z.val),.fors (path (f.val+l) z.val) z.val)]
  | .ForsShakeSplit f n h sub chunk base chunks => (List.range n.val).flatMap fun l =>
    [(.forsSplit (base.val+l*chunks.val+chunk.val),.fors (path (f.val+l) h.val*2^(h.val-sub.val)+chunk.val) sub.val)]

def Planned (d : WorkerSetup.Draft) (k : Key) (n : NodePosition) := ∃ job∈d.jobs.val,(k,n)∈positions d job

end
end slhdsa.WorkerEffects
