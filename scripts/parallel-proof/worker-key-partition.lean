namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std ParallelWorkerHeap

def workKeys (d : WorkerSetup.Draft) (forest : Usize) :=
  d.jobs.val.flatMap (fun job => (WorkerSetup.physicalFields d forest.val job).map Prod.fst)

/-- A split metadata record owns the final authentication field assembled by
the reducer; its children live in the separate split table. -/
def terminalKeys (d : WorkerSetup.Draft) :=
  d.fors_split_meta.val.map (fun m =>
    d.xmss_slot_count.val+d.leaf_pk_count.val+(m.tree.val*(1+specialization.p.a.val)+(m.height.val+1)))

private theorem planned_key {d : WorkerSetup.Draft} (forest : Usize) {k position}
    (owns : Planned d k position) :
    flattened d.xmss_slot_count.val d.leaf_pk_count.val forest.val k∈workKeys d forest := by
  obtain ⟨job,mem,row⟩ := owns
  apply List.mem_flatMap.mpr
  refine ⟨job,mem,?_⟩
  let flat := flattened d.xmss_slot_count.val d.leaf_pk_count.val forest.val
  have keys : (positions d job).map (fun row => flat row.1) = (WorkerSetup.physicalFields d forest.val job).map Prod.fst := by
    cases kind : job.kind <;>
      simp [flat,WorkerSetup.physicalFields,WorkerSetup.destination,_root_.slhdsa.WorkerSetup.Destination.slots,
        positions,kind,flattened,List.range_succ_eq_map,List.map_flatMap,List.flatMap_map,List.map_map,
        Function.comp_def,Nat.add_assoc]
    all_goals simp only [List.map_eq_flatMap]
  rw [←keys]
  exact List.mem_map.mpr ⟨_,row,rfl⟩

/-- Covering every physical and terminal slot with exactly as many emitted
destinations proves the complete per-ticket store list is duplicate-free.
This includes multiple stores made by one grouped ticket. -/
theorem partition_of_key_count {d : WorkerSetup.Draft} {tree : U64} {leaf : U32} (forest : Usize)
    (owns : DraftOwnership d tree leaf) (allocated : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (count : (workKeys d forest).length+d.fors_split_meta.val.length=
      d.xmss_slot_count.val+d.leaf_pk_count.val+forest.val+d.fors_split_count.val) :
    (List.range (d.xmss_slot_count.val+d.leaf_pk_count.val+forest.val+d.fors_split_count.val)).Perm
      (workKeys d forest++terminalKeys d) := by
  let x := d.xmss_slot_count.val
  let l := d.leaf_pk_count.val
  let stride := 1+specialization.p.a.val
  let augmented := workKeys d forest++terminalKeys d
  let n := x+l+forest.val+d.fors_split_count.val
  have covers : List.range n⊆augmented := by
    intro i mem
    have hi := List.mem_range.mp mem
    change i∈workKeys d forest++terminalKeys d
    by_cases xm : i<x
    · obtain ⟨_,owner⟩ := owns.allXmss i xm
      exact List.mem_append_left _ (planned_key forest owner)
    by_cases ll : i<x+l
    · have h : i-x<d.leaf_pk_count.val := by change i-x<l;omega
      have key := planned_key forest (owns.leaves _ h)
      change x+(i-x)∈workKeys d forest at key
      exact List.mem_append_left _ (by simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt xm)] using key)
    by_cases direct : i<x+l+forest.val
    · let pos := i-(x+l)
      let t := pos/stride
      let c := pos%stride
      have positive : 0<stride := by dsimp [stride];omega
      have treeBound : t<specialization.p.k.val := (Nat.div_lt_iff_lt_mul positive).mpr (by
        change i-(x+l)<specialization.p.k.val*(1+specialization.p.a.val);rw [←allocated];omega)
      have level : c≤specialization.p.a.val := by
        have h : c<stride := Nat.mod_lt pos positive
        change c<1+specialization.p.a.val at h
        omega
      have index : x+l+(t*stride+c)=i := by
        have exactPos : t*stride+c=pos := by simpa only [Nat.mul_comm] using Nat.div_add_mod pos stride
        rw [exactPos];dsimp [pos];omega
      rcases owns.fors t treeBound c level with owner|⟨record,member,tr,height,_⟩
      · have key := planned_key forest owner
        change x+l+(t*stride+c)∈workKeys d forest at key
        exact List.mem_append_left _ (index ▸ key)
      · apply List.mem_append_right
        exact List.mem_map.mpr ⟨record,member,by change x+l+(record.tree.val*stride+(record.height.val+1))=i; rwa [tr,←height]⟩
    · have h : i-(x+l+forest.val)<d.fors_split_count.val := by change i< x+l+forest.val+d.fors_split_count.val at hi;omega
      obtain ⟨_,owner⟩ := owns.allSplit _ h
      have key := planned_key forest owner
      change x+l+forest.val+(i-(x+l+forest.val))∈workKeys d forest at key
      exact List.mem_append_left _ (by simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt direct)] using key)
  have exactSize : augmented.length≤(List.range n).length := by
    simpa [augmented,terminalKeys,n,x,l] using count.le
  exact (List.subperm_of_subset List.nodup_range covers).perm_of_length_le exactSize

theorem distinct_of_key_count {d : WorkerSetup.Draft} {tree : U64} {leaf : U32} (forest : Usize)
    (owns : DraftOwnership d tree leaf) (allocated : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (count : (workKeys d forest).length+d.fors_split_meta.val.length=
      d.xmss_slot_count.val+d.leaf_pk_count.val+forest.val+d.fors_split_count.val) :
    (workKeys d forest).Nodup := by
  have perm := partition_of_key_count forest owns allocated count
  exact (perm.nodup_iff.mp List.nodup_range).sublist (List.prefix_append _ _).sublist

/-- All allocated physical cells are covered exactly once by the production
workers and reducer, for each successful FIPS planner policy. -/
theorem prepared_key_partition {N : Usize} (d : WorkerSetup.Draft) (forest : Usize) (md : Slice U8)
    (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy) (pn : _root_.slhdsa.PN specialization.p N)
    (below : leaf.val<2^specialization.p.hp.val)
    (length : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (allocated : forest.val=specialization.p.k.val*(1+specialization.p.a.val))
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=Result.ok (some (pol,d))) :
    (List.range (d.xmss_slot_count.val+d.leaf_pk_count.val+forest.val+d.fors_split_count.val)).Perm
      (workKeys d forest++terminalKeys d) := by
  have tickets := prepared_ticket_ownership d forest md tree leaf pol pn below length allocated built
  have owns := prepared_ownership d tree leaf pol md pn length below built tickets
  exact partition_of_key_count forest owns allocated (prepared_key_count d forest md tree leaf pol built pn below allocated)

end slhdsa.WorkerEffects
#print axioms NativeSigner.slhdsa.WorkerEffects.distinct_of_key_count
#print axioms NativeSigner.slhdsa.WorkerEffects.partition_of_key_count
#print axioms NativeSigner.slhdsa.WorkerEffects.prepared_key_partition
