/-- The scalar low ticket publishes the secret and each path sibling at
its FIPS column, in the same physical FORS table read by the reducer. -/
theorem scalar_low_fips_rows {N : Usize} (draft : WorkerSetup.Draft) (forest : Usize)
    (addr : address.Adrs) (sk seed : Array U8 N) (item : shake.slh.parallel.WorkItem)
    (tree low : U32) (kind : item.kind = .ForsTreeLow tree low) (hp : _root_.slhdsa.PN specialization.p N)
    (dom : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress addr))
    (count : draft.fors_indices.length≤35) (treeLive : tree.val<draft.fors_indices.length)
    (digitLive : draft.fors_indices.val[tree.val]!.val<2^specialization.p.a.val)
    (height : low.val≤specialization.p.a.val) (fits : tree.val*draft.fors_stride.val+low.val < forest.val) :
    ∃ secret : Array U8 N, ∃ rows : Nat → Array U8 N,
      _root_.slhdsa.bytes secret.val = Spec.forsSkGen (_root_.slhdsa.Shake.params specialization.p)
        (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr))
        (_root_.slhdsa.ParallelLowFors.absolute draft.fors_indices specialization.p.a tree.val) ∧
      (∀ j<low.val, _root_.slhdsa.bytes (rows j).val = Spec.forsNode (_root_.slhdsa.Shake.params specialization.p)
        (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.ForsDriver.sibling draft.fors_indices.slice specialization.p.a tree.val j)
        j (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr))) ∧
      ∀ fuel>low.val, (physicalRowJob draft forest addr sk seed item).receipt fuel =
        ok (directRow (tree.val*draft.fors_stride.val) secret ::
          (List.range' 0 low.val).flatMap (fun j => [directRow (tree.val*draft.fors_stride.val+1+j) (rows j)]),()) := by
  let a := specialization.p.a
  change low.val≤a.val at height
  have ha : a.val≤14 := hp.valid.a_le
  let digit := draft.fors_indices.val[tree.val]!
  have read := _root_.slhdsa.spec_imp_exists (alloc.vec.Vec.index_usize_spec draft.fors_indices
    (UScalar.cast .Usize tree) (by rwa [U32.cast_Usize_val_eq]))
  obtain ⟨got,getDigit,eq⟩ := read
  have valueEq : got=digit := by simpa [digit,U32.cast_Usize_val_eq,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem treeLive] using eq
  subst got
  have room : tree.val*2^a.val+digit.val≤U32.max := by
    have size := Nat.mul_le_mul (show tree.val≤35 by omega) (Nat.pow_le_pow_right (by decide : 0<2) ha)
    have limit := Nat.pow_le_pow_right (by decide : 0<2) ha
    change digit.val<2^a.val at digitLive
    rw [U32.max_eq]; omega
  obtain ⟨pos,calculated,pv⟩ := _root_.slhdsa.spec_imp_exists (ParallelWorkerScalarLow.secret_index_spec tree a digit (by omega) room)
  obtain ⟨shifted,shift,added⟩ := ParallelWorkerScalarLow.secret_intermediate tree a digit pos calculated
  obtain ⟨secret,secretes,secretValue⟩ := _root_.slhdsa.WorkerCrypto.secret_value hp sk seed (nativeAddress addr) pos
  have cap : forest.val ≤ Usize.max := by scalar_tac
  obtain ⟨base,computedBase,bv⟩ := _root_.slhdsa.spec_imp_exists (UScalar.mul_spec
    (x:=UScalar.cast .Usize tree) (y:=draft.fors_stride) (by rw [U32.cast_Usize_val_eq,UScalar.max_USize_eq]; omega))
  rw [U32.cast_Usize_val_eq] at bv
  have valid (j : U32) (live : j.val<low.val) :
      ∃ pos row, ParallelWorkerScalarLow.index digit a tree j = ok pos ∧
        shake.fors.fors_node sk pos j seed addr = ok row ∧
        _root_.slhdsa.bytes row.val = Spec.forsNode (_root_.slhdsa.Shake.params specialization.p)
          (_root_.slhdsa.bytes sk.val) (sibling draft.fors_indices a j tree.val) j.val
          (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr)) := by
    have below : j.val<a.val := by omega
    have indexEq : sibling draft.fors_indices a j tree.val=ParallelWorkerScalarLow.sibling tree.val a.val j.val digit.val :=
      _root_.slhdsa.ForsDriver.sibling_local _ _ _ _ below
    have bounded := sibling_room draft.fors_indices a j tree.val ha below count treeLive digitLive
    have small := Nat.le_mul_of_pos_right (sibling draft.fors_indices a j tree.val + 1) (Nat.two_pow_pos j.val)
    obtain ⟨i,call,num⟩ := _root_.slhdsa.spec_imp_exists (ParallelWorkerScalarLow.index_spec digit a tree j (by omega)
      (by omega) (by rw [←indexEq,U32.max_eq]; omega))
    obtain ⟨row,hashed,bytes⟩ := _root_.slhdsa.WorkerCrypto.node_value hp sk seed (nativeAddress addr) dom i j (by omega)
      (by simpa only [num,←indexEq] using bounded)
    rw [show _root_.slhdsa.WorkerCrypto.Config.p=specialization.p from rfl,num,←indexEq] at bytes
    exact ⟨i,row,call,hashed,bytes⟩
  let asWord (j : Nat) : U32 := ⟨BitVec.ofNat 32 j⟩
  have asVal (j : Nat) (live : j<low.val) : (asWord j).val=j :=
    Nat.mod_eq_of_lt (by change j<4294967296; omega)
  let rows (j : Nat) := if live : j<low.val then
    (valid (asWord j) (by rwa [asVal j live])).choose_spec.choose else Array.repeat N 0#u8
  have rowLaw (j : U32) (live : j.val < low.val) : ∃ pos,
      ParallelWorkerScalarLow.index digit a tree j=ok pos ∧ shake.fors.fors_node sk pos j seed addr=ok (rows j.val) ∧
      _root_.slhdsa.bytes (rows j.val).val=Spec.forsNode (_root_.slhdsa.Shake.params specialization.p)
        (_root_.slhdsa.bytes sk.val) (sibling draft.fors_indices a j tree.val) j.val
        (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress addr)) := by
    have same : asWord j.val=j := UScalar.eq_of_val_eq (asVal _ live)
    unfold rows
    simp only [dite_eq_left live]
    simp only [same]
    exact ⟨_,(valid _ live).choose_spec.choose_spec⟩
  rw [show _root_.slhdsa.WorkerCrypto.Config.p = specialization.p from rfl] at secretValue
  refine ⟨secret,rows,by simpa only [pv,a,digit,ParallelLowFors.absolute] using secretValue,?_,?_⟩
  · intro j hj
    obtain ⟨_,_,_,value⟩ := rowLaw (asWord j) (by rwa [asVal j hj])
    simpa only [sibling,asVal j hj] using value
  · intro fuel enough
    have forestSlot (i : Usize) (fit : i.val < forest.val) :=
      index_physical N .forsDirect _ (fun _ => rfl) forest i fit
    have loopRows : (receipted.dispatch_loop0 ⟨0#u32,low⟩ a addr sk seed
        (physicalTable N .forsDirect _ (fun _ => rfl) forest) tree digit base).receipt fuel =
        ok ((List.range' 0 low.val).flatMap (fun j => [directRow (base.val+1+j) (rows j)]),()) := by
      apply range_receipt (emit:=fun j => [directRow (base.val+1+j) (rows j)]) (bound:=0) (limit:=low)
      · intro it stop lt
        obtain ⟨⟨tag,next⟩,advance,rfl,inc,ends⟩ := _root_.slhdsa.spec_imp_exists
          (core.iter.range.IteratorRange.next_U32_some_spec it (by rwa [stop]))
        obtain ⟨i,calculation,hashed,_⟩ := rowLaw it.start lt
        obtain ⟨q,pow,start,eqQ,eqPow,eqStart,eqPos⟩ := ParallelWorkerScalarLow.intermediate _ _ _ _ _ calculation
        obtain ⟨off,addOne,ov⟩ := _root_.slhdsa.spec_imp_exists (UScalar.add_spec (x:=base) (y:=1#usize)
          (by rw [UScalar.max_USize_eq]; change _+1≤_; omega))
        obtain ⟨slot,add,sv⟩ := _root_.slhdsa.spec_imp_exists (UScalar.add_spec (x:=off) (y:=UScalar.cast .Usize it.start)
          (by rw [UScalar.max_USize_eq,U32.cast_Usize_val_eq,ov]; change _+1+_≤_; omega))
        have location : slot.val=base.val+1+it.start.val := by rw [sv,ov,U32.cast_Usize_val_eq]; rfl
        refine ⟨next,inc,ends.trans stop,fun _ _ => ?_⟩
        simp only [receipted.dispatch_loop0.body,advance,receipt_lift_bind,lift,bind_tc_eq,bind_ok,
          eqQ,eqPow,eqStart,eqPos,hashed,addOne,add,forestSlot slot (by omega),receipt_set_then,
          receipt_lift_return,location,directRow]
        rfl
      · intro it stop past _ _
        obtain ⟨⟨tag,next⟩,advance,rfl,_⟩ := _root_.slhdsa.spec_imp_exists
          (core.iter.range.IteratorRange.next_U32_none_spec it (by rwa [stop]))
        simp [receipted.dispatch_loop0.body,advance,receipt_lift_bind,receipt_lift_return]
      · rfl
      · simpa using enough
      · exact Nat.zero_le _
    have sameDigit : digit = draft.fors_indices.val[tree.val] := by simp [digit,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem treeLive]
    simp only [a,sameDigit] at shift added loopRows
    unfold physicalRowJob
    simp only [receipted.dispatch,kind,lift,receipt_lift_bind,bind_tc_eq,bind_ok,
      alloc.vec.Vec.index_slice_index,getDigit,computedBase,shift,added,shake.fors.fors_sk_gen,secretes]
    have firstSlot := forestSlot base (by omega)
    rw [alloc.vec.Vec.index_slice_index] at firstSlot
    simp only [firstSlot,bind_ok,receipt_set_then,loopRows,bind_ok]
    simp [directRow,bv,shift,added,secretes,loopRows,sameDigit]
    exact congrArg (fun i => (List.range' 0 low.val).flatMap (fun j => [directRow (i+1+j) (rows j)])) bv
