namespace slhdsa.WorkerSetup
open Aeneas Aeneas.Std Result ControlFlow
set_option maxHeartbeats 500000

/-- Charge each newly issued ticket to one strictly advancing iterator step. -/
private theorem iteration_budget {I S : Type} {body : I × S → Result (ControlFlow (I × S) S)}
    (remaining : I → Nat) (valid : I → Prop) (size : S → Nat) (unit : Nat)
    (step : ∀ i s, valid i → ∀ flow, body (i,s)=ok flow →
      match flow with
      | .done out => size out≤size s
      | .cont (j,out) => valid j ∧ remaining j<remaining i ∧ size out≤size s+unit)
    (i s out) (hi : valid i) (ran : loop body (i,s)=ok out) : size out≤size s+remaining i*unit := by
  apply loop_normal body (fun q => remaining q.1)
    (fun q => valid q.1 ∧ size q.2+remaining q.1*unit≤size s+remaining i*unit)
    (fun out => size out≤size s+remaining i*unit) _ _ _ _ ran
  · rintro ⟨it,st⟩ ⟨good,budget⟩ flow run
    dsimp only at budget
    have charge := step it st good flow run
    cases flow with
    | done out => dsimp only at charge ⊢;omega
    | cont next =>
      obtain ⟨j,out⟩ := next
      obtain ⟨valid',drop,add⟩ := charge
      have mul := Nat.mul_le_mul_right unit (show remaining j+1≤remaining it from drop)
      rw [Nat.add_mul,Nat.one_mul] at mul
      exact ⟨⟨valid',by dsimp only;omega⟩,drop⟩
  · exact ⟨hi,by rfl⟩

private theorem push_length {T : Type} {jobs next : alloc.vec.Vec T} {job}
    (pushed : alloc.vec.Vec.push jobs job=ok next) : next.val.length=jobs.val.length+1 := by
  simp only [push_normal _ _ _ pushed,List.length_append,List.length_cons,List.length_nil]

private theorem saturating_delta (x y : U32) : (core.num.U32.saturating_sub x y).val=x.val-y.val := by
  change (0 ⊔ (x.val-y.val)) % 2^32 = _
  have h : x.val < 2^32 := x.bv.isLt
  rw [Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt (by omega)]

private theorem chunk_budget (j sub sp : U32) (n : Usize)
    (small : j.val<14) (delta : sp.val=j.val-sub.val) (made : 1#usize <<< sp=ok n) : n.val≤16384 := by
  rw [count_value j sub sp n small delta made]
  exact Nat.pow_le_pow_right (by decide) (show j.val-sub.val≤14 by omega)
