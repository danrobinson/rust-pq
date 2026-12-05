import Paired.Funs
import Slhdsa.Proofs.Hw512.Compress
open Aeneas Aeneas.Std Result
namespace slhdsa.H512.Paired

local instance : Inhabited V64 := inferInstanceAs (Inhabited Arm.V2)

def state (v : Array V64 4#usize) (w : Array V64 8#usize) : KState :=
  ⟨v.val[0]!, v.val[1]!, v.val[2]!, v.val[3]!, w.val⟩

private theorem read_reg {n : Usize} (a : Array V64 n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i = ok (a.val[i.val]!) := by
  have hi : i.val < a.val.length := by simpa using h
  unfold Array.index_usize
  rw [Array.getElem?_Usize_eq, getElem?_pos a.val i.val hi, getElem!_pos a.val i.val hi]

@[step] theorem lane_spec (hw : Arm.haveSha512 = true) (round : Usize) (v : Array V64 4#usize)
    (w : Array V64 8#usize) (k : V64) (hi : round.val < 40) (hk : k = vOf2 Spec.SHA512.K (2*round.val)) :
    PairedRust.sha512.paired.lane_step round v w k ⦃ v' w' => state v' w' = kstep (state v w) round.val ⦄ := by
  unfold PairedRust.sha512.paired.lane_step
  simp (disch := decide) only [read_reg, bind_ok, PairedRust.sha512.hw.arm.add,
    PairedRust.sha512.hw.arm.ext1, PairedRust.sha512.hw.arm.sha512h, PairedRust.sha512.hw.arm.sha512h2,
    PairedRust.sha512.hw.arm.sha512su0, PairedRust.sha512.hw.arm.sha512su1,
    wr512_add hw, wr512_ext1 hw, wr512_sha512h hw, wr512_sha512h2 hw,
    wr512_sha512su0 hw, wr512_sha512su1 hw, bind_ok]
  step*
  · rename_i h
    have small : round.val < 32 := by scalar_tac
    simp only [state, kstep, small, ↓reduceIte, *, Array.set_val_eq, ← getElem!_pos]
    congr 1
    exact set_val' w i (round.val % 8) i_post _
  · rename_i h
    have large : ¬round.val < 32 := by scalar_tac
    simp only [state, kstep, large, ↓reduceIte, *, ← getElem!_pos]
    rfl

open PairedRust.sha512.paired
def lane (s : PairedRust.sha512.paired.Lane) := state s.state s.schedule

local instance : Inhabited Lane := ⟨⟨default, default⟩⟩

/-! ## One step in every lane

`rounds_lanes` expands the same loop forty times, once for each step. Aeneas
emits forty loop definitions that differ only in the literal step index.
`stepLoop` is that loop with the index as an argument. -/

/-- The body of the loop of step `I`. -/
def stepBody (I : Usize) {K : Usize} (k : V64) (lanes : Array Lane K) (l : Usize) :
    Result (ControlFlow ((Array Lane K) × Usize) (Array Lane K)) := do
  if l < K
  then
    let (lane, index_mut_back) ← Array.index_mut_usize lanes l
    let (a, a1) ← lane_step I lane.state lane.schedule k
    let l1 ← l + 1#usize
    let a2 := index_mut_back { state := a, schedule := a1 }
    ok (ControlFlow.cont (a2, l1))
  else ok (ControlFlow.done lanes)

/-- The loop of step `I`. -/
def stepLoop (I : Usize) {K : Usize} (lanes : Array Lane K) (k : V64) (l : Usize) :
    Result (Array Lane K) :=
  loop (fun (lanes1, l1) => stepBody I k lanes1 l1) (lanes, l)

/-- Step `I` of every lane. -/
theorem stepLoop_spec (hw : Arm.haveSha512 = true) (I : Usize) (hI : I.val < 40) {K : Usize}
    (lanes : Array Lane K) (k : V64) (hk : k = vOf2 Spec.SHA512.K (2*I.val)) :
    stepLoop I lanes k 0#usize ⦃ r => r.val.map lane = lanes.val.map (fun x => kstep (lane x) I.val) ⦄ := by
  unfold stepLoop
  apply loop.spec_decr_nat (measure := fun (p : Array Lane K × Usize) => K.val - p.2.val)
    (inv := fun p => p.2.val ≤ K.val ∧ ∀ j, (p.1.val[j]?).map lane =
      if j < p.2.val then (lanes.val[j]?).map (fun x => kstep (lane x) I.val)
      else (lanes.val[j]?).map lane)
  · rintro ⟨ls, l⟩ ⟨hl, hinv⟩
    simp only at hl hinv
    simp only [stepBody]
    split
    · rename_i hlt
      step as ⟨ln, back, hln, hback⟩
      step with lane_spec hw I ln.state ln.schedule k hI hk as ⟨a, a1, ha⟩
      step as ⟨l1, hl1⟩
      have hlK : l.val < K.val := by scalar_tac
      have hlen : ls.val.length = K.val := by scalar_tac
      have hlen' : lanes.val.length = K.val := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j
      rw [hback, Array.set_val_eq, List.getElem?_set, hl1]
      by_cases hj : l.val = j
      · subst hj
        have h0 := hinv l.val
        rw [if_neg (Nat.lt_irrefl _), List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)] at h0
        simp only [Option.map_some, Option.some.injEq] at h0
        rw [if_pos rfl, if_pos (by omega), if_pos (by omega), List.getElem?_eq_getElem (by omega)]
        simp only [Option.map_some, Option.some.injEq]
        rw [← h0, ← hln]
        exact ha
      · rw [if_neg hj, hinv j]
        by_cases hjl : j < l.val
        · rw [if_pos hjl, if_pos (by omega)]
        · rw [if_neg hjl, if_neg (by omega)]
    · rename_i hge
      have hlK : l.val = K.val := by scalar_tac
      have hlen : ls.val.length = K.val := by scalar_tac
      have hlen' : lanes.val.length = K.val := by scalar_tac
      refine (WP.spec_ok _).mpr ?_
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_map, List.getElem?_map, hinv j]
      by_cases hjl : j < l.val
      · rw [if_pos hjl]
      · rw [if_neg hjl, List.getElem?_eq_none (by omega)]
        rfl
  · exact ⟨by scalar_tac, fun j => by simp⟩

/-- Step `n` of every lane, after steps `0` to `n - 1` from the states `L`. -/
theorem advance (hw : Arm.haveSha512 = true) (I : Usize) (n : Nat) (hn : I.val = n) (hI : n < 40)
    {K : Usize} (L : List KState) (ls : Array Lane K) (kv : V64)
    (hk : kv = vOf2 Spec.SHA512.K (2*n))
    (hs : ls.val.map lane = L.map (fun s => (List.range n).foldl kstep s)) :
    stepLoop I ls kv 0#usize ⦃ r =>
      r.val.map lane = L.map (fun s => (List.range (n+1)).foldl kstep s) ⦄ := by
  subst hn
  apply WP.spec_mono (stepLoop_spec hw I hI ls kv hk)
  intro r hr
  have e : ls.val.map (fun x => kstep (lane x) I.val) =
      (ls.val.map lane).map (fun s => kstep s I.val) := by simp [List.map_map]
  rw [hr, e, hs, List.map_map]
  apply List.map_congr_left
  intro s _
  simp [List.range_succ, List.foldl_append]

/-- One step of `rounds_lanes`: the index arithmetic, the load of the two round
constants, and the loop over the lanes. Only the fact about the lanes after the
step is kept, so the context stays the same size for all forty steps. -/
local macro "lane_group" I:term:max n:num hw:ident hk:ident : tactic => `(tactic| (
  step*
  refine WP.spec_bind (advance $hw $I $n (by simp) (by decide) _ _ _ ?_ (by assumption)) ?_
  · (simp [*, Array.val_to_slice]; try rfl)
  intro x hx
  clear * - $hw $hk hx))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- All forty steps of every lane. -/
theorem rounds_spec (hw : Arm.haveSha512 = true) {K : Usize} (lanes : Array Lane K)
    (k : Array U64 80#usize) (hk : S512.wv k.val = Spec.SHA512.K) :
    rounds_lanes lanes k ⦃ r =>
      r.val.map lane = (lanes.val.map lane).map (fun s => (List.range 40).foldl kstep s) ⦄ := by
  unfold rounds_lanes
  simp only [PairedRust.sha512.hw.arm.load_words, lift, bind_ok]
  have h0 : lanes.val.map lane =
      (lanes.val.map lane).map (fun s => (List.range 0).foldl kstep s) := by simp
  lane_group 0#usize 0 hw hk
  lane_group 1#usize 1 hw hk
  lane_group 2#usize 2 hw hk
  lane_group 3#usize 3 hw hk
  lane_group 4#usize 4 hw hk
  lane_group 5#usize 5 hw hk
  lane_group 6#usize 6 hw hk
  lane_group 7#usize 7 hw hk
  lane_group 8#usize 8 hw hk
  lane_group 9#usize 9 hw hk
  lane_group 10#usize 10 hw hk
  lane_group 11#usize 11 hw hk
  lane_group 12#usize 12 hw hk
  lane_group 13#usize 13 hw hk
  lane_group 14#usize 14 hw hk
  lane_group 15#usize 15 hw hk
  lane_group 16#usize 16 hw hk
  lane_group 17#usize 17 hw hk
  lane_group 18#usize 18 hw hk
  lane_group 19#usize 19 hw hk
  lane_group 20#usize 20 hw hk
  lane_group 21#usize 21 hw hk
  lane_group 22#usize 22 hw hk
  lane_group 23#usize 23 hw hk
  lane_group 24#usize 24 hw hk
  lane_group 25#usize 25 hw hk
  lane_group 26#usize 26 hw hk
  lane_group 27#usize 27 hw hk
  lane_group 28#usize 28 hw hk
  lane_group 29#usize 29 hw hk
  lane_group 30#usize 30 hw hk
  lane_group 31#usize 31 hw hk
  lane_group 32#usize 32 hw hk
  lane_group 33#usize 33 hw hk
  lane_group 34#usize 34 hw hk
  lane_group 35#usize 35 hw hk
  lane_group 36#usize 36 hw hk
  lane_group 37#usize 37 hw hk
  lane_group 38#usize 38 hw hk
  step*
  refine WP.spec_mono (advance hw 39#usize 39 (by simp) (by decide) _ _ _ ?_ (by assumption)) ?_
  · (simp [*, Array.val_to_slice]; try rfl)
  intro r hr
  exact hr

/-! ## Loading a block -/

private theorem beV2_drop (B : Spec.Bytes) (off j : Nat) :
    beV2 (B.drop off) j = beV2 B (off + j) := by
  simp [beV2, Spec.SHA512.word, List.getElem!_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

/-- The eight schedule vectors of the block at `block[off..off + 128]`. -/
@[step] theorem load_spec (hw : Arm.haveSha512 = true) (block : Slice U8) (off : Usize)
    (h : off.val + 128 ≤ block.length) :
    PairedRust.sha512.paired.load_block block off ⦃ r =>
      (r.val : List Arm.V2) = blockVs ((bytes block.val).drop off.val) ⦄ := by
  unfold PairedRust.sha512.paired.load_block
  simp only [PairedRust.sha512.hw.arm.load_be]
  step*
  simp_all [blockVs, beV2_drop]
  rfl

/-! ## The truncated big-endian store -/

def encode (ws : List Spec.SHA512.Word) : List U8 := ws.flatMap fun w => w.toBEBytes.map (fun b => (⟨b⟩ : U8))

private theorem toLEBytes_eq_range : ∀ (n : Nat) (x : BitVec (8 * n)),
    x.toLEBytes = (List.range n).map fun i => BitVec.ofNat 8 (x.toNat >>> (8 * i))
  | 0, x => by
    rw [BitVec.toLEBytes]
    simp only [Nat.mul_zero, Nat.lt_irrefl, ↓reduceIte, List.range_zero, List.map_nil]
  | n + 1, x => by
    rw [BitVec.toLEBytes]
    simp only [show 8 * (n + 1) > 0 by omega, ↓reduceIte]
    have hshr_lt : x.toNat >>> 8 < 2 ^ (8 * n) := by
      have hx := x.isLt
      rw [Nat.shiftRight_eq_div_pow]
      have : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 2 ^ 8 := by rw [← Nat.pow_add]; congr 1
      omega
    have hrec : BitVec.toLEBytes ((x >>> 8).setWidth (8 * (n + 1) - 8)) =
        (List.range n).map fun i => BitVec.ofNat 8 ((x.toNat >>> 8) >>> (8 * i)) := by
      have hw : 8 * (n + 1) - 8 = 8 * n := by omega
      have hcast : BitVec.toLEBytes ((x >>> 8).setWidth (8 * (n + 1) - 8)) =
          BitVec.toLEBytes ((x >>> 8).setWidth (8 * n)) := by
        cases hw; rfl
      rw [hcast, toLEBytes_eq_range n ((x >>> 8).setWidth (8 * n))]
      apply List.map_congr_left
      intro i _
      have : ((x >>> 8).setWidth (8 * n)).toNat = x.toNat >>> 8 := by
        simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hshr_lt]
      rw [this]
    rw [hrec]
    have h0 : x.setWidth 8 = BitVec.ofNat 8 (x.toNat >>> (8 * 0)) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [h0, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    congr 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 2; omega

/-- The bytes the wrapper's model writes for one word are its big-endian bytes. -/
theorem be_word_eq (w : Spec.SHA512.Word) : PairedRust.sha512.hw.arm.be_word w = w.toBEBytes := by
  have hbyte : ∀ k, w.extractLsb' (8 * k) 8 = BitVec.ofNat 8 (w.toNat >>> (8 * k)) := by
    intro k
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb']
  have hr8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [BitVec.toBEBytes, toLEBytes_eq_range 8 w]
  simp only [hr8, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  change [w.extractLsb' (8 * 7) 8, w.extractLsb' (8 * 6) 8, w.extractLsb' (8 * 5) 8,
    w.extractLsb' (8 * 4) 8, w.extractLsb' (8 * 3) 8, w.extractLsb' (8 * 2) 8,
    w.extractLsb' (8 * 1) 8, w.extractLsb' (8 * 0) 8] = _
  rw [hbyte 7, hbyte 6, hbyte 5, hbyte 4, hbyte 3, hbyte 2, hbyte 1, hbyte 0]

theorem be_bytes_eq (v : Arm.V2) : PairedRust.sha512.hw.arm.be_bytes v = encode (vwords2 v) := by
  simp [PairedRust.sha512.hw.arm.be_bytes, encode, vwords2, be_word_eq]

theorem encode_length (ws : List Spec.SHA512.Word) : (encode ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have h8 : w.toBEBytes.length = 8 := by rw [← be_word_eq]; rfl
    simp only [encode, List.flatMap_cons, List.length_append, List.length_map, h8, List.length_cons] at ih ⊢
    omega

theorem encode_append (a b : List Spec.SHA512.Word) : encode (a ++ b) = encode a ++ encode b := by
  simp [encode]

/-- `store_be` on a processor with the instructions. -/
@[step] theorem store_be_spec (hw : Arm.haveSha512 = true) (b : Slice U8) (at' : Usize) (a : V64)
    (h : at'.val + 16 ≤ b.length) :
    PairedRust.sha512.hw.arm.store_be b at' a ⦃ r =>
      r.val = b.val.setSlice! at'.val (encode (vwords2 a)) ⦄ := by
  unfold PairedRust.sha512.hw.arm.store_be
  rw [if_pos hw, if_pos (by scalar_tac)]
  refine (WP.spec_ok _).mpr ?_
  rw [Slice.setSlice!_val]
  exact congrArg _ (be_bytes_eq a)

/-- A write that ends where the list ends. -/
private theorem setSlice_to_end {α : Type} (x s : List α) (i : Nat) (h : i + s.length = x.length) :
    x.setSlice! i s = x.take i ++ s := by
  simp only [List.setSlice!, min_eq_left (by omega : s.length ≤ x.length - i), List.take_length]
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil]

/-- A write at the start. -/
private theorem setSlice_at_start {α : Type} (x s : List α) (h : s.length ≤ x.length) :
    x.setSlice! 0 s = s ++ x.drop s.length := by
  simp [List.setSlice!, min_eq_left h]

/-- The two writes of a 24-byte value: sixteen bytes at 0, then sixteen at 8. -/
private theorem store24 {α : Type} (x a b : List α) (hx : x.length = 24) (ha : a.length = 16)
    (hb : b.length = 16) : (x.setSlice! 0 a).setSlice! 8 b = a.take 8 ++ b := by
  rw [setSlice_at_start x a (by omega), setSlice_to_end _ b 8 (by simp; omega),
    List.take_append_of_le_length (by omega)]

/-- The two writes of a 32-byte value: sixteen bytes at 0, then sixteen at 16. -/
private theorem store32 {α : Type} (x a b : List α) (hx : x.length = 32) (ha : a.length = 16)
    (hb : b.length = 16) : (x.setSlice! 0 a).setSlice! 16 b = a ++ b := by
  rw [setSlice_at_start x a (by omega), setSlice_to_end _ b 16 (by simp; omega),
    List.take_left' ha]

private theorem encode2_length (v : Arm.V2) : (encode (vwords2 v)).length = 16 := by
  rw [encode_length]; rfl

/-- `store_trunc` writes the first `N / 8` of the four words, big-endian. -/
@[step] theorem store_spec (hw : Arm.haveSha512 = true) (N : Usize) (ab cd : V64)
    (out : Array U8 N) (hn : N.val = 24 ∨ N.val = 32) :
    PairedRust.sha512.paired.store_trunc ab cd out ⦃ r =>
      r.val = encode ((vwords2 ab ++ vwords2 cd).take (N.val/8)) ⦄ := by
  unfold PairedRust.sha512.paired.store_trunc
  have hout : out.val.length = N.val := out.property
  step*
  · have : s.length = N.val := by rw [Slice.length, s_post, hout]
    scalar_tac
  · have hN : N.val = 24 := by scalar_tac
    have h1 : s1.val.length = N.val := by rw [s1_post, List.length_setSlice!, s_post, hout]
    have e2 : s2.val = s1.val := by
      rw [s2_post, to_slice_mut_back_post, Array.from_slice_val _ _ h1]
    have h3 : s3.val.length = N.val := by rw [s3_post, List.length_setSlice!, e2, h1]
    have e := store24 out.val (encode (vwords2 ab)) (encode (vwords2 uxt)) (by omega)
      (encode2_length _) (encode2_length _)
    rw [to_slice_mut_back1_post, to_slice_mut_back_post, Array.from_slice_val _ _ h3, s3_post, e2,
      s1_post, s_post, e, uxt_post]
    have h8 : (encode [ab.e0]).length = 8 := by rw [encode_length]; rfl
    change List.take 8 (encode ([ab.e0] ++ [ab.e1])) ++ encode [ab.e1, cd.e0] =
      encode ([ab.e0] ++ [ab.e1, cd.e0])
    rw [encode_append, encode_append, List.take_left' h8]
  · have hN : N.val = 32 := by scalar_tac
    have h1 : s1.val.length = N.val := by rw [s1_post, List.length_setSlice!, s_post, hout]
    have e2 : s2.val = s1.val := by
      rw [s2_post, to_slice_mut_back_post, Array.from_slice_val _ _ h1]
    have h3 : s3.val.length = N.val := by rw [s3_post, List.length_setSlice!, e2, h1]
    have e := store32 out.val (encode (vwords2 ab)) (encode (vwords2 cd)) (by omega)
      (encode2_length _) (encode2_length _)
    rw [to_slice_mut_back1_post, to_slice_mut_back_post, Array.from_slice_val _ _ h3, s3_post, e2,
      s1_post, s_post, e, ← encode_append, hN]
    rfl

private def initialState (st : List Spec.SHA512.Word) (B : Spec.Bytes) : KState :=
  ⟨vOf2 st 0,vOf2 st 2,vOf2 st 4,vOf2 st 6,blockVs B⟩

private theorem add_comm (a b : Arm.V2) : Arm.ADD2 a b = Arm.ADD2 b a := by
  cases a; cases b; simp [Arm.ADD2, BitVec.add_comm]

private theorem finish (N : Usize) (st : List Spec.SHA512.Word) (B : Spec.Bytes)
    (s : PairedRust.sha512.paired.Lane)
    (hs : lane s = (List.range 40).foldl kstep (initialState st B))
    (hn : N.val = 24 ∨ N.val = 32) :
    (vwords2 (Arm.ADD2 (vOf2 st 0) s.state.val[0]!) ++
      vwords2 (Arm.ADD2 (vOf2 st 2) s.state.val[1]!)).take (N.val/8) =
      (Spec.SHA512.compress st B).take (N.val/8) := by
  let result := kcompress (vOf2 st 0) (vOf2 st 2) (vOf2 st 4) (vOf2 st 6) (blockVs B)
  have ha : s.state.val[0]! = result.ab := congrArg KState.ab hs
  have hc : s.state.val[1]! = result.cd := congrArg KState.cd hs
  have he := kcompress_eq st B
  change (_ ++ _ ++ _) = Spec.SHA512.compress st B at he
  have hlen : N.val/8 ≤ (vwords2 (Arm.ADD2 result.ab (vOf2 st 0)) ++
      vwords2 (Arm.ADD2 result.cd (vOf2 st 2))).length := by
    simp [vwords2]; omega
  rw [← he]
  change _ = List.take _ ((vwords2 (Arm.ADD2 result.ab (vOf2 st 0)) ++
    vwords2 (Arm.ADD2 result.cd (vOf2 st 2))) ++ _)
  rw [List.take_append_of_le_length hlen, ha, hc, add_comm (vOf2 st 0), add_comm (vOf2 st 2)]

private theorem elements2 {α : Type} [Inhabited α] (xs : List α) (h : xs.length = 2) :
    xs = [xs[0]!,xs[1]!] := by
  rcases xs with _ | ⟨x, xs⟩ <;> simp_all
  rcases xs with _ | ⟨y, xs⟩ <;> simp_all

private theorem write2 {α : Type} (xs : List α) (a b : α) (h : 2 ≤ xs.length) :
    (xs.set 0 a).set 1 b = a :: b :: xs.drop 2 := by
  rcases xs with _ | ⟨x, xs⟩ <;> simp_all
  rcases xs with _ | ⟨y, xs⟩ <;> simp_all

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
/-- The first two parents are written with their truncated FIPS SHA-512 digests.
Every later element of the output slice retains its input value. -/
theorem parents_spec (hw : Arm.haveSha512 = true) (N : Usize) (st : Array U64 8#usize)
    (blocks : Array (Array U8 128#usize) 2#usize) (out : Slice (Array U8 N))
    (hn : N.val = 24 ∨ N.val = 32) (ho : 2 ≤ out.length) :
    PairedRust.sha512.paired.compress_parents st blocks out ⦃ r =>
      r.val.map (·.val) = (blocks.val.map (fun b => encode ((Spec.SHA512.compress (S512.wv st.val)
        (bytes b.val)).take (N.val/8)))) ++ (out.val.drop 2).map (·.val) ⦄ := by
  unfold PairedRust.sha512.paired.compress_parents
  have same : S512.wv PairedRust.sha512.K.val = Spec.SHA512.K := by
    unfold PairedRust.sha512.K Spec.SHA512.K
    rfl
  simp only [PairedRust.core.hint.black_box, PairedRust.sha512.hw.arm.load_words,
    PairedRust.sha512.hw.arm.add, lift, bind_ok]
  step as ⟨a,ha⟩
  step as ⟨b,hb⟩
  step as ⟨c,hc⟩
  step as ⟨d,hd⟩
  step as ⟨b0,hb0⟩
  step with load_spec hw as ⟨m0,hm0⟩
  step as ⟨b1,hb1⟩
  step with load_spec hw as ⟨m1,hm1⟩
  step with rounds_spec hw _ _ same as ⟨ls, hls⟩
  step*
  · rw [index_mut_back_post, Slice.set_length]
    change 1 < out.length
    omega
  · have hl2 : ls.val = [l, l1] := by
      rw [l_post, l1_post]
      simpa only [getElem!_pos ls.val 0 (by scalar_tac), getElem!_pos ls.val 1 (by scalar_tac)] using
        elements2 ls.val (by scalar_tac)
    rw [hl2] at hls
    have q0 : lane l =
        (List.range 40).foldl kstep (initialState (S512.wv st.val) (bytes b0.val)) := by
      rw [(List.cons.inj hls).1]
      congr 1
      simp only [lane, state, initialState, ha, hb, hc, hd, hm0, Array.val_to_slice, List.drop_zero]
      rfl
    have q1 : lane l1 =
        (List.range 40).foldl kstep (initialState (S512.wv st.val) (bytes b1.val)) := by
      rw [(List.cons.inj (List.cons.inj hls).2).1]
      congr 1
      simp only [lane, state, initialState, ha, hb, hc, hd, hm1, Array.val_to_slice, List.drop_zero]
      rfl
    have f0 := finish N (S512.wv st.val) (bytes b0.val) l q0 hn
    have f1 := finish N (S512.wv st.val) (bytes b1.val) l1 q1 hn
    rw [getElem!_pos l.state.val 0 (by scalar_tac), getElem!_pos l.state.val 1 (by scalar_tac)] at f0
    rw [getElem!_pos l1.state.val 0 (by scalar_tac), getElem!_pos l1.state.val 1 (by scalar_tac)] at f1
    have e5 : a5.val = encode ((Spec.SHA512.compress (S512.wv st.val) (bytes b0.val)).take (N.val/8)) := by
      rw [← f0, a5_post, uxt5_post, uxt7_post, uxt4_post, uxt6_post, initial0_post, initial1_post,
        Array.val_to_slice]
    have e7 : a7.val = encode ((Spec.SHA512.compress (S512.wv st.val) (bytes b1.val)).take (N.val/8)) := by
      rw [← f1, a7_post, uxt9_post, uxt11_post, uxt8_post, uxt10_post, initial0_post, initial1_post,
        Array.val_to_slice]
    have both : blocks.val = [b0,b1] := by
      rw [hb0,hb1]
      simpa only [getElem!_pos blocks.val 0 (by scalar_tac), getElem!_pos blocks.val 1 (by scalar_tac)] using
        elements2 blocks.val (by scalar_tac)
    rw [index_mut_back1_post, index_mut_back_post, Slice.set_val_eq, Slice.set_val_eq]
    change List.map _ ((out.val.set 0 a5).set 1 a7) = _
    rw [write2 _ _ _ ho, both]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, e5, e7]

#print axioms parents_spec
#print axioms rounds_spec
#print axioms lane_spec

end slhdsa.H512.Paired
