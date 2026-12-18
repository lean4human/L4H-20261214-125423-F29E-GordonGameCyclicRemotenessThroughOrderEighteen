import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits

/-!
Bit-mask model and packed certificates for the deadline Gordon game on `ZMod n`.

Positions are natural numbers below the order, and visited positions and used
steps are bit masks. `evalBy` mirrors `gordonWinsBy` from the admitted target.
The scan helpers (`rotatedVisited`, `scanAvailable`, `scanLegalSteps`) and the
five-bit packed layout are adapted from the verified certificate checker in
lean4human/L4H-20261214-125423-F29B-GordonGameWinningOpeningsAtCyclicOrdersEighteenAndTwenty
pull request 3 by chronoai-shining (commit a2d8dc3af834308e69c5436e842e4dceae651f80,
files GordonScanTrace.lean and GordonCertificate.lean, CC BY 4.0).
Here the checker handles both the deadline proposition and its negation.
-/

namespace GordonRemote

def mark (mask index : ℕ) : ℕ :=
  mask ||| 2 ^ index

def legalN (order cur vis used step : ℕ) : Bool :=
  !used.testBit step && !vis.testBit ((cur + step) % order)

def legalSteps (order cur vis used : ℕ) : List ℕ :=
  (List.range order).filter (legalN order cur vis used)

/-- The deadline game on masks; the Boolean says whether the winner is to move. -/
def evalBy (order : ℕ) : Bool → ℕ → ℕ → ℕ → ℕ → Bool
  | w, 0, cur, vis, used => !w && (legalSteps order cur vis used).isEmpty
  | true, f + 1, cur, vis, used => (legalSteps order cur vis used).any fun s =>
      evalBy order false f ((cur + s) % order) (mark vis ((cur + s) % order)) (mark used s)
  | false, f + 1, cur, vis, used => (legalSteps order cur vis used).all fun s =>
      evalBy order true f ((cur + s) % order) (mark vis ((cur + s) % order)) (mark used s)

abbrev Checked (order : ℕ) (w : Bool) (fuel cur vis used : ℕ) (b : Bool) : Prop :=
  evalBy order w fuel cur vis used = b

/-- In the rotated mask, bit `i` records whether the destination of step `i` was visited. -/
private def rotatedVisited (order current visited : ℕ) : ℕ :=
  let c := current % order
  let v := visited % (2 ^ order)
  (v >>> c) ||| (v <<< (order - c))

private theorem rotatedVisited_bit (order current visited i : ℕ) (hi : i < order) :
    (rotatedVisited order current visited).testBit i = visited.testBit ((current + i) % order) := by
  have ho : 0 < order := by omega
  let c := current % order
  have hc : c < order := Nat.mod_lt _ ho
  have he : (current + i) % order = (c + i) % order := by
    rw [Nat.add_mod current i order, Nat.mod_eq_of_lt hi]
  simp only [rotatedVisited, ← show c = current % order from rfl, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  rw [he]
  by_cases hb : c + i < order
  · have hnot : ¬ order - c ≤ i := by omega
    rw [Nat.mod_eq_of_lt hb]
    simp [hb, hnot]
  · have hp : order - c ≤ i := by omega
    have hh : i - (order - c) < order := by omega
    have hm : (c + i) % order = i - (order - c) := by
      have h : order ≤ c + i := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : c + i - order < order)]
      omega
    simp [hb, hp, hh, hm]

private def scanAvailable : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, start, mask =>
    if mask = 0 then [] else
      let rest := scanAvailable n (start + 1) (mask >>> 1)
      if mask.testBit 0 then start :: rest else rest

private theorem scanAvailable_eq (n start mask : ℕ) :
    scanAvailable n start mask = (List.range' start n).filter (fun i => mask.testBit (i - start)) := by
  induction n generalizing start mask with
  | zero => rfl
  | succ n ih =>
    by_cases hz : mask = 0
    · simp [scanAvailable, hz]
    · rw [scanAvailable, ite_eq_right hz, List.range'_succ, List.filter_cons, ih, Nat.sub_self]
      have he : ((List.range' (start + 1) n).filter
          (fun i => (mask >>> 1).testBit (i - (start + 1)))) =
          ((List.range' (start + 1) n).filter (fun i => mask.testBit (i - start))) := by
        apply List.filter_congr
        intro i hi
        simp only [Nat.testBit_shiftRight]
        obtain ⟨j, _, he⟩ := List.mem_range'.mp hi
        congr 1
        omega
      rw [he]

def scanLegalSteps (order current visited used : ℕ) : List ℕ :=
  let all := 2 ^ order - 1
  let bad := used ||| rotatedVisited order current visited
  scanAvailable order 0 (all ^^^ (bad &&& all))

theorem scanLegalSteps_eq (order current visited used : ℕ) :
    scanLegalSteps order current visited used = legalSteps order current visited used := by
  unfold scanLegalSteps legalSteps
  rw [scanAvailable_eq, ← List.range_eq_range']
  apply List.filter_congr
  intro i hi
  have hn := List.mem_range.mp hi
  simp only [legalN, Nat.sub_zero, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_and,
    Nat.testBit_or, hn, decide_true, Bool.and_true, rotatedVisited_bit _ _ _ _ hn]
  cases used.testBit i <;> cases visited.testBit ((current + i) % order) <;> rfl

def legalNow (order cur vis used step : ℕ) : Bool :=
  decide (step < order) && legalN order cur vis used step

theorem mem_legalSteps_iff (order cur vis used step : ℕ) :
    step ∈ legalSteps order cur vis used ↔ legalNow order cur vis used step = true := by
  simp [legalSteps, legalNow, Bool.and_eq_true]

/-- Packed certificate check. `b` is the claimed value and `w` says whether the winner
moves. When `b = w` the mover must find a good step, read from five bits of `code`.
Otherwise every legal step is checked in increasing order. -/
def check (order : ℕ) : ℕ → Bool → Bool → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, b, w, cur, vis, used, code =>
      if (!w && (scanLegalSteps order cur vis used).isEmpty) = b then some code else none
  | f + 1, true, true, cur, vis, used, code =>
      let s := code &&& 31
      if legalNow order cur vis used s then
        check order f true false ((cur + s) % order) (mark vis ((cur + s) % order))
          (mark used s) (code >>> 5)
      else none
  | f + 1, false, false, cur, vis, used, code =>
      let s := code &&& 31
      if legalNow order cur vis used s then
        check order f false true ((cur + s) % order) (mark vis ((cur + s) % order))
          (mark used s) (code >>> 5)
      else none
  | f + 1, true, false, cur, vis, used, code =>
      (scanLegalSteps order cur vis used).foldlM (fun input s =>
        check order f true true ((cur + s) % order) (mark vis ((cur + s) % order))
          (mark used s) input) code
  | f + 1, false, true, cur, vis, used, code =>
      (scanLegalSteps order cur vis used).foldlM (fun input s =>
        check order f false false ((cur + s) % order) (mark vis ((cur + s) % order))
          (mark used s) input) code

private theorem foldlM_option_sound {α β : Type} (steps : List α) (certify : β → α → Option β)
    (valid : α → Prop) (hsound : ∀ code result step, certify code step = some result → valid step)
    (code result : β) (h : steps.foldlM certify code = some result) :
    ∀ step ∈ steps, valid step := by
  induction steps generalizing code with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases he : certify code first with
    | none => simp [he] at h
    | some remaining =>
      simp only [he] at h
      intro step hstep
      rcases List.mem_cons.mp hstep with rfl | hmem
      · exact hsound code remaining step he
      · exact ih remaining h step hmem

theorem check_sound (order f : ℕ) (b w : Bool) (cur vis used code rest : ℕ)
    (h : check order f b w cur vis used code = some rest) :
    Checked order w f cur vis used b := by
  induction f generalizing b w cur vis used code rest with
  | zero =>
    unfold check at h
    rw [scanLegalSteps_eq] at h
    split at h
    · simpa [Checked, evalBy] using ‹_›
    · simp at h
  | succ f ih =>
    cases b <;> cases w
    · -- claimed false, loser to move: one losing step for the loser's opponent
      simp only [check] at h
      split at h
      · rename_i hs
        have hc := ih _ _ _ _ _ _ _ h
        simp only [Checked, evalBy, List.all_eq_false]
        exact ⟨_, (mem_legalSteps_iff _ _ _ _ _).mpr hs, by simp [hc]⟩
      · simp at h
    · simp only [check] at h
      rw [scanLegalSteps_eq] at h
      have hall := foldlM_option_sound _ _
        (fun s => Checked order false f ((cur + s) % order) (mark vis ((cur + s) % order))
          (mark used s) false)
        (fun input result s he => ih _ _ _ _ _ _ _ he) code rest h
      simp only [Checked, evalBy, List.any_eq_false]
      intro s hs
      simp [hall s hs]
    · simp only [check] at h
      rw [scanLegalSteps_eq] at h
      have hall := foldlM_option_sound _ _
        (fun s => Checked order true f ((cur + s) % order) (mark vis ((cur + s) % order))
          (mark used s) true)
        (fun input result s he => ih _ _ _ _ _ _ _ he) code rest h
      simp only [Checked, evalBy, List.all_eq_true]
      exact hall
    · simp only [check] at h
      split at h
      · rename_i hs
        have hc := ih _ _ _ _ _ _ _ h
        simp only [Checked, evalBy, List.any_eq_true]
        exact ⟨_, (mem_legalSteps_iff _ _ _ _ _).mpr hs, hc⟩
      · simp at h

theorem or_step (order f cur vis used s : ℕ) (b : Bool)
    (hl : legalNow order cur vis used s = true)
    (hc : Checked order (!b) f ((cur + s) % order) (mark vis ((cur + s) % order))
      (mark used s) b) :
    Checked order b (f + 1) cur vis used b := by
  have hm := (mem_legalSteps_iff _ _ _ _ _).mpr hl
  cases b
  · simp only [Checked, evalBy, List.all_eq_false]
    exact ⟨s, hm, by simp only [Bool.not_false] at hc; simp [hc]⟩
  · simp only [Checked, evalBy, List.any_eq_true]
    exact ⟨s, hm, hc⟩

def Children (order f cur vis used : ℕ) (b : Bool) : List ℕ → Prop
  | [] => True
  | s :: rest => Checked order b f ((cur + s) % order) (mark vis ((cur + s) % order))
      (mark used s) b ∧ Children order f cur vis used b rest

private theorem children_mem (order f cur vis used : ℕ) (b : Bool) (steps : List ℕ)
    (h : Children order f cur vis used b steps) :
    ∀ s ∈ steps, Checked order b f ((cur + s) % order) (mark vis ((cur + s) % order))
      (mark used s) b := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    rcases h with ⟨hs, hr⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hm
    · exact hs
    · exact ih hr t hm

theorem and_step (order f cur vis used : ℕ) (b : Bool) (steps : List ℕ)
    (hl : legalSteps order cur vis used = steps) (hc : Children order f cur vis used b steps) :
    Checked order (!b) (f + 1) cur vis used b := by
  have hall := children_mem order f cur vis used b steps hc
  rw [← hl] at hall
  cases b
  · simp only [Bool.not_false, Checked, evalBy, List.any_eq_false]
    intro s hs
    simp [hall s hs]
  · simp only [Bool.not_true, Checked, evalBy, List.all_eq_true]
    exact hall

end GordonRemote
