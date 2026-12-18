import Target
import GordonRemoteCore
import GordonRemote18NPart12

/-!
Transfer from the mask model `evalBy` to the admitted `gordonWinsBy` on `ZMod n`.
`Represents` and `mark_represents` follow GordonCertificateBridge.lean from the
F29B pull request credited in GordonRemoteCore.lean (CC BY 4.0).
The last certificate module is loaded here only to order the build: the
certificate modules form one chain, so the checker builds one module at a time.
-/

namespace GordonRemote

private theorem testBit_mark (mask index bit : ℕ) :
    (mark mask index).testBit bit = (mask.testBit bit || decide (index = bit)) := by
  simp [mark, Nat.testBit_or, Nat.testBit_two_pow]

def Represents {order : ℕ} (mask : ℕ) (vertices : Finset (ZMod order)) : Prop :=
  ∀ z : ZMod order, mask.testBit z.val = true ↔ z ∈ vertices

theorem mark_represents {order : ℕ} [NeZero order]
    {mask : ℕ} {vertices : Finset (ZMod order)} (h : Represents mask vertices)
    (z : ZMod order) : Represents (mark mask z.val) (insert z vertices) := by
  intro x
  rw [testBit_mark, Bool.or_eq_true, decide_eq_true_eq, h, Finset.mem_insert]
  rw [(ZMod.val_injective order).eq_iff, eq_comm (a := z)]
  exact or_comm

private theorem legal_iff {order : ℕ} [NeZero order] (cur step : ZMod order)
    (visited used : Finset (ZMod order)) (vm um : ℕ)
    (hv : Represents vm visited) (hu : Represents um used) :
    step.val ∈ legalSteps order cur.val vm um ↔
      gordonLegal (G := ZMod order) (· + ·) cur visited used step := by
  rw [mem_legalSteps_iff]
  simp only [legalNow, legalN, step.val_lt, decide_true, Bool.true_and, Bool.and_eq_true,
    Bool.not_eq_true', gordonLegal]
  rw [← ZMod.val_add, ← Bool.not_eq_true, ← Bool.not_eq_true, hu, hv]

private theorem mem_legal_val {order : ℕ} [NeZero order] (cur : ZMod order) (vm um s : ℕ)
    (hs : s ∈ legalSteps order cur.val vm um) : ((s : ZMod order)).val = s := by
  have hlt : s < order := by
    have := (mem_legalSteps_iff _ _ _ _ _).mp hs
    simp only [legalNow, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

theorem evalBy_correct {order : ℕ} [NeZero order] (f : ℕ) (w : Bool)
    (cur : ZMod order) (visited used : Finset (ZMod order)) (vm um : ℕ)
    (hv : Represents vm visited) (hu : Represents um used) :
    evalBy order w f cur.val vm um = true ↔
      gordonWinsBy (G := ZMod order) (· + ·) w f cur visited used := by
  induction f generalizing w cur visited used vm um with
  | zero =>
    simp only [evalBy, gordonWinsBy, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
      List.eq_nil_iff_forall_not_mem]
    apply and_congr_right
    intro _
    constructor
    · intro h step hl
      exact h _ ((legal_iff cur step visited used vm um hv hu).mpr hl)
    · intro h s hs
      have he := mem_legal_val cur vm um s hs
      rw [← he] at hs
      exact h _ ((legal_iff cur _ visited used vm um hv hu).mp hs)
  | succ f ih =>
    have child (b : Bool) (step : ZMod order) :
        evalBy order b f ((cur.val + step.val) % order)
            (mark vm ((cur.val + step.val) % order)) (mark um step.val) = true ↔
          gordonWinsBy (G := ZMod order) (· + ·) b f (cur + step)
            (insert (cur + step) visited) (insert step used) := by
      rw [← ZMod.val_add]
      exact ih b (cur + step) _ _ _ _ (mark_represents hv _) (mark_represents hu _)
    cases w
    · simp only [evalBy, gordonWinsBy, List.all_eq_true]
      constructor
      · intro h step hl
        exact (child true step).mp (h _ ((legal_iff cur step visited used vm um hv hu).mpr hl))
      · intro h s hs
        have he := mem_legal_val cur vm um s hs
        rw [← he] at hs ⊢
        exact (child true _).mpr (h _ ((legal_iff cur _ visited used vm um hv hu).mp hs))
    · simp only [evalBy, gordonWinsBy, List.any_eq_true]
      constructor
      · rintro ⟨s, hs, hw⟩
        have he := mem_legal_val cur vm um s hs
        rw [← he] at hs hw
        exact ⟨_, (legal_iff cur _ visited used vm um hv hu).mp hs, (child false _).mp hw⟩
      · rintro ⟨step, hl, hw⟩
        exact ⟨step.val, (legal_iff cur step visited used vm um hv hu).mpr hl,
          (child false step).mpr hw⟩

theorem represents_start {order : ℕ} [NeZero order] :
    Represents (order := order) 1 {0} := by
  intro z
  simp only [Finset.mem_singleton]
  constructor
  · intro hz
    have : z.val = 0 := by
      by_contra hne
      have : (1 : ℕ).testBit z.val = false := by
        rw [Nat.testBit_eq_false_of_lt]
        exact Nat.one_lt_two_pow hne
      simp_all
    exact (ZMod.val_eq_zero z).mp this
  · rintro rfl
    simp

theorem represents_empty {order : ℕ} : Represents (order := order) 0 ∅ := by
  intro z
  simp

/-- Transfer of a computed pair of values to the deadline statement at one order. -/
theorem remoteness_of_checks (n : ℕ) (hn : 1 < n)
    (hpos : Checked n (decide (n % 2 = 0)) (n - 3) 0 1 0 true)
    (hneg : Checked n (decide (n % 2 = 0)) (n - 4) 0 1 0 false) :
    gordonWinsBy (G := ZMod n) (· + ·) (decide (n % 2 = 0)) (n-3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod n) (· + ·) (decide (n % 2 = 0)) (n-4) 0 {0} ∅ := by
  have : NeZero n := ⟨by omega⟩
  have hv := represents_start (order := n)
  have hu := represents_empty (order := n)
  have h0 : (0 : ZMod n).val = 0 := ZMod.val_zero
  constructor
  · rw [← evalBy_correct _ _ _ _ _ 1 0 hv hu, h0]
    exact hpos
  · rw [← evalBy_correct _ _ _ _ _ 1 0 hv hu, h0, hneg]
    simp

end GordonRemote
