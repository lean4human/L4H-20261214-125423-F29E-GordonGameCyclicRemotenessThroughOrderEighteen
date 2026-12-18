import GordonRemoteBridge

/-!
Both deadline statements at every order from ten through eighteen, assembled from the
certificate roots `rNP_0` (deadline n - 3, value true) and `rNN_0` (deadline n - 4,
value false) through `remoteness_of_checks`.
-/

namespace GordonRemote

theorem order10 :
    gordonWinsBy (G := ZMod 10) (· + ·) (decide (10 % 2 = 0)) (10 - 3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod 10) (· + ·) (decide (10 % 2 = 0)) (10 - 4) 0 {0} ∅ :=
  remoteness_of_checks 10 (by decide) r10P_0 r10N_0

theorem order11 :
    gordonWinsBy (G := ZMod 11) (· + ·) (decide (11 % 2 = 0)) (11 - 3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod 11) (· + ·) (decide (11 % 2 = 0)) (11 - 4) 0 {0} ∅ :=
  remoteness_of_checks 11 (by decide) r11P_0 r11N_0

theorem order12 :
    gordonWinsBy (G := ZMod 12) (· + ·) (decide (12 % 2 = 0)) (12 - 3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod 12) (· + ·) (decide (12 % 2 = 0)) (12 - 4) 0 {0} ∅ :=
  remoteness_of_checks 12 (by decide) r12P_0 r12N_0

theorem order13 :
    gordonWinsBy (G := ZMod 13) (· + ·) (decide (13 % 2 = 0)) (13 - 3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod 13) (· + ·) (decide (13 % 2 = 0)) (13 - 4) 0 {0} ∅ :=
  remoteness_of_checks 13 (by decide) r13P_0 r13N_0

theorem order14 :
    gordonWinsBy (G := ZMod 14) (· + ·) (decide (14 % 2 = 0)) (14 - 3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod 14) (· + ·) (decide (14 % 2 = 0)) (14 - 4) 0 {0} ∅ :=
  remoteness_of_checks 14 (by decide) r14P_0 r14N_0

theorem order15 :
    gordonWinsBy (G := ZMod 15) (· + ·) (decide (15 % 2 = 0)) (15 - 3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod 15) (· + ·) (decide (15 % 2 = 0)) (15 - 4) 0 {0} ∅ :=
  remoteness_of_checks 15 (by decide) r15P_0 r15N_0

theorem order16 :
    gordonWinsBy (G := ZMod 16) (· + ·) (decide (16 % 2 = 0)) (16 - 3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod 16) (· + ·) (decide (16 % 2 = 0)) (16 - 4) 0 {0} ∅ :=
  remoteness_of_checks 16 (by decide) r16P_0 r16N_0

theorem order17 :
    gordonWinsBy (G := ZMod 17) (· + ·) (decide (17 % 2 = 0)) (17 - 3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod 17) (· + ·) (decide (17 % 2 = 0)) (17 - 4) 0 {0} ∅ :=
  remoteness_of_checks 17 (by decide) r17P_0 r17N_0

theorem order18 :
    gordonWinsBy (G := ZMod 18) (· + ·) (decide (18 % 2 = 0)) (18 - 3) 0 {0} ∅ ∧
      ¬ gordonWinsBy (G := ZMod 18) (· + ·) (decide (18 % 2 = 0)) (18 - 4) 0 {0} ∅ :=
  remoteness_of_checks 18 (by decide) r18P_0 r18N_0

end GordonRemote
