-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.DiagonalAux

@[expose] public section

/-!
# Helpers for the global diagonal system, part B

A continuous solution of the linear Volterra system on the whole plane, by a contraction in a weighted space.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter

open scoped Topology ContDiff BoundedContinuousFunction

theorem integral_exp_abs_le {lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    |∫ x in a..b, Real.exp (lam * |x - b|)| ≤ Real.exp (lam * |a - b|) / lam := by
  rcases le_total a b with hab | hab
  · have h1 : ∫ x in a..b, Real.exp (lam * |x - b|) = ∫ x in a..b, Real.exp (lam * (b - x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hab] at hx
      rw [abs_of_nonpos (by linarith [hx.2])]; ring_nf
    have h2 : ∫ x in a..b, Real.exp (lam * (b - x)) =
        -(Real.exp (lam * (b - b)) / lam) - -(Real.exp (lam * (b - a)) / lam) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(Real.exp (lam * (b - x)) / lam))
        (fun x _ => ?_) ((by fun_prop : Continuous fun x => Real.exp (lam * (b - x))).intervalIntegrable _ _)
      have h := ((((hasDerivAt_id' x).const_sub b).const_mul lam).exp.div_const lam).neg
      convert! h using 1
      field_simp
    rw [h1, h2, abs_of_nonpos (by linarith : a - b ≤ 0), sub_self, mul_zero, Real.exp_zero]
    have h3 : 1 ≤ Real.exp (lam * (b - a)) := Real.one_le_exp (by nlinarith)
    have h4 : lam * -(a - b) = lam * (b - a) := by ring
    rw [h4, abs_of_nonneg]
    · have : 0 < 1 / lam := by positivity
      linarith
    · have : 1 / lam ≤ Real.exp (lam * (b - a)) / lam := by gcongr
      linarith
  · have h1 : ∫ x in a..b, Real.exp (lam * |x - b|) = ∫ x in a..b, Real.exp (lam * (x - b)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_ge hab] at hx
      rw [abs_of_nonneg (by linarith [hx.1])]
    have h2 : ∫ x in a..b, Real.exp (lam * (x - b)) =
        Real.exp (lam * (b - b)) / lam - Real.exp (lam * (a - b)) / lam := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.exp (lam * (x - b)) / lam)
        (fun x _ => ?_) ((by fun_prop : Continuous fun x => Real.exp (lam * (x - b))).intervalIntegrable _ _)
      have h := ((((hasDerivAt_id' x).sub_const b).const_mul lam).exp.div_const lam)
      convert! h using 1
      field_simp
    rw [h1, h2, abs_of_nonneg (by linarith : 0 ≤ a - b), sub_self, mul_zero, Real.exp_zero]
    have h3 : 1 ≤ Real.exp (lam * (a - b)) := Real.one_le_exp (by nlinarith)
    rw [abs_of_nonpos]
    · have : 0 < 1 / lam := by positivity
      linarith
    · have : 1 / lam ≤ Real.exp (lam * (a - b)) / lam := by gcongr
      linarith

/-- The integrand of the weighted Volterra operator. -/
noncomputable def volKer (lam : ℝ) (κ v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := κ z * (Real.exp (lam * |z.1 - z.2|) * v z.swap)

theorem continuous_volKer {lam : ℝ} {κ v : ℝ × ℝ → ℝ} (hκ : Continuous κ) (hv : Continuous v) :
    Continuous (volKer lam κ v) := by
  unfold volKer
  exact hκ.mul (Continuous.mul (by fun_prop) (hv.comp continuous_swap))

theorem abs_segInt_volKer_le {lam K C : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) (hC : 0 ≤ C) {κ v : ℝ × ℝ → ℝ}
    (hκb : ∀ z, |κ z| ≤ K) (hvb : ∀ z, |v z| ≤ C) (z : ℝ × ℝ) :
    Real.exp (-(lam * |z.1 - z.2|)) * |segInt (volKer lam κ v) z| ≤ K / lam * C := by
  have h1 : |segInt (volKer lam κ v) z| ≤ |∫ x in z.1..z.2, K * C * Real.exp (lam * |x - z.2|)| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le (E := ℝ) (μ := volume)
      (f := fun x => volKer lam κ v (x, z.2)) (ae_of_all _ fun x => ?_)
      ((by fun_prop : Continuous fun x => K * C * Real.exp (lam * |x - z.2|)).intervalIntegrable (μ := volume) _ _)
    simp only [volKer, Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h2 := mul_le_mul (hκb (x, z.2)) (hvb (x, z.2).swap) (abs_nonneg _) hK
    have h3 := (Real.exp_pos (lam * |x - z.2|)).le
    calc |κ (x, z.2)| * (Real.exp (lam * |x - z.2|) * |v (x, z.2).swap|)
        = (|κ (x, z.2)| * |v (x, z.2).swap|) * Real.exp (lam * |x - z.2|) := by ring
      _ ≤ K * C * Real.exp (lam * |x - z.2|) := mul_le_mul_of_nonneg_right h2 h3
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (mul_nonneg hK hC)] at h1
  have h4 := integral_exp_abs_le hlam z.1 z.2
  have h5 := (Real.exp_pos (-(lam * |z.1 - z.2|))).le
  calc Real.exp (-(lam * |z.1 - z.2|)) * |segInt (volKer lam κ v) z|
      ≤ Real.exp (-(lam * |z.1 - z.2|)) * (K * C * (Real.exp (lam * |z.1 - z.2|) / lam)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h4 (mul_nonneg hK hC))) h5
    _ = K / lam * C * (Real.exp (-(lam * |z.1 - z.2|)) * Real.exp (lam * |z.1 - z.2|)) := by ring
    _ = K / lam * C := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The weighted Volterra operator, as a function. -/
noncomputable def volFun (lam : ℝ) (κ : ℝ × ℝ → ℝ) (p₀ : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(lam * |z.1 - z.2|)) * (p₀ z.2 + segInt (volKer lam κ v) z)

theorem volFun_sub {lam : ℝ} {κ : ℝ × ℝ → ℝ} (hκ : Continuous κ) (p₀ : ℝ → ℝ) {v w : ℝ × ℝ → ℝ} (hv : Continuous v)
    (hw : Continuous w) (z : ℝ × ℝ) : volFun lam κ p₀ v z - volFun lam κ p₀ w z =
      Real.exp (-(lam * |z.1 - z.2|)) * segInt (volKer lam κ (fun z => v z - w z)) z := by
  have hs : segInt (volKer lam κ (fun z => v z - w z)) z = segInt (volKer lam κ v) z - segInt (volKer lam κ w) z := by
    unfold segInt
    have hi : ∀ {u : ℝ × ℝ → ℝ}, Continuous u →
        IntervalIntegrable (fun x => volKer lam κ u (x, z.2)) volume z.1 z.2 := fun hu =>
      ((continuous_volKer hκ hu).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hi hv) (hi hw)]
    congr 1
    funext x
    simp only [volKer]; ring
  rw [hs]; unfold volFun; ring

theorem exists_volOp {lam K M : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) {κ : ℝ × ℝ → ℝ} (hκ : Continuous κ)
    (hκb : ∀ z, |κ z| ≤ K) {p₀ : ℝ → ℝ} (hp₀ : Continuous p₀) (hp₀b : ∀ x, |p₀ x| ≤ M) :
    ∃ G : (ℝ × ℝ →ᵇ ℝ) → (ℝ × ℝ →ᵇ ℝ), (∀ v z, G v z = volFun lam κ p₀ v z) ∧
      LipschitzWith (Real.toNNReal (K / lam)) G := by
  have hc : ∀ v : ℝ × ℝ →ᵇ ℝ, Continuous (volFun lam κ p₀ v) := by
    intro v
    unfold volFun
    exact Continuous.mul (by fun_prop) ((hp₀.comp continuous_snd).add
      (continuous_segInt (continuous_volKer hκ v.continuous)))
  have hb : ∀ (v : ℝ × ℝ →ᵇ ℝ) z, ‖volFun lam κ p₀ v z‖ ≤ M + K / lam * ‖v‖ := by
    intro v z
    have h1 := abs_segInt_volKer_le hlam hK (norm_nonneg v) hκb (fun z => v.norm_coe_le_norm z) z
    have h2 : Real.exp (-(lam * |z.1 - z.2|)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hlam.le (abs_nonneg (z.1 - z.2)); linarith)
    have h3 := (Real.exp_pos (-(lam * |z.1 - z.2|))).le
    have hM : 0 ≤ M := (abs_nonneg _).trans (hp₀b 0)
    unfold volFun
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    calc Real.exp (-(lam * |z.1 - z.2|)) * |p₀ z.2 + segInt (volKer lam κ v) z|
        ≤ Real.exp (-(lam * |z.1 - z.2|)) * (|p₀ z.2| + |segInt (volKer lam κ v) z|) := by
          gcongr; exact abs_add_le _ _
      _ = Real.exp (-(lam * |z.1 - z.2|)) * |p₀ z.2| + Real.exp (-(lam * |z.1 - z.2|)) * |segInt (volKer lam κ v) z| := by
          ring
      _ ≤ 1 * M + K / lam * ‖v‖ := add_le_add (mul_le_mul h2 (hp₀b _) (abs_nonneg _) zero_le_one) h1
      _ = M + K / lam * ‖v‖ := by ring
  refine ⟨fun v => BoundedContinuousFunction.ofNormedAddCommGroup (volFun lam κ p₀ v) (hc v) _ (hb v),
    fun v z => rfl, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun z => ?_
  change dist (volFun lam κ p₀ v z) (volFun lam κ p₀ w z) ≤ _
  rw [Real.dist_eq, volFun_sub hκ p₀ v.continuous w.continuous, abs_mul, Real.abs_exp]
  exact abs_segInt_volKer_le hlam hK dist_nonneg hκb (fun z => v.dist_coe_le_dist z) z

theorem segInt_nonneg {g : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ∀ x ∈ Icc a b, 0 ≤ g (x, b)) :
    0 ≤ segInt g (a, b) := intervalIntegral.integral_nonneg hab hg

theorem segInt_nonneg' {g : ℝ × ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ∀ x ∈ Icc a b, g (x, a) ≤ 0) :
    0 ≤ segInt g (b, a) := by
  have h : segInt g (b, a) = ∫ x in a..b, -g (x, a) := by
    unfold segInt
    rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm]
  rw [h]
  exact intervalIntegral.integral_nonneg hab fun x hx => neg_nonneg.2 (hg x hx)

end GasFollowsEuler
