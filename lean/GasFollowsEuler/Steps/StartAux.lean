-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CenteredWave

import Mathlib.MeasureTheory.Function.JacobianOneDim

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

/-!
# The two mass coordinates at the time `t₀`

The part of the proof of Lemma 4.2 that uses only functions of `x`: the density `ρ` of the datum, the density `ρR` of the
centered wave, and the entropy `E(x)` of the datum relative to the wave.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The distance of states -/

namespace StartDat

lemma stateDist_nonneg (S S' : State) : 0 ≤ stateDist S S' := by unfold stateDist; positivity

lemma stateDist_comm (S S' : State) : stateDist S S' = stateDist S' S := by
  unfold stateDist; rw [abs_sub_comm S.ρ, abs_sub_comm S.u, abs_sub_comm S.θ]

lemma stateDist_triangle (S S' S'' : State) : stateDist S S'' ≤ stateDist S S' + stateDist S' S'' := by
  unfold stateDist
  linarith [abs_sub_le S.ρ S'.ρ S''.ρ, abs_sub_le S.u S'.u S''.u, abs_sub_le S.θ S'.θ S''.θ]

lemma stateDist_self (S : State) : stateDist S S = 0 := by simp [stateDist]

end StartDat

/-- The data on the line. -/
structure StartDat (C r₀ h t₀ x₀ : ℝ) (ρ ρR : ℝ → ℝ) (E : ℝ → ℝ≥0∞) (y : ℝ → ℝ) : Prop where
  C1 : 1 ≤ C
  r0 : 0 < r₀
  r1 : r₀ ≤ 1
  h0 : 0 ≤ h
  ht : h + 1 ≤ t₀
  ρm : Measurable ρ
  ρ0 : ∀ x, 0 ≤ ρ x
  cR : Continuous ρR
  Rge : ∀ x, r₀ ≤ ρR x
  Em : Measurable E
  Eint : (∫⁻ x, E x) ≤ ENNReal.ofReal h
  young : ∀ x, ∀ s ∈ Icc (0 : ℝ) C⁻¹, ENNReal.ofReal (s * |ρ x - ρR x|) ≤ E x + ENNReal.ofReal (C * s ^ 2)
  y0 : y x₀ = 0
  ysp : ∀ x x', y x' - y x = ∫ r in x..x', ρ r

namespace StartDat

variable {C r₀ h t₀ x₀ : ℝ} {ρ ρR : ℝ → ℝ} {E : ℝ → ℝ≥0∞} {y : ℝ → ℝ}

lemma lint_le (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (a b : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) C⁻¹) :
    (∫⁻ x in uIoc a b, ENNReal.ofReal (s * |ρ x - ρR x|)) ≤ ENNReal.ofReal (h + C * s ^ 2 * |b - a|) := by
  have hC := H.C1
  have h0 := H.h0
  calc (∫⁻ x in uIoc a b, ENNReal.ofReal (s * |ρ x - ρR x|))
      ≤ ∫⁻ x in uIoc a b, (E x + ENNReal.ofReal (C * s ^ 2)) := lintegral_mono fun x => H.young x s hs
    _ = (∫⁻ x in uIoc a b, E x) + ENNReal.ofReal (C * s ^ 2) * volume (uIoc a b) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal h + ENNReal.ofReal (C * s ^ 2) * ENNReal.ofReal |b - a| := by
        refine add_le_add ((setLIntegral_le_lintegral _ _).trans H.Eint) ?_
        rw [uIoc, Real.volume_Ioc, max_sub_min_eq_abs]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add h0 (by positivity)]

lemma intervalIntegrable_sub (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (a b : ℝ) :
    IntervalIntegrable (fun x => ρ x - ρR x) volume a b := by
  have hC : 0 < C := by linarith [H.C1]
  have hs : C⁻¹ ∈ Icc (0 : ℝ) C⁻¹ := ⟨by positivity, le_rfl⟩
  have hm : Measurable (fun x => ρ x - ρR x) := H.ρm.sub H.cR.measurable
  rw [intervalIntegrable_iff]
  have h1 : IntegrableOn (fun x => C⁻¹ * (ρ x - ρR x)) (uIoc a b) volume := by
    refine ⟨(hm.const_mul _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := h + C * C⁻¹ ^ 2 * |b - a|))
    refine le_trans (le_of_eq ?_) (H.lint_le a b hs)
    refine lintegral_congr fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < C⁻¹)]
  have h2 := h1.const_mul C
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only
  field_simp

lemma intervalIntegrable_ρ (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (a b : ℝ) : IntervalIntegrable ρ volume a b := by
  have := (H.intervalIntegrable_sub a b).add (H.cR.intervalIntegrable a b)
  refine this.congr (fun x _ => ?_)
  simp

lemma abs_int_le (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (a b : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) C⁻¹) :
    s * |∫ x in a..b, (ρ x - ρR x)| ≤ h + C * s ^ 2 * |b - a| := by
  have hC : 0 < C := by linarith [H.C1]
  have h0 := H.h0
  have hs0 := hs.1
  have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun x => ρ x - ρR x) (a := a) (b := b) (μ := volume)
  have h2 := intervalIntegrable_iff.mp (H.intervalIntegrable_sub a b)
  simp only [Real.norm_eq_abs] at h1
  have h3 : s * (∫ x in uIoc a b, |ρ x - ρR x|) = ∫ x in uIoc a b, s * |ρ x - ρR x| := by
    rw [integral_const_mul]
  have h4 : ENNReal.ofReal (∫ x in uIoc a b, s * |ρ x - ρR x|) ≤ ENNReal.ofReal (h + C * s ^ 2 * |b - a|) := by
    rw [ofReal_integral_eq_lintegral_ofReal (h2.abs.const_mul s) (Eventually.of_forall fun x => by positivity)]
    exact H.lint_le a b hs
  calc s * |∫ x in a..b, (ρ x - ρR x)| ≤ s * (∫ x in uIoc a b, |ρ x - ρR x|) := by gcongr
    _ = ∫ x in uIoc a b, s * |ρ x - ρR x| := h3
    _ ≤ _ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4

lemma y_mono (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) : Monotone y := by
  intro a b hab
  have h1 := H.ysp a b
  have h2 : 0 ≤ ∫ r in a..b, ρ r := intervalIntegral.integral_nonneg hab fun x _ => H.ρ0 x
  linarith

lemma y_eq (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (x : ℝ) :
    y x = (∫ r in x₀..x, ρR r) + ∫ r in x₀..x, (ρ r - ρR r) := by
  have h1 := H.ysp x₀ x
  rw [H.y0, sub_zero] at h1
  rw [h1, intervalIntegral.integral_sub (H.intervalIntegrable_ρ _ _) (H.cR.intervalIntegrable _ _)]
  ring

/-- `|z - z'|² ≤ C (h + 1) t₀` for `|x - x₀| ≤ A t₀`. -/
lemma near (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) {A : ℝ} (hA : 0 ≤ A) {x : ℝ} (hx : |x - x₀| ≤ A * t₀) :
    (∫ r in x₀..x, (ρ r - ρR r)) ^ 2 ≤ (C + A) ^ 2 * (h + 1) * t₀ := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have ht := H.ht
  have ht0 : 0 < t₀ := by linarith
  set I := ∫ r in x₀..x, (ρ r - ρR r) with hI
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℝ, 0 < q ∧ q ^ 2 = (h + 1) / t₀ :=
    ⟨Real.sqrt ((h + 1) / t₀), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  have hq' : q ^ 2 * t₀ = h + 1 := by rw [hq]; field_simp
  have hq1 : q ≤ 1 := by
    have : q ^ 2 ≤ 1 := by rw [hq, div_le_one ht0]; exact ht
    nlinarith
  have hs : C⁻¹ * q ∈ Icc (0 : ℝ) C⁻¹ := ⟨by positivity, mul_le_of_le_one_right (by positivity) hq1⟩
  have h1 := H.abs_int_le x₀ x hs
  rw [← hI] at h1
  have h2 : q * |I| ≤ (C + A) * (q ^ 2 * t₀) := by
    have h3 : C * (C⁻¹ * q * |I|) ≤ C * (h + C * (C⁻¹ * q) ^ 2 * (A * t₀)) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hC.le
      gcongr
    have e1 : C * (C⁻¹ * q * |I|) = q * |I| := by field_simp
    have e2 : C * (h + C * (C⁻¹ * q) ^ 2 * (A * t₀)) = C * h + A * (q ^ 2 * t₀) := by field_simp
    rw [e1, e2] at h3
    rw [hq'] at h3 ⊢
    nlinarith
  have h4 : |I| ≤ (C + A) * q * t₀ := by
    have : q * |I| ≤ q * ((C + A) * q * t₀) := by linarith [h2, (by ring : (C + A) * (q ^ 2 * t₀) = q * ((C + A) * q * t₀))]
    exact le_of_mul_le_mul_left this hq0
  calc I ^ 2 = |I| ^ 2 := (sq_abs I).symm
    _ ≤ ((C + A) * q * t₀) ^ 2 := by gcongr
    _ = (C + A) ^ 2 * (q ^ 2 * t₀) * t₀ := by ring
    _ = _ := by rw [hq']

lemma abs_fixed (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (x : ℝ) :
    |∫ r in x₀..x, (ρ r - ρR r)| ≤ 2 * C / r₀ * t₀ + r₀ / 2 * |x - x₀| := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have ht := H.ht
  have hr := H.r0
  have hr1 := H.r1
  have hs : r₀ / (2 * C) ∈ Icc (0 : ℝ) C⁻¹ := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have h1 := H.abs_int_le x₀ x hs
  set I := ∫ r in x₀..x, (ρ r - ρR r)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C / r₀)
  have e1 : 2 * C / r₀ * (r₀ / (2 * C) * |I|) = |I| := by field_simp
  have e2 : 2 * C / r₀ * (h + C * (r₀ / (2 * C)) ^ 2 * |x - x₀|) = 2 * C / r₀ * h + r₀ / 2 * |x - x₀| := by
    field_simp
  rw [e1, e2] at h2
  have h3 : 2 * C / r₀ * h ≤ 2 * C / r₀ * t₀ := by gcongr; linarith
  linarith

lemma R_ge (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) {a b : ℝ} (hab : a ≤ b) : r₀ * (b - a) ≤ ∫ r in a..b, ρR r := by
  have h1 := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := r₀) (μ := volume))
    (H.cR.intervalIntegrable a b) (fun x _ => H.Rge x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- Far on the right side both coordinates are large. -/
lemma far_right (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) {K₀ A : ℝ} (hK : 0 ≤ K₀) (hA : A = 2 / r₀ * (K₀ + 2 * C / r₀))
    {x : ℝ} (hx : x₀ + A * t₀ ≤ x) : K₀ ≤ (∫ r in x₀..x, ρR r) / t₀ ∧ K₀ ≤ y x / t₀ := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have ht0 : 0 < t₀ := by linarith [H.ht]
  have hr := H.r0
  have hr1 := H.r1
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAt : 0 ≤ A * t₀ := by positivity
  have e : r₀ * A = 2 * K₀ + 2 * (2 * C / r₀) := by rw [hA]; field_simp
  have hp : 0 ≤ 2 * C / r₀ := by positivity
  constructor
  · rw [le_div_iff₀ ht0]
    have h1 := H.R_ge (by linarith : x₀ ≤ x)
    have h2 : r₀ * (A * t₀) ≤ r₀ * (x - x₀) := by gcongr; linarith
    have h3 : r₀ * (A * t₀) = (2 * K₀ + 2 * (2 * C / r₀)) * t₀ := by rw [← e]; ring
    nlinarith [mul_nonneg hK ht0.le, mul_nonneg hp ht0.le]
  · rw [le_div_iff₀ ht0]
    refine le_trans ?_ (H.y_mono hx)
    have h1 := H.R_ge (by linarith : x₀ ≤ x₀ + A * t₀)
    have h2 := H.abs_fixed (x₀ + A * t₀)
    rw [H.y_eq]
    rw [add_sub_cancel_left] at h1 h2
    rw [abs_of_nonneg hAt] at h2
    have h4 := (abs_le.mp h2).1
    have h3 : r₀ * (A * t₀) = (2 * K₀ + 2 * (2 * C / r₀)) * t₀ := by rw [← e]; ring
    linarith

/-- Far on the left side both coordinates are small. -/
lemma far_left (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) {K₀ A : ℝ} (hK : 0 ≤ K₀) (hA : A = 2 / r₀ * (K₀ + 2 * C / r₀))
    {x : ℝ} (hx : x ≤ x₀ - A * t₀) : (∫ r in x₀..x, ρR r) / t₀ ≤ -K₀ ∧ y x / t₀ ≤ -K₀ := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have ht0 : 0 < t₀ := by linarith [H.ht]
  have hr := H.r0
  have hr1 := H.r1
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAt : 0 ≤ A * t₀ := by positivity
  have e : r₀ * A = 2 * K₀ + 2 * (2 * C / r₀) := by rw [hA]; field_simp
  have hp : 0 ≤ 2 * C / r₀ := by positivity
  constructor
  · rw [div_le_iff₀ ht0, intervalIntegral.integral_symm]
    have h1 := H.R_ge (by linarith : x ≤ x₀)
    have h2 : r₀ * (A * t₀) ≤ r₀ * (x₀ - x) := by gcongr; linarith
    have h3 : r₀ * (A * t₀) = (2 * K₀ + 2 * (2 * C / r₀)) * t₀ := by rw [← e]; ring
    nlinarith [mul_nonneg hK ht0.le, mul_nonneg hp ht0.le]
  · rw [div_le_iff₀ ht0]
    refine le_trans (H.y_mono hx) ?_
    have h1 := H.R_ge (by linarith : x₀ - A * t₀ ≤ x₀)
    have h2 := H.abs_fixed (x₀ - A * t₀)
    rw [H.y_eq, intervalIntegral.integral_symm]
    have e2 : x₀ - (x₀ - A * t₀) = A * t₀ := by ring
    have e3 : |x₀ - A * t₀ - x₀| = A * t₀ := by
      rw [show x₀ - A * t₀ - x₀ = -(A * t₀) by ring, abs_neg, abs_of_nonneg hAt]
    rw [e2] at h1
    rw [e3] at h2
    have h4 := (abs_le.mp h2).2
    have h3 : r₀ * (A * t₀) = (2 * K₀ + 2 * (2 * C / r₀)) * t₀ := by rw [← e]; ring
    linarith

/-- Substitution of the mass coordinate of the gas, for functions that are not negative. -/
lemma subst_y (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) (φ : ℝ → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (ρ x) * φ (y x)) ≤ ∫⁻ y', φ y' := by
  have hloc : LocallyIntegrable ρ volume := by
    rw [locallyIntegrable_iff]
    intro k hk
    obtain ⟨a, b, hab⟩ : ∃ a b, k ⊆ Icc a b := by
      obtain ⟨a, ha⟩ := hk.bddBelow
      obtain ⟨b, hb⟩ := hk.bddAbove
      exact ⟨a, b, fun x hx => ⟨ha hx, hb hx⟩⟩
    refine IntegrableOn.mono_set ?_ (hab.trans Icc_subset_uIcc)
    rw [← intervalIntegrable_iff']
    exact H.intervalIntegrable_ρ a b
  have hae : ∀ᵐ x, HasDerivAt y (ρ x) x := by
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
    refine (hx x₀).congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)
    have := H.ysp x₀ x'
    rw [H.y0, sub_zero] at this
    exact this
  obtain ⟨s, hs, hsm, hsae⟩ : ∃ s : Set ℝ, (∀ x ∈ s, HasDerivAt y (ρ x) x) ∧ MeasurableSet s ∧ volume sᶜ = 0 := by
    obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
    refine ⟨tᶜ, fun x hx => ?_, htm.compl, by rwa [compl_compl]⟩
    by_contra hcon
    exact hx (ht hcon)
  have h1 := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hsm (fun x hx => (hs x hx).hasDerivWithinAt)
    (H.y_mono.monotoneOn s) φ
  have h2 : (∫⁻ x, ENNReal.ofReal (ρ x) * φ (y x)) = ∫⁻ x in s, ENNReal.ofReal (ρ x) * φ (y x) := by
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr (by simpa [compl_def] using hsae)
  rw [h2, ← h1]
  exact setLIntegral_le_lintegral _ _

/-- The part of the distance that comes from the reference, also where the density of the datum is small. -/
lemma ref_part (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) {K : ℝ} (hK : 1 ≤ K) {D : ℝ → ℝ}
    (hD0 : ∀ y', 0 ≤ D y') (hDK : ∀ y', D y' ≤ K) (hDi : (∫⁻ y', ENNReal.ofReal (D y' ^ 2)) ≤ ENNReal.ofReal K) :
    (∫⁻ x, ENNReal.ofReal (D (y x) ^ 2)) ≤ ENNReal.ofReal (2 / r₀ * K + 16 * C * K ^ 2 / r₀ ^ 2 * h) := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have hr := H.r0
  have hr1 := H.r1
  have hK0 : 0 < K := by linarith
  have hpt : ∀ x, ENNReal.ofReal (D (y x) ^ 2) ≤ ENNReal.ofReal (2 / r₀) * (ENNReal.ofReal (ρ x) * ENNReal.ofReal (D (y x) ^ 2))
      + ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2) * E x := by
    intro x
    have hd0 := hD0 (y x)
    have hdK := hDK (y x)
    set d := D (y x)
    rcases le_total (r₀ / 2) (ρ x) with hx | hx
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_mul (H.ρ0 x), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ 2 / r₀ * ρ x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
      calc d ^ 2 = 1 * d ^ 2 := by ring
        _ ≤ (2 / r₀ * ρ x) * d ^ 2 := by gcongr
        _ = _ := by ring
    · refine le_add_left ?_
      have hs : r₀ / (4 * C) ∈ Icc (0 : ℝ) C⁻¹ := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        field_simp
        linarith
      have h1 := H.young x _ hs
      have h2 : r₀ / 2 ≤ |ρ x - ρR x| := by
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith [H.Rge x]
      have h3 : ENNReal.ofReal (r₀ ^ 2 / (16 * C)) + ENNReal.ofReal (C * (r₀ / (4 * C)) ^ 2) ≤
          E x + ENNReal.ofReal (C * (r₀ / (4 * C)) ^ 2) := by
        refine le_trans ?_ h1
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc r₀ ^ 2 / (16 * C) + C * (r₀ / (4 * C)) ^ 2 = r₀ / (4 * C) * (r₀ / 2) := by field_simp; ring
          _ ≤ _ := by gcongr
      have h4 : ENNReal.ofReal (r₀ ^ 2 / (16 * C)) ≤ E x := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h3
      calc ENNReal.ofReal (d ^ 2) ≤ ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2 * (r₀ ^ 2 / (16 * C))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : 16 * C * K ^ 2 / r₀ ^ 2 * (r₀ ^ 2 / (16 * C)) = K ^ 2 := by field_simp
            rw [this]; gcongr
        _ = ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2) * ENNReal.ofReal (r₀ ^ 2 / (16 * C)) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ _ := by gcongr
  calc (∫⁻ x, ENNReal.ofReal (D (y x) ^ 2))
      ≤ ∫⁻ x, (ENNReal.ofReal (2 / r₀) * (ENNReal.ofReal (ρ x) * ENNReal.ofReal (D (y x) ^ 2))
          + ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2) * E x) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 / r₀) * (∫⁻ x, ENNReal.ofReal (ρ x) * ENNReal.ofReal (D (y x) ^ 2))
          + ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2) * ∫⁻ x, E x := by
        rw [lintegral_add_right _ (H.Em.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 / r₀) * ENNReal.ofReal K + ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2) * ENNReal.ofReal h := by
        gcongr
        · exact (H.subst_y (fun y' => ENNReal.ofReal (D y' ^ 2))).trans hDi
        · exact H.Eint
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The part of the distance that comes from the two mass coordinates. -/
lemma wave_part (H : StartDat C r₀ h t₀ x₀ ρ ρR E y) {K₀ A : ℝ} (hK : 0 ≤ K₀) (hA : A = 2 / r₀ * (K₀ + 2 * C / r₀))
    {W : ℝ → State} {L R : State} (hW : ∀ η η', stateDist (W η) (W η') ≤ K₀ * |η - η'|)
    (hWL : ∀ η ≤ -K₀, W η = L) (hWR : ∀ η ≥ K₀, W η = R) :
    (∫⁻ x, ENNReal.ofReal (stateDist (W ((∫ r in x₀..x, ρR r) / t₀)) (W (y x / t₀)) ^ 2)) ≤
      ENNReal.ofReal (2 * A * K₀ ^ 2 * (C + A) ^ 2 * (h + 1)) := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have hr := H.r0
  have ht0 : 0 < t₀ := by linarith [H.ht]
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hpt : ∀ x, ENNReal.ofReal (stateDist (W ((∫ r in x₀..x, ρR r) / t₀)) (W (y x / t₀)) ^ 2) ≤
      (Icc (x₀ - A * t₀) (x₀ + A * t₀)).indicator
        (fun _ => ENNReal.ofReal (K₀ ^ 2 * (C + A) ^ 2 * (h + 1) / t₀)) x := by
    intro x
    by_cases hx : x ∈ Icc (x₀ - A * t₀) (x₀ + A * t₀)
    · rw [indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hW ((∫ r in x₀..x, ρR r) / t₀) (y x / t₀)
      have h2 := H.near hA0 (x := x) (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have h3 := stateDist_nonneg (W ((∫ r in x₀..x, ρR r) / t₀)) (W (y x / t₀))
      have e : (∫ r in x₀..x, ρR r) / t₀ - y x / t₀ = -((∫ r in x₀..x, (ρ r - ρR r)) / t₀) := by
        rw [H.y_eq x]; ring
      rw [e, abs_neg] at h1
      calc _ ≤ (K₀ * |(∫ r in x₀..x, (ρ r - ρR r)) / t₀|) ^ 2 := by gcongr
        _ = K₀ ^ 2 * (∫ r in x₀..x, (ρ r - ρR r)) ^ 2 / t₀ ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ K₀ ^ 2 * ((C + A) ^ 2 * (h + 1) * t₀) / t₀ ^ 2 := by gcongr
        _ = _ := by field_simp
    · rw [indicator_of_notMem hx]
      have : W ((∫ r in x₀..x, ρR r) / t₀) = W (y x / t₀) := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hx | hx
        · obtain ⟨h1, h2⟩ := H.far_left hK hA hx.le
          rw [hWL _ h1, hWL _ h2]
        · obtain ⟨h1, h2⟩ := H.far_right hK hA hx.le
          rw [hWR _ h1, hWR _ h2]
      rw [this, stateDist_self]
      simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

end StartDat

end GasFollowsEuler
