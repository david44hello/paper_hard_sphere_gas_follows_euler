-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_Core

import Mathlib.Tactic

@[expose] public section

/-! # Auxiliary lemmas for the stability of the linearized equation -/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Scalar inequality along a path -/

lemma linS_scalar_one {y D k : ℝ → ℝ} {a t L h : ℝ} (hat : a ≤ t) (hh : 0 ≤ h)
    (hi : IntervalIntegrable D volume a t)
    (hy : ∀ s ∈ Icc a t, y s = y a + ∫ r in a..s, D r)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc a t), 0 ≤ k s ∧ D s + k s * y s ≤ k s * L + h) :
    y t ≤ max (y a) L + h * (t - a) := by
  set Λ := max (y a) L with hΛ
  have hcont : ContinuousOn y (Icc a t) := by
    have h1 : ContinuousOn (fun s => y a + ∫ r in a..s, D r) (Icc a t) := by
      have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
      rw [uIcc_of_le hat] at this
      exact continuousOn_const.add this
    exact h1.congr hy
  let S : Set ℝ := {s | s ∈ Icc a t ∧ y s ≤ Λ}
  have hS : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset hS (fun s hs => hs.1)
  have hSn : S.Nonempty := ⟨a, ⟨le_rfl, hat⟩, le_max_left _ _⟩
  have hr := hSc.sSup_mem hSn
  set r := sSup S with hrdef
  have har : a ≤ r := hr.1.1
  have hrt : r ≤ t := hr.1.2
  have hpos : ∀ s ∈ Ioc r t, Λ < y s := by
    intro s hs
    by_contra! hz
    exact not_lt_of_ge (le_csSup hSc.bddAbove ⟨⟨har.trans hs.1.le, hs.2⟩, hz⟩) hs.1
  have hir : IntervalIntegrable D volume a r :=
    hi.mono_set (by rw [uIcc_of_le hat, uIcc_of_le har]; exact Icc_subset_Icc_right hrt)
  have hirt : IntervalIntegrable D volume r t :=
    hi.mono_set (by rw [uIcc_of_le hat, uIcc_of_le hrt]; exact Icc_subset_Icc_left har)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hir hirt
  have h1 := hy t ⟨hat, le_rfl⟩
  have h2 := hy r hr.1
  have h3 : (∫ s in r..t, D s) ≤ h * (t - r) := by
    have hc : (∫ _s in r..t, h) = h * (t - r) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hc, intervalIntegral.integral_of_le hrt, intervalIntegral.integral_of_le hrt]
    refine integral_mono_ae hirt.1 (integrable_const _) ?_
    have hd' := ae_mono (Measure.restrict_mono
      (show Ioc r t ⊆ Ioc a t from fun _ hs => ⟨har.trans_lt hs.1, hs.2⟩) le_rfl) hd
    filter_upwards [hd', ae_restrict_mem measurableSet_Ioc] with s hs hmem
    have h4 : L ≤ y s := (le_max_right _ _).trans (hpos s hmem).le
    nlinarith [hs.1, hs.2, mul_nonneg hs.1 (sub_nonneg.mpr h4)]
  have h5 : h * (t - r) ≤ h * (t - a) := mul_le_mul_of_nonneg_left (by linarith) hh
  linarith [hr.2]

lemma linS_scalar_abs {y D k : ℝ → ℝ} {a t L h : ℝ} (hat : a ≤ t) (hh : 0 ≤ h)
    (hi : IntervalIntegrable D volume a t)
    (hy : ∀ s ∈ Icc a t, y s = y a + ∫ r in a..s, D r)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc a t), 0 ≤ k s ∧ |D s + k s * y s| ≤ k s * L + h) :
    |y t| ≤ max |y a| L + h * (t - a) := by
  have h1 := linS_scalar_one hat hh hi hy (k := k) (L := L) (by
    filter_upwards [hd] with s hs
    exact ⟨hs.1, (le_abs_self _).trans hs.2⟩)
  have h2 := linS_scalar_one (y := fun s => -y s) (D := fun s => -D s) hat hh hi.neg
    (fun s hs => by
      simp only [intervalIntegral.integral_neg]
      rw [hy s hs]; ring) (k := k) (L := L) (by
    filter_upwards [hd] with s hs
    refine ⟨hs.1, le_trans (le_of_eq (by ring)) ((neg_le_abs _).trans hs.2)⟩)
  have h3 : max (y a) L ≤ max |y a| L := max_le_max (le_abs_self _) le_rfl
  have h4 : max (-y a) L ≤ max |y a| L := max_le_max (neg_le_abs _) le_rfl
  rcases abs_cases (y t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

/-! ### Velocity estimates -/

private lemma linS_kernel_int {p A : ℝ} (H : CitedInputs) (hp : 6 < p) (hA : 0 ≤ A)
    {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfn : ∀ w, 0 ≤ f w) (hgn : ∀ w, 0 ≤ g w)
    (hfb : ∀ᵐ w : Vec3 ∂volume, f w ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) (v : Vec3) :
    Integrable (core_kernel f g v) (volume.prod sphereProb) :=
  core_kernel_integrable H.carleman hp hA hf hg hfn hgn hfb hgb v

lemma linS_measurable_ang : Measurable ang := core_ang_meas

lemma linS_dist_le (v w : Vec3) : ‖v - w‖ ≤ 2 * ang v * ang w := by
  have hv := ang_pos v
  have hw := ang_pos w
  have h1 := mul_le_mul_of_nonneg_left (one_le_ang w) hv.le
  have h2 := mul_le_mul_of_nonneg_right (one_le_ang v) hw.le
  nlinarith [norm_sub_le v w, norm_le_ang v, norm_le_ang w]

/-- `ang · g` is integrable for `g` with the weight `p > 6`. -/
lemma linS_int_ang {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) : Integrable (fun w => ang w * g w) := by
  have ha := linS_measurable_ang
  have h1 := (integrable_ang_rpow_neg (show (3 : ℝ) < p - 1 by linarith)).const_mul A
  refine h1.mono' (ha.mul hg).aestronglyMeasurable ?_
  filter_upwards [hb] with w hw
  have hw' := ang_pos w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw'.le (hn w))]
  calc ang w * g w ≤ ang w * (A * ang w ^ (-p)) := mul_le_mul_of_nonneg_left hw hw'.le
    _ = A * ang w ^ (-(p - 1)) := by
      rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add hw', Real.rpow_one]; ring

lemma linS_int_nu {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * g w) := by
  refine ((linS_int_ang hp hg hn hb).const_mul (2 * ang v)).mono'
    (by fun_prop : Measurable fun w => ‖v - w‖ * g w).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hn w))]
  calc _ ≤ (2 * ang v * ang w) * g w := mul_le_mul_of_nonneg_right (linS_dist_le v w) (hn w)
    _ = _ := by ring

lemma linS_nu_le {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) (v : Vec3) :
    nu g v ≤ 2 * ang v * ∫ w, ang w * g w := by
  unfold nu
  rw [← integral_const_mul]
  refine integral_mono (linS_int_nu hp hg hn hb v) ((linS_int_ang hp hg hn hb).const_mul _) ?_
  intro w
  calc _ ≤ (2 * ang v * ang w) * g w := mul_le_mul_of_nonneg_right (linS_dist_le v w) (hn w)
    _ = _ := by ring

lemma linS_int_ang_le {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) :
    ∫ w, ang w * g w ≤ A * ∫ w : Vec3, ang w ^ (-(p - 1)) := by
  rw [← integral_const_mul]
  refine integral_mono_ae (linS_int_ang hp hg hn hb)
    ((integrable_ang_rpow_neg (show (3 : ℝ) < p - 1 by linarith)).const_mul A) ?_
  filter_upwards [hb] with w hw
  have hw' := ang_pos w
  calc ang w * g w ≤ ang w * (A * ang w ^ (-p)) := mul_le_mul_of_nonneg_left hw hw'.le
    _ = A * ang w ^ (-(p - 1)) := by
      rw [show -(p - 1) = 1 + -p by ring, Real.rpow_add hw', Real.rpow_one]; ring

lemma linS_norm_le {p A : ℝ} {g : Vec3 → ℝ} (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) :
    weightedSupENNVel p g ≤ ENNReal.ofReal A := by
  unfold weightedSupENNVel
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hb] with w hw
  have hw' := ang_pos w
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (hn w)]
  calc ang w ^ p * g w ≤ ang w ^ p * (A * ang w ^ (-p)) :=
        mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hw'.le _)
    _ = A * (ang w ^ p * ang w ^ (-p)) := by ring
    _ = A := by rw [← Real.rpow_add hw', add_neg_cancel, Real.rpow_zero, mul_one]

lemma linS_int_ang_sq {p A : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g) (hn : ∀ w, 0 ≤ g w)
    (hb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p)) :
    Integrable (fun w => ang w ^ 2 * g w) ∧
      ∫ w, ang w ^ 2 * g w ≤ A * ∫ w : Vec3, ang w ^ (-(p - 2)) := by
  have ha := linS_measurable_ang
  have h1 := (integrable_ang_rpow_neg (show (3 : ℝ) < p - 2 by linarith)).const_mul A
  have h2 : ∀ᵐ w : Vec3, ang w ^ 2 * g w ≤ A * ang w ^ (-(p - 2)) := by
    filter_upwards [hb] with w hw
    have hw' := ang_pos w
    calc ang w ^ 2 * g w ≤ ang w ^ 2 * (A * ang w ^ (-p)) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = A * ang w ^ (-(p - 2)) := by
        rw [show -(p - 2) = 2 + -p by ring, Real.rpow_add hw', Real.rpow_two]; ring
  have h3 : Integrable fun w => ang w ^ 2 * g w := by
    refine h1.mono' ((ha.pow_const 2).mul hg).aestronglyMeasurable ?_
    filter_upwards [h2] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hn w))]
    exact hw
  refine ⟨h3, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae h3 h1 h2

set_option maxHeartbeats 1000000 in
/-- The gain term of the linearized equation. The bound of Zhu for `Q⁺(F, F)` is polarized with `F = G + λ h / Y`. -/
lemma linS_gain (H : CitedInputs) {p W : ℝ} (hp : 6 < p) (hW : 0 < W) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 4), ∃ C ≥ (1 : ℝ), ∀ G h : Vec3 → ℝ, Measurable G → Measurable h →
      (∀ w, 0 ≤ G w) → (∀ w, 0 ≤ h w) → (∀ᵐ w : Vec3 ∂volume, G w ≤ W * ang w ^ (-p)) →
      ∀ Y : ℝ, 0 < Y → (∀ᵐ w : Vec3 ∂volume, h w ≤ Y * ang w ^ (-p)) → ∀ v : Vec3,
        ang v ^ p * (Qplus G h v + Qplus h G v) ≤
          (1 - 2 * η) * nu G v * Y + C * ang v * (∫ w, ang w * h w) + C * Y / ang v := by
  obtain ⟨ζ, Cp, hζ0, hζ1, hCp, hZ⟩ := H.gainLoss p hp
  set I1 := ∫ w : Vec3, ang w ^ (-(p - 2)) with hI1
  have hI1n : 0 ≤ I1 := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  set lam := 4 * W / ζ with hlam
  have hlam0 : 0 < lam := by positivity
  have hWl : W / lam = ζ / 4 := by rw [hlam]; field_simp
  let K := W + lam
  have hK : 0 < K := by positivity
  let C2 := Cp * ((1 + 1 / ζ) * (1 / ζ) * (K * I1))
  have hC2 : 0 ≤ C2 := by positivity
  let C := 1 + 2 * K + K / lam * C2
  have hC : 1 ≤ C := by
    have : 0 ≤ 2 * K + K / lam * C2 := by positivity
    simp only [C]; linarith
  refine ⟨ζ / 4, ⟨by linarith, by linarith⟩, C, hC, ?_⟩
  intro G h hG hh hGn hhn hGb Y hY hhb v
  have hv := ang_pos v
  have hvp : 0 ≤ ang v ^ p := Real.rpow_nonneg hv.le _
  let c := lam / Y
  have hc : 0 < c := by positivity
  let F : Vec3 → ℝ := fun w => G w + c * h w
  have hF : Measurable F := hG.add (hh.const_mul c)
  have hFn : ∀ w, 0 ≤ F w := fun w => add_nonneg (hGn w) (mul_nonneg hc.le (hhn w))
  have hcY : c * Y = lam := by simp only [c]; field_simp
  have hFb : ∀ᵐ w : Vec3 ∂volume, F w ≤ K * ang w ^ (-p) := by
    filter_upwards [hGb, hhb] with w h1 h2
    have h3 := mul_le_mul_of_nonneg_left h2 hc.le
    calc F w ≤ W * ang w ^ (-p) + c * (Y * ang w ^ (-p)) := add_le_add h1 h3
      _ = (W + c * Y) * ang w ^ (-p) := by ring
      _ = K * ang w ^ (-p) := by rw [hcY]
  have hnorm := linS_norm_le hFn hFb
  have hnorm' : weightedNormVel p F ≤ K := by
    unfold weightedNormVel
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
    rwa [ENNReal.toReal_ofReal hK.le] at this
  have hZv := hZ F hF hFn (lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top) v
  -- frequencies
  have hiG := linS_int_nu hp hG hGn hGb v
  have hih := linS_int_nu hp hh hhn hhb v
  have hnuF : nu F v = nu G v + c * nu h v := by
    unfold nu
    rw [← integral_const_mul, ← integral_add hiG (hih.const_mul c)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [F]; ring
  have hnuG : 0 ≤ nu G v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hGn w)
  have hnuh : 0 ≤ nu h v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hhn w)
  have hnuF0 : 0 ≤ nu F v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hFn w)
  -- the tail
  have hT : (∫ w in {w : Vec3 | ζ * ang v ≤ ang w}, |w 0 - v 0| * F w) ≤
      (1 + 1 / ζ) * (1 / ζ) * (K * I1) / ang v := by
    obtain ⟨hangF, hangFle⟩ := linS_int_ang_sq hp hF hFn hFb
    have hSm : MeasurableSet {w : Vec3 | ζ * ang v ≤ ang w} :=
      measurableSet_le measurable_const linS_measurable_ang
    have hz : 0 ≤ (1 + 1 / ζ) * (1 / ζ) / ang v := by positivity
    have hle : ∀ w ∈ {w : Vec3 | ζ * ang v ≤ ang w},
        |w 0 - v 0| * F w ≤ (1 + 1 / ζ) * (1 / ζ) / ang v * (ang w ^ 2 * F w) := by
      intro w hw
      have hw' : ζ * ang v ≤ ang w := hw
      have hw0 := ang_pos w
      have h1 : |w 0 - v 0| ≤ ‖w - v‖ := PiLp.norm_apply_le (w - v) 0
      have h2 : ang v ≤ 1 / ζ * ang w := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hζ0]; linarith
      have h3 : |w 0 - v 0| ≤ (1 + 1 / ζ) * ang w := by
        have := norm_sub_le w v
        have := norm_le_ang w
        have := norm_le_ang v
        linarith
      have h4 : 1 ≤ 1 / ζ / ang v * ang w := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hv]; linarith
      have h5 : |w 0 - v 0| ≤ (1 + 1 / ζ) * (1 / ζ) / ang v * ang w ^ 2 := by
        calc _ ≤ (1 + 1 / ζ) * ang w * 1 := by rw [mul_one]; exact h3
          _ ≤ (1 + 1 / ζ) * ang w * (1 / ζ / ang v * ang w) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = _ := by ring
      calc _ ≤ ((1 + 1 / ζ) * (1 / ζ) / ang v * ang w ^ 2) * F w := mul_le_mul_of_nonneg_right h5 (hFn w)
        _ = _ := by ring
    calc _ ≤ ∫ w in {w : Vec3 | ζ * ang v ≤ ang w}, (1 + 1 / ζ) * (1 / ζ) / ang v * (ang w ^ 2 * F w) := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hFn w))
            (hangF.const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_mem hSm] with w hw
          exact hle w hw
      _ ≤ ∫ w, (1 + 1 / ζ) * (1 / ζ) / ang v * (ang w ^ 2 * F w) :=
          setIntegral_le_integral (hangF.const_mul _)
            (Eventually.of_forall fun w => mul_nonneg hz (mul_nonneg (sq_nonneg _) (hFn w)))
      _ = (1 + 1 / ζ) * (1 / ζ) / ang v * ∫ w, ang w ^ 2 * F w := integral_const_mul _ _
      _ ≤ (1 + 1 / ζ) * (1 / ζ) / ang v * (K * I1) := mul_le_mul_of_nonneg_left hangFle hz
      _ = _ := by ring
  -- polarization
  let A := max K (max W Y)
  have hA : 0 ≤ A := hK.le.trans (le_max_left _ _)
  have hup : ∀ {B : ℝ} {f : Vec3 → ℝ}, B ≤ A → (∀ᵐ w : Vec3 ∂volume, f w ≤ B * ang w ^ (-p)) →
      ∀ᵐ w : Vec3 ∂volume, f w ≤ A * ang w ^ (-p) := by
    intro B f hB hf
    filter_upwards [hf] with w hw
    exact hw.trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (ang_pos w).le _))
  have hFb' := hup (le_max_left _ _) hFb
  have hGb' := hup ((le_max_left _ _).trans (le_max_right _ _)) hGb
  have hhb' := hup ((le_max_right _ _).trans (le_max_right _ _)) hhb
  have kF := linS_kernel_int H hp hA hF hF hFn hFn hFb' hFb' v
  have k1 := linS_kernel_int H hp hA hG hh hGn hhn hGb' hhb' v
  have k2 := linS_kernel_int H hp hA hh hG hhn hGn hhb' hGb' v
  have hpol : c * (Qplus G h v + Qplus h G v) ≤ Qplus F F v := by
    rw [← core_kernel_integral kF, ← core_kernel_integral k1, ← core_kernel_integral k2,
      ← integral_add k1 k2, ← integral_const_mul]
    refine integral_mono ((k1.add k2).const_mul c) kF ?_
    intro z
    simp only [core_kernel, F, Pi.add_apply]
    rw [← mul_add, ← mul_assoc, mul_comm c, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    set a := G (vPost v z.1 z.2.1)
    set b := G (wPost v z.1 z.2.1)
    set a' := h (vPost v z.1 z.2.1)
    set b' := h (wPost v z.1 z.2.1)
    have e1 : 0 ≤ a * b := mul_nonneg (hGn _) (hGn _)
    have e2 : 0 ≤ (c * a') * (c * b') :=
      mul_nonneg (mul_nonneg hc.le (hhn _)) (mul_nonneg hc.le (hhn _))
    nlinarith
  have hnuh' := linS_nu_le hp hh hhn hhb v
  set m1 := ∫ w, ang w * h w
  -- conclusion
  have h1 : c * (ang v ^ p * (Qplus G h v + Qplus h G v)) ≤
      K * ((1 - ζ) * (nu G v + c * nu h v) + C2 / ang v) := by
    calc c * (ang v ^ p * (Qplus G h v + Qplus h G v))
        = ang v ^ p * (c * (Qplus G h v + Qplus h G v)) := by ring
      _ ≤ ang v ^ p * Qplus F F v := mul_le_mul_of_nonneg_left hpol hvp
      _ ≤ _ := hZv
      _ ≤ weightedNormVel p F * ((1 - ζ) * nu F v + C2 / ang v) := by
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have := mul_le_mul_of_nonneg_left hT hCp.le
          simp only [C2]; rw [← mul_div_assoc] at this; linarith
      _ ≤ K * ((1 - ζ) * nu F v + C2 / ang v) := by
          refine mul_le_mul_of_nonneg_right hnorm' ?_
          have : 0 ≤ (1 - ζ) * nu F v := mul_nonneg (by linarith) hnuF0
          have : 0 ≤ C2 / ang v := by positivity
          linarith
      _ = _ := by rw [hnuF]
  have h2 : ang v ^ p * (Qplus G h v + Qplus h G v) ≤
      (1 / c) * (K * ((1 - ζ) * (nu G v + c * nu h v) + C2 / ang v)) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; linarith
  have h3 : (1 / c) * (K * ((1 - ζ) * (nu G v + c * nu h v) + C2 / ang v)) =
      (K / lam) * (1 - ζ) * nu G v * Y + K * (1 - ζ) * nu h v + (K / lam * C2) * Y / ang v := by
    simp only [c]; field_simp
  have h4 : (K / lam) * (1 - ζ) ≤ 1 - 2 * (ζ / 4) := by
    have : K / lam = 1 + ζ / 4 := by
      simp only [K]; rw [add_div, hWl, div_self hlam0.ne']; ring
    rw [this]; nlinarith
  have h5 : (K / lam) * (1 - ζ) * nu G v * Y ≤ (1 - 2 * (ζ / 4)) * nu G v * Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hnuG) hY.le
  have h6 : K * (1 - ζ) * nu h v ≤ (2 * K) * ang v * m1 := by
    calc K * (1 - ζ) * nu h v ≤ K * 1 * nu h v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK.le) hnuh
      _ ≤ K * 1 * (2 * ang v * m1) := mul_le_mul_of_nonneg_left hnuh' (by linarith)
      _ = _ := by ring
  have hm1 : 0 ≤ m1 := integral_nonneg fun w => mul_nonneg (ang_pos w).le (hhn w)
  have h7 : (2 * K) * ang v * m1 ≤ C * ang v * m1 := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hv.le) hm1
    have : 0 ≤ K / lam * C2 := by positivity
    simp only [C]; linarith
  have h8 : (K / lam * C2) * Y / ang v ≤ C * Y / ang v := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hY.le) hv.le
    simp only [C]; linarith
  linarith

lemma linS_Qbilin_abs {p A : ℝ} (H : CitedInputs) (hp : 6 < p) (hA : 0 ≤ A) {G g : Vec3 → ℝ}
    (hG : Measurable G) (hg : Measurable g) (hGn : ∀ w, 0 ≤ G w)
    (hGb : ∀ᵐ w : Vec3 ∂volume, G w ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3 ∂volume, |g w| ≤ A * ang w ^ (-p)) (v : Vec3) :
    |2 * Qbilin G g v + nu G v * g v| ≤
      (Qplus G (fun w => |g w|) v + Qplus (fun w => |g w|) G v) + G v * nu (fun w => |g w|) v := by
  let h : Vec3 → ℝ := fun w => |g w|
  have hh : Measurable h := by fun_prop
  have hhn : ∀ w, 0 ≤ h w := fun w => abs_nonneg _
  have k1 := linS_kernel_int H hp hA hG hh hGn hhn hGb hgb v
  have k2 := linS_kernel_int H hp hA hh hG hhn hGn hgb hGb v
  have e1 : ∀ z, ‖core_kernel G g v z‖ = core_kernel G h v z := by
    intro z
    simp only [core_kernel, h, norm_mul, Real.norm_eq_abs, abs_norm, abs_of_nonneg (hGn _)]
  have e2 : ∀ z, ‖core_kernel g G v z‖ = core_kernel h G v z := by
    intro z
    simp only [core_kernel, h, norm_mul, Real.norm_eq_abs, abs_norm, abs_of_nonneg (hGn _)]
  have k1' : Integrable (core_kernel G g v) (volume.prod sphereProb) :=
    k1.mono' (core_kernel_meas hG hg v).aestronglyMeasurable (Eventually.of_forall fun z => (e1 z).le)
  have k2' : Integrable (core_kernel g G v) (volume.prod sphereProb) :=
    k2.mono' (core_kernel_meas hg hG v).aestronglyMeasurable (Eventually.of_forall fun z => (e2 z).le)
  have q1 : |Qplus G g v| ≤ Qplus G h v := by
    rw [← core_kernel_integral k1, ← core_kernel_integral k1', ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall e1)))
  have q2 : |Qplus g G v| ≤ Qplus h G v := by
    rw [← core_kernel_integral k2, ← core_kernel_integral k2', ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall e2)))
  have q3 : |nu g v| ≤ nu h v := by
    unfold nu
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun w => ?_)))
    simp only [h, norm_mul, Real.norm_eq_abs, abs_norm]
  have q4 : |G v * nu g v| ≤ G v * nu h v := by
    rw [abs_mul, abs_of_nonneg (hGn v)]
    exact mul_le_mul_of_nonneg_left q3 (hGn v)
  have e : 2 * Qbilin G g v + nu G v * g v = Qplus G g v + Qplus g G v - G v * nu g v := by
    unfold Qbilin; ring
  rw [e]
  calc |Qplus G g v + Qplus g G v - G v * nu g v|
      ≤ |Qplus G g v + Qplus g G v| + |G v * nu g v| := abs_sub _ _
    _ ≤ (|Qplus G g v| + |Qplus g G v|) + |G v * nu g v| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by linarith

/-- The right side of the linearized equation without the loss term `ν_G g`. -/
lemma linS_rhs (H : CitedInputs) {p W : ℝ} (hp : 6 < p) (hW : 0 < W) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 4), ∃ C ≥ (1 : ℝ), ∀ G g : Vec3 → ℝ, Measurable G → Measurable g →
      (∀ w, 0 ≤ G w) → (∀ᵐ w : Vec3 ∂volume, G w ≤ W * ang w ^ (-p)) →
      ∀ Y : ℝ, 0 < Y → (∀ᵐ w : Vec3 ∂volume, |g w| ≤ Y * ang w ^ (-p)) → ∀ v : Vec3,
        G v ≤ W * ang v ^ (-p) →
        ang v ^ p * |2 * Qbilin G g v + nu G v * g v| ≤
          (1 - 2 * η) * nu G v * Y + C * ang v * (∫ w, ang w * |g w|) + C * Y / ang v := by
  obtain ⟨η, hη, C, hC, hgain⟩ := linS_gain H hp hW
  refine ⟨η, hη, C + 2 * W, by linarith, ?_⟩
  intro G g hG hg hGn hGb Y hY hgb v hGv
  have hv := ang_pos v
  have hvp : 0 ≤ ang v ^ p := Real.rpow_nonneg hv.le _
  have hh : Measurable fun w => |g w| := by fun_prop
  have hhn : ∀ w, 0 ≤ |g w| := fun w => abs_nonneg _
  have h1 := hgain G (fun w => |g w|) hG hh hGn hhn hGb Y hY hgb v
  let A := max W Y
  have hA : 0 ≤ A := hW.le.trans (le_max_left _ _)
  have hGb' : ∀ᵐ w : Vec3 ∂volume, G w ≤ A * ang w ^ (-p) := by
    filter_upwards [hGb] with w hw
    exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (ang_pos w).le _))
  have hgb' : ∀ᵐ w : Vec3 ∂volume, |g w| ≤ A * ang w ^ (-p) := by
    filter_upwards [hgb] with w hw
    exact hw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (ang_pos w).le _))
  have h2 := linS_Qbilin_abs H hp hA hG hg hGn hGb' hgb' v
  have h3 := linS_nu_le hp hh hhn hgb v
  have hm1 : 0 ≤ ∫ w, ang w * |g w| := integral_nonneg fun w => mul_nonneg (ang_pos w).le (hhn w)
  set m1 := ∫ w, ang w * |g w|
  have h4 : ang v ^ p * (G v * nu (fun w => |g w|) v) ≤ W * (2 * ang v * m1) := by
    calc ang v ^ p * (G v * nu (fun w => |g w|) v)
        ≤ ang v ^ p * ((W * ang v ^ (-p)) * (2 * ang v * m1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hvp
          exact mul_le_mul hGv h3 (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hhn w))
            ((hGn v).trans hGv)
      _ = (ang v ^ p * ang v ^ (-p)) * (W * (2 * ang v * m1)) := by ring
      _ = _ := by rw [← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero, one_mul]
  have h5 : 0 ≤ 2 * W * Y / ang v := by positivity
  calc ang v ^ p * |2 * Qbilin G g v + nu G v * g v|
      ≤ ang v ^ p * ((Qplus G (fun w => |g w|) v + Qplus (fun w => |g w|) G v) +
          G v * nu (fun w => |g w|) v) := mul_le_mul_of_nonneg_left h2 hvp
    _ ≤ ((1 - 2 * η) * nu G v * Y + C * ang v * m1 + C * Y / ang v) + W * (2 * ang v * m1) := by
        rw [mul_add]; exact add_le_add h1 h4
    _ = (1 - 2 * η) * nu G v * Y + (C + 2 * W) * ang v * m1 + (C + 2 * W) * Y / ang v
          - 2 * W * Y / ang v := by ring
    _ ≤ _ := by linarith

end GasFollowsEuler
