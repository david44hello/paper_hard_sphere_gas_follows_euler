-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.LinStability

public import BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

import Mathlib.Tactic

@[expose] public section

/-! # Auxiliary lemmas for the stability near the Maxwellian: estimates for functions of the velocity

The estimates of the collision operator and the decay of the linear homogeneous equation with a source. -/

namespace GasFollowsEuler.HomNear

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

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

lemma hom_Qplus_symm (g h : Vec3 → ℝ) (v : Vec3) : Qplus h g v = Qplus g h v := near_Qplus_symm g h v

lemma hom_potential {Y r : ℝ} (hY : 0 ≤ Y) (hr : 0 < r) {h : Vec3 → ℝ} (hhn : ∀ w, 0 ≤ h w)
    (hhi : Integrable h) (hhb : ∀ᵐ w : Vec3, h w ≤ Y) (hhm : Measurable h) (v : Vec3) :
    (∫⁻ w : Vec3, ENNReal.ofReal (h w) / ENNReal.ofReal ‖v - w‖) ≤
      ENNReal.ofReal (Y * (2 * Real.pi * r ^ 2) + 1 / r * ∫ w, h w) := by
  let F : Vec3 → ℝ≥0∞ := (Metric.closedBall (0 : Vec3) r).indicator fun u => (ENNReal.ofReal ‖(0 : Vec3) - u‖)⁻¹
  have hFm : Measurable F := Measurable.indicator (by fun_prop) measurableSet_closedBall
  have hF : (∫⁻ w, F (v - w)) ≤ ENNReal.ofReal (2 * Real.pi * r ^ 2) := by
    rw [lintegral_sub_left_eq_self F v]
    simp only [F]
    rw [lintegral_indicator measurableSet_closedBall]
    exact lintegral_ball_inv_norm_le 0 hr.le
  have hpt : ∀ᵐ w : Vec3, ENNReal.ofReal (h w) / ENNReal.ofReal ‖v - w‖ ≤
      ENNReal.ofReal Y * F (v - w) + ENNReal.ofReal (1 / r) * ENNReal.ofReal (h w) := by
    filter_upwards [hhb] with w hw
    by_cases hd : v - w ∈ Metric.closedBall (0 : Vec3) r
    · refine le_add_right ?_
      simp only [F, indicator_of_mem hd, zero_sub, norm_neg]
      rw [ENNReal.div_eq_inv_mul, mul_comm]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _
    · refine le_add_left ?_
      have hd' : r < ‖v - w‖ := by simpa using hd
      rw [ENNReal.div_eq_inv_mul, one_div, ENNReal.ofReal_inv_of_pos hr]
      exact mul_le_mul_left (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hd'.le)) _
  calc _ ≤ ∫⁻ w, (ENNReal.ofReal Y * F (v - w) + ENNReal.ofReal (1 / r) * ENNReal.ofReal (h w)) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal Y * (∫⁻ w, F (v - w)) + ENNReal.ofReal (1 / r) * ∫⁻ w, ENNReal.ofReal (h w) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
    _ ≤ ENNReal.ofReal Y * ENNReal.ofReal (2 * Real.pi * r ^ 2) +
          ENNReal.ofReal (1 / r) * ENNReal.ofReal (∫ w, h w) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall hhn)]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hY, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)]
        exact mul_nonneg (by positivity) (integral_nonneg hhn)

lemma hom_bound_const {p A : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A) (w : Vec3) : A * ang w ^ (-p) ≤ A := by
  refine mul_le_of_le_one_right hA ?_
  simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (show -p ≤ (0 : ℝ) by linarith)

/-- Integrability of a function with the weight `p > 6`, and its integral is at most `∫ ang · h`. -/
lemma hom_int_le {p A : ℝ} (hp : 6 < p) {h : Vec3 → ℝ} (hh : Measurable h) (hn : ∀ w, 0 ≤ h w)
    (hb : ∀ᵐ w : Vec3, h w ≤ A * ang w ^ (-p)) : Integrable h ∧ ∫ w, h w ≤ ∫ w, ang w * h w := by
  have h1 := linS_int_ang hp hh hn hb
  have h2 : ∀ w, h w ≤ ang w * h w := fun w => le_mul_of_one_le_left (hn w) (one_le_ang w)
  have h3 : Integrable h := h1.mono' hh.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hn w)]; exact h2 w)
  exact ⟨h3, integral_mono h3 h1 h2⟩

set_option maxHeartbeats 1000000 in
/-- The right side of the linearized equation without the loss term, if the loss is bounded from below: all of it is
absorbed by the loss, up to the integral `∫ ang |g|`. -/
lemma hom_rhs (H : CitedInputs) {p W ν : ℝ} (hp : 6 < p) (hW : 0 < W) (hν : 0 < ν) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 4), ∃ C ≥ (1 : ℝ), ∀ G g : Vec3 → ℝ, Measurable G → Measurable g →
      (∀ w, 0 ≤ G w) → (∀ᵐ w : Vec3, G w ≤ W * ang w ^ (-p)) → (∀ v, ν * ang v ≤ nu G v) →
      ∀ Y : ℝ, 0 < Y → (∀ᵐ w : Vec3, |g w| ≤ Y * ang w ^ (-p)) → ∀ v : Vec3,
        G v ≤ W * ang v ^ (-p) →
        ang v ^ p * |2 * Qbilin G g v + nu G v * g v| ≤
          (1 - η) * nu G v * Y + C * ang v * (∫ w, ang w * |g w|) := by
  obtain ⟨η, hη, C, hC, hrhs⟩ := linS_rhs H hp hW
  have hη0 := hη.1
  have hC0 : 0 < C := by linarith
  let R := max 1 (C / (η * ν))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hR2 : C ≤ η * ν * R := by
    have h1 : C / (η * ν) ≤ R := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  let k := W * (2 / (p - 2))
  have hp2 : 0 < p - 2 := by linarith
  have hk : 0 < k := by positivity
  let K := R ^ p * (2 * k)
  have hK : 0 < K := by positivity
  let r := Real.sqrt (η * ν / (K * (2 * Real.pi)))
  have hr2 : r ^ 2 = η * ν / (K * (2 * Real.pi)) := Real.sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hKr : 0 ≤ K / r + 2 * W := by positivity
  refine ⟨η, hη, C + K / r + 2 * W, by linarith, ?_⟩
  intro G g hG hg hGn hGb hGν Y hY hgb v hGv
  have hv := ang_pos v
  have hv1 := one_le_ang v
  have hvp : 0 ≤ ang v ^ p := Real.rpow_nonneg hv.le _
  have hh : Measurable fun w => |g w| := by fun_prop
  have hhn : ∀ w, 0 ≤ |g w| := fun w => abs_nonneg _
  obtain ⟨hgi, hgle⟩ := hom_int_le hp hh hhn hgb
  have hm1 : 0 ≤ ∫ w, ang w * |g w| := integral_nonneg fun w => mul_nonneg (ang_pos w).le (hhn w)
  have h3 := linS_nu_le hp hh hhn hgb v
  have hN : 0 < nu G v := (mul_pos hν hv).trans_le (hGν v)
  have hrp : 0 ≤ (K / r + 2 * W) * ang v * ∫ w, ang w * |g w| := by positivity
  rcases le_total R (ang v) with hvR | hvR
  · have h1 := hrhs G g hG hg hGn hGb Y hY hgb v hGv
    have h2 : C * Y / ang v ≤ η * nu G v * Y := by
      rw [div_le_iff₀ hv]
      have h4 : C ≤ η * nu G v * ang v := by
        calc C ≤ η * ν * R := hR2
          _ ≤ η * ν * ang v := mul_le_mul_of_nonneg_left hvR (by positivity)
          _ = η * (ν * ang v) * 1 := by ring
          _ ≤ η * nu G v * ang v := by
            gcongr
            exact hGν v
      have := mul_le_mul_of_nonneg_right h4 hY.le
      linarith
    refine h1.trans ?_
    have : (C + K / r + 2 * W) * ang v * (∫ w, ang w * |g w|) =
      C * ang v * (∫ w, ang w * |g w|) + (K / r + 2 * W) * ang v * (∫ w, ang w * |g w|) := by ring
    linarith
  · let A := max W Y
    have hA : 0 ≤ A := hW.le.trans (le_max_left _ _)
    have hGb' : ∀ᵐ w : Vec3 ∂volume, G w ≤ A * ang w ^ (-p) := by
      filter_upwards [hGb] with w hw
      exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (ang_pos w).le _))
    have hgb' : ∀ᵐ w : Vec3 ∂volume, |g w| ≤ A * ang w ^ (-p) := by
      filter_upwards [hgb] with w hw
      exact hw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (ang_pos w).le _))
    have h2 := linS_Qbilin_abs H hp hA hG hg hGn hGb' hgb' v
    rw [hom_Qplus_symm G (fun w => |g w|)] at h2
    have hgY : ∀ᵐ w : Vec3, |g w| ≤ Y := by
      filter_upwards [hgb] with w hw
      exact hw.trans (hom_bound_const (by linarith) hY.le w)
    have hpot := hom_potential hY.le hr hhn hgi hgY hh v
    have hQ : Qplus G (fun w => |g w|) v ≤
        k * (Y * (2 * Real.pi * r ^ 2) + 1 / r * ∫ w, |g w|) := by
      have h4 := core_planar_gain_potential H.carleman hp hW.le hG hh hGn hhn hGb v
      have h5 := h4.trans (mul_le_mul_right hpot _)
      rw [← ENNReal.ofReal_mul (by positivity)] at h5
      have h6 : 0 ≤ ∫ w, |g w| := integral_nonneg hhn
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h5
    have hvRp : ang v ^ p ≤ R ^ p := Real.rpow_le_rpow hv.le hvR (by linarith)
    have hQ0 : 0 ≤ Qplus G (fun w => |g w|) v := integral_nonneg fun w => integral_nonneg fun σ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hGn _) (hhn _))
    set m1 := ∫ w, ang w * |g w|
    have h4 : ang v ^ p * (G v * nu (fun w => |g w|) v) ≤ W * (2 * ang v * m1) := by
      calc ang v ^ p * (G v * nu (fun w => |g w|) v)
          ≤ ang v ^ p * ((W * ang v ^ (-p)) * (2 * ang v * m1)) := by
            refine mul_le_mul_of_nonneg_left ?_ hvp
            exact mul_le_mul hGv h3 (integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hhn w))
              ((hGn v).trans hGv)
        _ = (ang v ^ p * ang v ^ (-p)) * (W * (2 * ang v * m1)) := by ring
        _ = _ := by rw [← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero, one_mul]
    have h5 : ang v ^ p * (2 * Qplus G (fun w => |g w|) v) ≤ η * ν * Y + K / r * m1 := by
      calc _ ≤ R ^ p * (2 * (k * (Y * (2 * Real.pi * r ^ 2) + 1 / r * ∫ w, |g w|))) :=
            mul_le_mul hvRp (by linarith) (by positivity) (by positivity)
        _ = (K * (2 * Real.pi) * r ^ 2) * Y + K / r * ∫ w, |g w| := by simp only [K]; ring
        _ = η * ν * Y + K / r * ∫ w, |g w| := by
            rw [hr2]; congr 2; field_simp
        _ ≤ _ := by gcongr
    have h6 : η * ν * Y ≤ (1 - η) * nu G v * Y := by
      refine mul_le_mul_of_nonneg_right ?_ hY.le
      calc η * ν ≤ (1 - η) * ν := mul_le_mul_of_nonneg_right (by linarith [hη.2]) hν.le
        _ ≤ (1 - η) * (ν * ang v) := by
          refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hν.le hv1) (by linarith [hη.2])
        _ ≤ _ := mul_le_mul_of_nonneg_left (hGν v) (by linarith [hη.2])
    have h7 : K / r * m1 ≤ K / r * ang v * m1 :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hv1) hm1
    have h8 : 0 ≤ C * ang v * m1 := by positivity
    calc _ ≤ ang v ^ p * ((Qplus G (fun w => |g w|) v + Qplus G (fun w => |g w|) v) +
          G v * nu (fun w => |g w|) v) := mul_le_mul_of_nonneg_left h2 hvp
      _ = ang v ^ p * (2 * Qplus G (fun w => |g w|) v) + ang v ^ p * (G v * nu (fun w => |g w|) v) := by ring
      _ ≤ _ := by nlinarith

/-! ### Bilinearity -/

private lemma hom_ker_int (H : CitedInputs) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3, |g w| ≤ A * ang w ^ (-p)) (v : Vec3) :
    Integrable (core_kernel f g v) (volume.prod sphereProb) := by
  have k1 := core_kernel_integrable H.carleman hp hA (f := fun w => |f w|) (g := fun w => |g w|)
    (by fun_prop) (by fun_prop) (fun w => abs_nonneg _) (fun w => abs_nonneg _) hfb hgb v
  refine k1.mono' (core_kernel_meas hf hg v).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  simp only [core_kernel, norm_mul, Real.norm_eq_abs, abs_norm]
  exact le_rfl

lemma hom_nu_int {p A : ℝ} (hp : 6 < p) {f : Vec3 → ℝ} (hf : Measurable f)
    (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p)) (v : Vec3) : Integrable fun w => ‖v - w‖ * f w := by
  refine (linS_int_nu hp (g := fun w => |f w|) (by fun_prop) (fun w => abs_nonneg _) hfb v).mono'
    (by fun_prop : Measurable fun w => ‖v - w‖ * f w).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  simp only [norm_mul, Real.norm_eq_abs, abs_norm]
  exact le_rfl

lemma hom_nu_lin {p A : ℝ} (hp : 6 < p) {f g : Vec3 → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p)) (hgb : ∀ᵐ w : Vec3, |g w| ≤ A * ang w ^ (-p))
    (a b : ℝ) (v : Vec3) : nu (fun w => a * f w + b * g w) v = a * nu f v + b * nu g v := by
  have h1 := hom_nu_int hp hf hfb v
  have h2 := hom_nu_int hp hg hgb v
  unfold nu
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul a) (h2.const_mul b)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  ring

lemma hom_Qplus_lin (H : CitedInputs) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {G f g : Vec3 → ℝ}
    (hG : Measurable G) (hf : Measurable f) (hg : Measurable g)
    (hGb : ∀ᵐ w : Vec3, |G w| ≤ A * ang w ^ (-p)) (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3, |g w| ≤ A * ang w ^ (-p)) (a b : ℝ) (v : Vec3) :
    Qplus G (fun w => a * f w + b * g w) v = a * Qplus G f v + b * Qplus G g v := by
  have k1 := hom_ker_int H hp hA hG hf hGb hfb v
  have k2 := hom_ker_int H hp hA hG hg hGb hgb v
  have e : core_kernel G (fun w => a * f w + b * g w) v =
      fun z => a * core_kernel G f v z + b * core_kernel G g v z := by
    funext z; simp only [core_kernel]; ring
  have k3 : Integrable (core_kernel G (fun w => a * f w + b * g w) v) (volume.prod sphereProb) := by
    rw [e]; exact (k1.const_mul a).add (k2.const_mul b)
  rw [← core_kernel_integral k3, ← core_kernel_integral k1, ← core_kernel_integral k2, e,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (k1.const_mul a) (k2.const_mul b)]

lemma hom_Qbilin_symm (g h : Vec3 → ℝ) (v : Vec3) : Qbilin g h v = Qbilin h g v := by
  unfold Qbilin; ring

lemma hom_Qbilin_lin (H : CitedInputs) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {G f g : Vec3 → ℝ}
    (hG : Measurable G) (hf : Measurable f) (hg : Measurable g)
    (hGb : ∀ᵐ w : Vec3, |G w| ≤ A * ang w ^ (-p)) (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3, |g w| ≤ A * ang w ^ (-p)) (a b : ℝ) (v : Vec3) :
    Qbilin G (fun w => a * f w + b * g w) v = a * Qbilin G f v + b * Qbilin G g v := by
  unfold Qbilin
  rw [hom_Qplus_symm G, hom_Qplus_symm G f, hom_Qplus_symm G g,
    hom_Qplus_lin H hp hA hG hf hg hGb hfb hgb, hom_nu_lin hp hf hg hfb hgb]
  ring

lemma hom_Q_eq (g : Vec3 → ℝ) (v : Vec3) : Q g v = Qbilin g g v := by
  unfold Q Qbilin; ring

/-- `Q(f) - Q(g) = 2 Q((f + g)/2, f - g)`. -/
lemma hom_Q_sub (H : CitedInputs) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p))
    (hgb : ∀ᵐ w : Vec3, |g w| ≤ A * ang w ^ (-p)) (v : Vec3) :
    Q f v - Q g v = 2 * Qbilin (fun w => (1 / 2) * f w + (1 / 2) * g w) (fun w => 1 * f w + (-1) * g w) v := by
  have hab : ∀ (a b : ℝ), |a| ≤ 1 → |b| ≤ 1 →
      ∀ᵐ w : Vec3, |a * f w + b * g w| ≤ (2 * A) * ang w ^ (-p) := by
    intro a b ha hb
    filter_upwards [hfb, hgb] with w h1 h2
    calc _ ≤ |a * f w| + |b * g w| := abs_add_le _ _
      _ = |a| * |f w| + |b| * |g w| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |f w| + 1 * |g w| := by gcongr
      _ ≤ _ := by linarith
  have h2A : 0 ≤ 2 * A := by linarith
  have hmono : ∀ {u : Vec3 → ℝ}, (∀ᵐ w : Vec3, |u w| ≤ A * ang w ^ (-p)) →
      ∀ᵐ w : Vec3, |u w| ≤ (2 * A) * ang w ^ (-p) := by
    intro u hu
    filter_upwards [hu] with w hw
    exact hw.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (ang_pos w).le _))
  have hd := hab 1 (-1) (by simp) (by simp)
  have hdm : Measurable fun w => 1 * f w + (-1) * g w := (hf.const_mul 1).add (hg.const_mul (-1))
  rw [hom_Qbilin_symm, hom_Qbilin_lin H hp h2A hdm hf hg hd (hmono hfb) (hmono hgb),
    hom_Qbilin_symm _ f, hom_Qbilin_symm _ g,
    hom_Qbilin_lin H hp h2A hf hf hg (hmono hfb) (hmono hfb) (hmono hgb),
    hom_Qbilin_lin H hp h2A hg hf hg (hmono hgb) (hmono hfb) (hmono hgb),
    hom_Q_eq, hom_Q_eq, hom_Qbilin_symm g f]
  ring

/-! ### Measurability -/

lemma hom_nu_meas {α : Type*} [MeasurableSpace α] {F : α × Vec3 → ℝ} (hF : Measurable F) :
    Measurable fun x : α × Vec3 => nu (fun w => F (x.1, w)) x.2 := by
  unfold nu
  apply core_meas_integral
  unfold Function.uncurry
  fun_prop

lemma hom_Qplus_meas {α : Type*} [MeasurableSpace α] {F G : α × Vec3 → ℝ} (hF : Measurable F)
    (hG : Measurable G) : Measurable fun x : α × Vec3 => Qplus (fun w => F (x.1, w)) (fun w => G (x.1, w)) x.2 := by
  unfold Qplus
  apply core_meas_integral
  unfold Function.uncurry
  apply core_meas_integral
  unfold Function.uncurry vPost wPost
  fun_prop

lemma hom_Qbilin_meas {α : Type*} [MeasurableSpace α] {F G : α × Vec3 → ℝ} (hF : Measurable F)
    (hG : Measurable G) : Measurable fun x : α × Vec3 => Qbilin (fun w => F (x.1, w)) (fun w => G (x.1, w)) x.2 := by
  unfold Qbilin
  exact ((((hom_Qplus_meas hF hG).add (hom_Qplus_meas hG hF)).sub (hF.mul (hom_nu_meas hG))).sub
    (hG.mul (hom_nu_meas hF))).const_mul _

lemma hom_Q_meas {α : Type*} [MeasurableSpace α] {F : α × Vec3 → ℝ} (hF : Measurable F) :
    Measurable fun x : α × Vec3 => Q (fun w => F (x.1, w)) x.2 := by
  simp only [hom_Q_eq]
  exact hom_Qbilin_meas hF hF

lemma hom_ae_swap {a e : ℝ} {P : ℝ × Vec3 → Prop} (hP : MeasurableSet {q | P q})
    (h : ∀ s ∈ Icc a e, ∀ᵐ v : Vec3, P (s, v)) :
    ∀ᵐ v : Vec3, ∀ᵐ s ∂volume.restrict (Icc a e), P (s, v) := by
  refine (Measure.ae_ae_comm (p := fun s v => P (s, v)) hP).mp ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact h s hs

lemma hom_ae_vel {P : Vec3 → Prop} : (∀ᵐ z : Phase, P z.2) ↔ ∀ᵐ v : Vec3, P v := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) h).exists
    exact hx
  · intro h
    exact Measure.quasiMeasurePreserving_snd.ae h

lemma hom_phaseNorm_iff {p A : ℝ} (hA : 0 ≤ A) (f : Vec3 → ℝ) :
    phaseNorm p (fun z => f z.2) ≤ ENNReal.ofReal A ↔ ∀ᵐ v : Vec3, ang v ^ p * |f v| ≤ A := by
  rw [← hom_ae_vel (P := fun v => ang v ^ p * |f v| ≤ A)]
  unfold phaseNorm
  constructor
  · intro h
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f z.2|))] with z hz
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp (hz.trans h)
  · intro h
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with z hz
    exact ENNReal.ofReal_le_ofReal hz

lemma hom_velNorm_iff {p A : ℝ} (hA : 0 ≤ A) (f : Vec3 → ℝ) :
    weightedSupENNVel p f ≤ ENNReal.ofReal A ↔ ∀ᵐ v : Vec3, ang v ^ p * |f v| ≤ A := by
  unfold weightedSupENNVel
  constructor
  · intro h
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |f v|))] with z hz
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp (hz.trans h)
  · intro h
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with z hz
    exact ENNReal.ofReal_le_ofReal hz

lemma hom_unweight {p A x : ℝ} {v : Vec3} : ang v ^ p * x ≤ A ↔ x ≤ A * ang v ^ (-p) := by
  have hv := Real.rpow_pos_of_pos (ang_pos v) p
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ hv, mul_comm]

/-! ### The Maxwellian -/

lemma hom_std_pos (v : Vec3) : 0 < stdGas v := maxwellian_pos one_pos one_pos 0 v

lemma hom_std_cont : Continuous stdGas := by unfold stdGas maxwellian; fun_prop

lemma hom_std_nu : ∃ ν > (0 : ℝ), ∀ v : Vec3, ν * ang v ≤ nu stdGas v := by
  obtain ⟨c, hc, h⟩ := near_nu_M_ang_lower 1 1 0 one_pos one_pos
  exact ⟨c, hc, h⟩

lemma hom_std_bound (p : ℝ) (hp : 0 ≤ p) : ∃ W > (0 : ℝ), ∀ v : Vec3, stdGas v ≤ W * ang v ^ (-p) := by
  obtain ⟨K, hK, h⟩ := maxwellian_weighted_bound p 1 1 0 hp one_pos one_pos
  exact ⟨K, hK, fun v => hom_unweight.mp (h v)⟩

/-! ### The linear equation with a source -/

/-- `d` solves `∂_t d = 2 Q(M, d) + q` for `a ≤ t ≤ e`. -/
def HomLinS (a e : ℝ) (d q : ℝ → Vec3 → ℝ) : Prop :=
  ∀ᵐ v : Vec3, IntervalIntegrable (fun s => 2 * Qbilin stdGas (d s) v + q s v) volume a e ∧
    ∀ s ∈ Icc a e, d s v = d a v + ∫ r in a..s, (2 * Qbilin stdGas (d r) v + q r v)

lemma HomLinS.sub {a e s₀ e' : ℝ} {d q : ℝ → Vec3 → ℝ} (h : HomLinS a e d q) (h0 : a ≤ s₀) (h1 : s₀ ≤ e')
    (h2 : e' ≤ e) : HomLinS s₀ e' d q := by
  filter_upwards [h] with v hv
  have hae : a ≤ e := h0.trans (h1.trans h2)
  have hi : ∀ x y, a ≤ x → x ≤ y → y ≤ e →
      IntervalIntegrable (fun s => 2 * Qbilin stdGas (d s) v + q s v) volume x y := fun x y h3 h4 h5 =>
    hv.1.mono_set (by rw [uIcc_of_le hae, uIcc_of_le h4]; exact Icc_subset_Icc h3 h5)
  refine ⟨hi _ _ h0 h1 h2, fun s hs => ?_⟩
  rw [hv.2 s ⟨h0.trans hs.1, hs.2.trans h2⟩, hv.2 s₀ ⟨h0, h1.trans h2⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hi a s₀ le_rfl h0 (h1.trans h2))
      (hi s₀ s h0 hs.1 (hs.2.trans h2))]

lemma HomLinS.shift {a e c : ℝ} {d q : ℝ → Vec3 → ℝ} (h : HomLinS (a + c) (e + c) d q) :
    HomLinS a e (fun s => d (s + c)) (fun s => q (s + c)) := by
  filter_upwards [h] with v hv
  constructor
  · have := hv.1.comp_add_right c
    simpa using this
  · intro s hs
    rw [hv.2 (s + c) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    congr 1
    exact (intervalIntegral.integral_comp_add_right
      (fun r => 2 * Qbilin stdGas (d r) v + q r v) c).symm

/-- Stability on bounded time intervals, a special case of Lemma 5.8. -/
lemma homS_stab (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ CS ≥ (1 : ℝ), ∀ (a b : ℝ) (g q : ℝ → Vec3 → ℝ), a ≤ b →
      Measurable (Function.uncurry g) → Measurable (Function.uncurry q) →
      (∃ B : ℝ, ∀ t ∈ Icc a b, ∀ᵐ v : Vec3, ang v ^ p * |g t v| ≤ B) → HomLinS a b g q →
        ∀ ε : ℝ, 0 ≤ ε → (∀ t ∈ Icc a b, ∀ᵐ v : Vec3, ang v ^ p * |q t v| ≤ ε * ang v) →
        ∀ t ∈ Icc a b, ∀ A : ℝ, 0 ≤ A → (∀ᵐ v : Vec3, ang v ^ p * |g a v| ≤ A) →
          ∀ᵐ v : Vec3, ang v ^ p * |g t v| ≤ CS * Real.exp (CS * (t - a)) * (A + ε) := by
  obtain ⟨W, hW, hWb⟩ := hom_std_bound p (by linarith)
  obtain ⟨ν, hν, hνl⟩ := hom_std_nu
  obtain ⟨ℓ₀, hℓ, CS, hCS, hmain⟩ := linear_stability hp hW hν H
  refine ⟨CS, hCS, ?_⟩
  intro a b g q hab hg hq ⟨B, hB⟩ hsol ε hε hqε t ht A hA hgA
  have h1 := hmain a b (fun _ z => stdGas z.2) (fun t z => g t z.2) (fun t z => q t z.2) (fun _ => 1) hab
    (hom_std_cont.measurable.comp (by fun_prop : Measurable fun q : ℝ × Phase => q.2.2))
    (hg.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.2)))
    (hq.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.2)))
    (fun t z => (hom_std_pos z.2).le)
    (fun t ht => (hom_phaseNorm_iff hW.le _).mpr (Eventually.of_forall fun v => by
      rw [abs_of_pos (hom_std_pos v)]; exact hom_unweight.mpr (hWb v)))
    (fun t ht => Eventually.of_forall fun x v => hνl v)
    (fun _ => ⟨one_pos, le_rfl⟩)
    (fun x x' => by rw [one_mul]; exact Real.one_le_exp (by positivity))
    ⟨max B 0, fun t ht => (hom_phaseNorm_iff (le_max_right _ _) _).mpr (by
      filter_upwards [hB t ht] with v hv
      exact hv.trans (le_max_left _ _))⟩
    (by
      have h2 := hom_ae_vel.mpr hsol
      filter_upwards [h2] with z hz t ht
      have hsub : uIcc a t ⊆ uIcc a b := by
        rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      exact ⟨hz.1.mono_set hsub, hz.2 t ht⟩)
    t ht A ε hA hε
    (by simpa only [one_mul] using (hom_phaseNorm_iff hA (g a)).mpr hgA)
    (fun s hs => by
      refine le_trans (le_of_eq (congrArg (phaseNorm p) ?_))
        ((hom_phaseNorm_iff hε (fun v : Vec3 => (ang v)⁻¹ * q s v)).mpr ?_)
      · funext z; simp
      · filter_upwards [hqε s ⟨hs.1, hs.2.trans ht.2⟩] with v hv
        have hav := ang_pos v
        rw [abs_mul, abs_of_pos (inv_pos.mpr hav)]
        calc ang v ^ p * ((ang v)⁻¹ * |q s v|) = (ang v)⁻¹ * (ang v ^ p * |q s v|) := by ring
          _ ≤ (ang v)⁻¹ * (ε * ang v) := mul_le_mul_of_nonneg_left hv (inv_pos.mpr hav).le
          _ = ε := by field_simp)
  simp only [one_mul] at h1
  exact (hom_phaseNorm_iff (by positivity) (g t)).mp h1

/-- Decay of a scalar function with a loss `N ≥ ν`. -/
lemma hom_scalar {y D N : ℝ → ℝ} {a t A B ν : ℝ} (hat : a ≤ t) (hA : 0 ≤ A) (hν : 0 ≤ ν)
    (hNm : Measurable N) (hNb : ∀ᵐ s ∂volume.restrict (Icc a t), ν ≤ N s ∧ N s ≤ B)
    (hi : IntervalIntegrable D volume a t) (hy : ∀ s ∈ Icc a t, y s = y a + ∫ r in a..s, D r)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a t), |D s + N s * y s| ≤ A * N s) :
    |y t| ≤ Real.exp (-(ν * (t - a))) * |y a| + A ∧ |y t| ≤ max |y a| A := by
  let N' : ℝ → ℝ := fun s => max (N s) ν
  have hN'm : Measurable N' := hNm.max measurable_const
  have hN'n : ∀ s, 0 ≤ N' s := fun s => hν.trans (le_max_right _ _)
  have hN'e : ∀ᵐ s ∂volume.restrict (Icc a t), N' s = N s := by
    filter_upwards [hNb] with s hs
    exact max_eq_left hs.1
  have hN'i : IntervalIntegrable N' volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hat]
    refine Integrable.mono' (g := fun _ => |B|) (integrable_const _) hN'm.aestronglyMeasurable ?_
    filter_upwards [hN'e, hNb] with s h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (hN'n s), h1]
    exact h2.2.trans (le_abs_self _)
  have hyc : ContinuousOn y (uIcc a t) := by
    have h1 : ContinuousOn (fun s => y a + ∫ r in a..s, D r) (uIcc a t) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)
    refine h1.congr ?_
    rw [uIcc_of_le hat]; exact hy
  have hN'y : IntervalIntegrable (fun s => N' s * y s) volume a t := hN'i.mul_continuousOn hyc
  set E := ∫ s in a..t, N' s
  have hE : ν * (t - a) ≤ E := by
    have h1 : (∫ _s in a..t, ν) = ν * (t - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← h1]
    exact intervalIntegral.integral_mono_on hat (by simp) hN'i fun s _ => le_max_right _ _
  have key : ∀ (y₁ D₁ : ℝ → ℝ), IntervalIntegrable D₁ volume a t →
      IntervalIntegrable (fun s => N' s * y₁ s) volume a t →
      (∀ s ∈ Icc a t, y₁ s = y₁ a + ∫ r in a..s, D₁ r) →
      (∀ᵐ s ∂volume.restrict (Icc a t), D₁ s + N' s * y₁ s ≤ A * N' s) →
      y₁ t ≤ y₁ a * Real.exp (-E) + A * (1 - Real.exp (-E)) := by
    intro y₁ D₁ h1 h2 h3 h4
    have := duhamel_ineq_ac hat hA (y := y₁) (P := fun s => D₁ s + N' s * y₁ s) (N := N') (h := fun _ => 0)
      (fun s _ => hN'n s) (fun _ _ => le_rfl) hN'i (h1.add h2) h2 (by simp)
      (fun s hs => by simp only [add_sub_cancel_right]; exact h3 s hs)
      (by filter_upwards [h4] with s hs; simpa using hs)
    simpa using this
  have k1 := key y D hi hN'y hy (by
    filter_upwards [hd, hN'e] with s h1 h2
    rw [h2]; exact (le_abs_self _).trans h1)
  have k2 := key (fun s => -y s) (fun s => -D s) hi.neg
    ((hN'y.neg).congr fun s _ => by simp only [Pi.neg_apply]; ring)
    (fun s hs => by
      simp only [intervalIntegral.integral_neg]
      rw [hy s hs]; ring) (by
    filter_upwards [hd, hN'e] with s h1 h2
    rw [h2]
    calc -D s + N s * -y s = -(D s + N s * y s) := by ring
      _ ≤ |D s + N s * y s| := neg_le_abs _
      _ ≤ _ := h1)
  have hex0 := Real.exp_pos (-E)
  have hE0 : 0 ≤ E := (mul_nonneg hν (sub_nonneg.mpr hat)).trans hE
  have hex1 : Real.exp (-E) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hex2 : Real.exp (-E) ≤ Real.exp (-(ν * (t - a))) := Real.exp_le_exp.mpr (by linarith)
  have hab : |y t| ≤ |y a| * Real.exp (-E) + A * (1 - Real.exp (-E)) := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (y a)) hex0.le
    have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (y a)) hex0.le
    rcases abs_cases (y t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hex2 (abs_nonneg (y a))
    have h2 : 0 ≤ A * Real.exp (-E) := by positivity
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (le_max_left |y a| A) hex0.le
    have h2 := mul_le_mul_of_nonneg_right (le_max_right |y a| A) (sub_nonneg.mpr hex1)
    linarith

lemma hom_decay_scalar {y D N : ℝ → ℝ} {a e B ν c q η Y n C Y₀ : ℝ} (hae : a ≤ e) (hν : 0 < ν) (hc : 1 ≤ c)
    (hq : 0 < q) (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (hY : 0 < Y) (hC0 : 0 < C) (hn0 : 0 ≤ n)
    (hNm : Measurable N) (hi : IntervalIntegrable D volume a e)
    (hy : ∀ s ∈ Icc a e, y s = y a + ∫ r in a..s, D r)
    (hd : ∀ᵐ s ∂volume.restrict (Icc a e), (ν * c ≤ N s ∧ N s ≤ B) ∧
      q * |D s + N s * y s| ≤ (1 - η) * N s * Y + C * c * n) (h0 : q * |y a| ≤ Y₀) :
    q * |y e| ≤ Real.exp (-(ν * (e - a))) * Y₀ + ((1 - η) * Y + max 1 (C / ν) * n) ∧
      q * |y e| ≤ max Y₀ ((1 - η) * Y + max 1 (C / ν) * n) := by
  let A := q⁻¹ * ((1 - η) * Y + C / ν * n)
  have hA0 : 0 ≤ (1 - η) * Y + C / ν * n :=
    add_nonneg (mul_nonneg (by linarith [hη.2]) hY.le) (by positivity)
  have hA : 0 ≤ A := by positivity
  obtain ⟨r1, r2⟩ := hom_scalar (y := y) (D := D) (N := N) (A := A) (B := B) (ν := ν) hae hA hν.le hNm
    (by
      filter_upwards [hd] with s hs
      exact ⟨(le_mul_of_one_le_right hν.le hc).trans hs.1.1, hs.1.2⟩)
    hi hy
    (by
      filter_upwards [hd] with s hs
      obtain ⟨⟨h1, _⟩, h2⟩ := hs
      have h3 : C * c * n ≤ C / ν * n * N s := by
        calc C * c * n = C / ν * n * (ν * c) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h4 : |D s + N s * y s| ≤ q⁻¹ * ((1 - η) * N s * Y + C * c * n) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hq, mul_comm]; exact h2
      refine h4.trans ?_
      have h5 : A * N s = q⁻¹ * ((1 - η) * N s * Y + C / ν * n * N s) := by simp only [A]; ring
      rw [h5]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hA' : q * A = (1 - η) * Y + C / ν * n := by simp only [A]; field_simp
  have hCn : C / ν * n ≤ max 1 (C / ν) * n := mul_le_mul_of_nonneg_right (le_max_right _ _) hn0
  constructor
  · calc _ ≤ q * (Real.exp (-(ν * (e - a))) * |y a| + A) := mul_le_mul_of_nonneg_left r1 hq.le
      _ = Real.exp (-(ν * (e - a))) * (q * |y a|) + q * A := by ring
      _ ≤ _ := by
        rw [hA']
        have := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (-(ν * (e - a)))).le
        linarith
  · calc _ ≤ q * max |y a| A := mul_le_mul_of_nonneg_left r2 hq.le
      _ = max (q * |y a|) (q * A) := mul_max_of_nonneg _ _ hq.le
      _ ≤ _ := by
        rw [hA']
        exact max_le_max h0 (by linarith)

/-- Decay of a solution of the linear equation with a source, up to a part of its supremum, up to `∫ ang |d|` and up to
the source. -/
lemma homS_decay (H : CitedInputs) {p ν : ℝ} (hp : 6 < p) (hν : 0 < ν) (hνl : ∀ v : Vec3, ν * ang v ≤ nu stdGas v) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 4), ∃ C ≥ (1 : ℝ), ∀ (a e : ℝ) (d q : ℝ → Vec3 → ℝ), a ≤ e →
      Measurable (Function.uncurry d) → Measurable (Function.uncurry q) → HomLinS a e d q →
      ∀ Y > 0, (∀ t ∈ Icc a e, ∀ᵐ v : Vec3, ang v ^ p * |d t v| ≤ Y) →
      ∀ n : ℝ, (∀ t ∈ Icc a e, ∫ w, ang w * |d t w| ≤ n) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ t ∈ Icc a e, ∀ᵐ v : Vec3, ang v ^ p * |q t v| ≤ ε * ang v) →
      ∀ Y₀ : ℝ, (∀ᵐ v : Vec3, ang v ^ p * |d a v| ≤ Y₀) →
        ∀ᵐ v : Vec3, ang v ^ p * |d e v| ≤ Real.exp (-(ν * (e - a))) * Y₀ + ((1 - η) * Y + C * (n + ε)) ∧
          ang v ^ p * |d e v| ≤ max Y₀ ((1 - η) * Y + C * (n + ε)) := by
  obtain ⟨W, hW, hWb⟩ := hom_std_bound p (by linarith)
  obtain ⟨η, hη, C, hC, hrhs⟩ := hom_rhs H hp hW hν
  have hC0 : 0 < C := by linarith
  have hC1 : max 1 (C / ν) ≥ 1 := le_max_left _ _
  refine ⟨η, hη, max 1 (C / ν), hC1, ?_⟩
  intro a e d q hae hd hq hsol Y hY hdY n hn ε hε hqε Y₀ hY₀
  have hn0 : 0 ≤ n := (integral_nonneg fun w => mul_nonneg (ang_pos w).le (abs_nonneg _)).trans
    (hn a ⟨le_rfl, hae⟩)
  have ham := linS_measurable_ang
  have hMm : Measurable stdGas := hom_std_cont.measurable
  have hdm : Measurable fun q : ℝ × Vec3 => d q.1 q.2 := hd
  have hqm : Measurable fun r : ℝ × Vec3 => q r.1 r.2 := hq
  have hRm : Measurable fun q : ℝ × Vec3 => Qbilin stdGas (d q.1) q.2 :=
    hom_Qbilin_meas (F := fun q : ℝ × Vec3 => stdGas q.2) (G := fun q : ℝ × Vec3 => d q.1 q.2)
      (hMm.comp measurable_snd) hd
  have hNm : Measurable fun q : ℝ × Vec3 => nu stdGas q.2 :=
    hom_nu_meas (F := fun q : ℝ × Vec3 => stdGas q.2) (hMm.comp measurable_snd)
  have ha2 : Measurable fun q : ℝ × Vec3 => ang q.2 := ham.comp measurable_snd
  have h1 : Measurable fun r : ℝ × Vec3 =>
      ang r.2 ^ p * |2 * Qbilin stdGas (d r.1) r.2 + q r.1 r.2 + nu stdGas r.2 * d r.1 r.2| :=
    (ha2.pow_const p).mul (((hRm.const_mul 2).add hqm).add (hNm.mul hdm)).norm
  have h2 : Measurable fun r : ℝ × Vec3 => (1 - η) * nu stdGas r.2 * Y + C * ang r.2 * (n + ε) :=
    ((hNm.const_mul _).mul_const _).add ((ha2.const_mul C).mul_const _)
  have hpt : ∀ᵐ v : Vec3, ∀ᵐ s ∂volume.restrict (Icc a e),
      ang v ^ p * |2 * Qbilin stdGas (d s) v + q s v + nu stdGas v * d s v| ≤
        (1 - η) * nu stdGas v * Y + C * ang v * (n + ε) := by
    refine hom_ae_swap (P := fun r => ang r.2 ^ p *
      |2 * Qbilin stdGas (d r.1) r.2 + q r.1 r.2 + nu stdGas r.2 * d r.1 r.2| ≤
        (1 - η) * nu stdGas r.2 * Y + C * ang r.2 * (n + ε)) (measurableSet_le h1 h2) ?_
    intro s hs
    have hds : Measurable (d s) := hd.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))
    have hdb : ∀ᵐ w : Vec3, |d s w| ≤ Y * ang w ^ (-p) := by
      filter_upwards [hdY s hs] with w hw
      exact hom_unweight.mp hw
    filter_upwards [hqε s hs] with v hv
    have hav := ang_pos v
    have h3 := hrhs stdGas (d s) hMm hds (fun w => (hom_std_pos w).le) (Eventually.of_forall hWb) hνl Y hY hdb v (hWb v)
    have h4 := mul_le_mul_of_nonneg_left (hn s hs) (mul_nonneg hC0.le hav.le)
    have h5 : ang v ^ p * |2 * Qbilin stdGas (d s) v + q s v + nu stdGas v * d s v| ≤
        ang v ^ p * |2 * Qbilin stdGas (d s) v + nu stdGas v * d s v| + ang v ^ p * |q s v| := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hav.le _)
      have : 2 * Qbilin stdGas (d s) v + q s v + nu stdGas v * d s v =
        (2 * Qbilin stdGas (d s) v + nu stdGas v * d s v) + q s v := by ring
      rw [this]; exact abs_add_le _ _
    have h6 : ε * ang v ≤ C * ang v * ε := by
      have := mul_le_mul_of_nonneg_right hC (mul_nonneg hav.le hε)
      linarith
    change ang v ^ p * |2 * Qbilin stdGas (d s) v + q s v + nu stdGas v * d s v| ≤ _
    change _ ≤ (1 - η) * nu stdGas v * Y + C * ang v * (n + ε)
    rw [mul_add]; linarith
  have hsol' : ∀ᵐ v : Vec3, IntervalIntegrable (fun s => 2 * Qbilin stdGas (d s) v + q s v) volume a e ∧
    ∀ s ∈ Icc a e, d s v = d a v + ∫ r in a..s, (2 * Qbilin stdGas (d r) v + q r v) := hsol
  filter_upwards [hsol', hpt, hY₀] with v hv hvP hv0
  exact hom_decay_scalar (y := fun s => d s v) (D := fun s => 2 * Qbilin stdGas (d s) v + q s v)
    (N := fun _ => nu stdGas v) (B := nu stdGas v) hae hν (one_le_ang v) (Real.rpow_pos_of_pos (ang_pos v) p)
    hη hY hC0 (add_nonneg hn0 hε) measurable_const hv.1 hv.2
    (hvP.mono fun s hs => ⟨⟨hνl v, le_rfl⟩, hs⟩) hv0

/-- If a bound can always be improved, then the limit of the improvements is a bound. -/
lemma hom_absorb {S : Set ℝ} {F : ℝ → Vec3 → ℝ} {θ K : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hb : ∃ M : ℝ, ∀ s ∈ S, ∀ᵐ v : Vec3, F s v ≤ K + M)
    (hstep : ∀ Y > 0, (∀ s ∈ S, ∀ᵐ v : Vec3, F s v ≤ K + Y) → ∀ s ∈ S, ∀ᵐ v : Vec3, F s v ≤ K + θ * Y) :
    ∀ s ∈ S, ∀ᵐ v : Vec3, F s v ≤ K := by
  obtain ⟨M, hM⟩ := hb
  let M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h : ∀ n : ℕ, ∀ s ∈ S, ∀ᵐ v : Vec3, F s v ≤ K + θ ^ n * M' := by
    intro n
    induction n with
    | zero =>
      intro s hs
      filter_upwards [hM s hs] with v hv
      have := le_max_left M 1
      simp only [pow_zero, one_mul]; linarith
    | succ n ih =>
      intro s hs
      filter_upwards [hstep _ (mul_pos (pow_pos hθ.1 n) hM') ih s hs] with v hv
      rw [pow_succ']; linarith
  intro s hs
  filter_upwards [ae_all_iff.mpr fun n => h n s hs] with v hv
  have hlim : Tendsto (fun n : ℕ => K + θ ^ n * M') atTop (𝓝 (K + 0 * M')) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const M').const_add _
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim hv

/-- The bound of the quadratic term. -/
lemma hom_Q_quad (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ C ≥ (1 : ℝ), ∀ h : Vec3 → ℝ, Measurable h → ∀ Y > 0, (∀ᵐ w : Vec3, |h w| ≤ Y * ang w ^ (-p)) →
      ∀ᵐ v : Vec3, ang v ^ p * |Q h v| ≤ C * Y ^ 2 * ang v := by
  obtain ⟨η, hη, C, hC, hgain⟩ := linS_gain H hp one_pos
  let I := ∫ w : Vec3, ang w ^ (-(p - 1))
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C * I + C + 4 * I, by have := mul_nonneg hC0 hI; linarith, ?_⟩
  intro h hh Y hY hhb
  let k : Vec3 → ℝ := fun w => |h w|
  let G : Vec3 → ℝ := fun w => Y⁻¹ * |h w|
  have hk : Measurable k := by fun_prop
  have hG : Measurable G := hk.const_mul _
  have hkn : ∀ w, 0 ≤ k w := fun w => abs_nonneg _
  have hYi : 0 < Y⁻¹ := inv_pos.mpr hY
  have hGn : ∀ w, 0 ≤ G w := fun w => mul_nonneg hYi.le (abs_nonneg _)
  have hGb : ∀ᵐ w : Vec3, G w ≤ 1 * ang w ^ (-p) := by
    filter_upwards [hhb] with w hw
    calc G w ≤ Y⁻¹ * (Y * ang w ^ (-p)) := mul_le_mul_of_nonneg_left hw hYi.le
      _ = _ := by field_simp
  filter_upwards [hhb] with v hv
  have hav := ang_pos v
  have ha1 := one_le_ang v
  have hq := Real.rpow_nonneg hav.le p
  have h1 := hgain G k hG hk hGn hkn hGb Y hY hhb v
  have h2 : ∫ w, ang w * k w ≤ Y * I := linS_int_ang_le hp hk hkn hhb
  have h3 : nu k v ≤ 2 * ang v * (Y * I) := (linS_nu_le hp hk hkn hhb v).trans
    (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hnk : 0 ≤ nu k v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hkn w)
  have e1 : Qplus G k v = Y⁻¹ * Qplus k k v := by
    unfold Qplus
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [G, k]; ring
  have e2 : nu G v = Y⁻¹ * nu k v := by
    unfold nu
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [G, k]; ring
  rw [hom_Qplus_symm G k, e1, e2] at h1
  have h4 : ang v ^ p * Qplus k k v ≤ Y * (nu k v + C * ang v * (Y * I) + C * Y * ang v) := by
    have h5 : (1 - 2 * η) * (Y⁻¹ * nu k v) * Y ≤ nu k v := by
      have : (1 - 2 * η) * (Y⁻¹ * nu k v) * Y = (1 - 2 * η) * nu k v := by field_simp
      rw [this]; exact mul_le_of_le_one_left hnk (by linarith [hη.1])
    have h6 : C * ang v * (∫ w, ang w * k w) ≤ C * ang v * (Y * I) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h7 : C * Y / ang v ≤ C * Y * ang v :=
      (div_le_self (by positivity) ha1).trans (le_mul_of_one_le_right (by positivity) ha1)
    have h8 : ang v ^ p * (Y⁻¹ * Qplus k k v + Y⁻¹ * Qplus k k v) = Y⁻¹ * (2 * (ang v ^ p * Qplus k k v)) := by ring
    rw [h8] at h1
    have h9 : Y⁻¹ * (2 * (ang v ^ p * Qplus k k v)) ≤ nu k v + C * ang v * (Y * I) + C * Y * ang v := by linarith
    rw [← div_eq_inv_mul, div_le_iff₀ hY] at h9
    have h10 : 0 ≤ ang v ^ p * Qplus k k v := mul_nonneg hq (integral_nonneg fun w => integral_nonneg fun σ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hkn _) (hkn _)))
    linarith
  have k1 := hom_ker_int H hp hY.le hh hh hhb hhb v
  have k2 := hom_ker_int H hp hY.le hk hk (by simpa only [k, abs_abs] using hhb) (by simpa only [k, abs_abs] using hhb) v
  have q1 : |Qplus h h v| ≤ Qplus k k v := by
    rw [← core_kernel_integral k1, ← core_kernel_integral k2, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => ?_)))
    simp only [core_kernel, k, norm_mul, Real.norm_eq_abs, abs_norm]
  have q2 : |nu h v| ≤ nu k v := by
    unfold nu
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun w => ?_)))
    simp only [k, norm_mul, Real.norm_eq_abs, abs_norm]
  have q3 : |Q h v| ≤ Qplus k k v + |h v| * nu k v := by
    unfold Q
    refine (abs_sub _ _).trans (add_le_add q1 ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left q2 (abs_nonneg _)
  have hv' : ang v ^ p * |h v| ≤ Y := hom_unweight.mpr hv
  calc _ ≤ ang v ^ p * (Qplus k k v + |h v| * nu k v) := mul_le_mul_of_nonneg_left q3 hq
    _ = ang v ^ p * Qplus k k v + (ang v ^ p * |h v|) * nu k v := by ring
    _ ≤ Y * (nu k v + C * ang v * (Y * I) + C * Y * ang v) + Y * nu k v :=
        add_le_add h4 (mul_le_mul_of_nonneg_right hv' hnk)
    _ ≤ Y * (2 * ang v * (Y * I) + C * ang v * (Y * I) + C * Y * ang v) + Y * (2 * ang v * (Y * I)) := by gcongr
    _ = _ := by ring

end GasFollowsEuler.HomNear
