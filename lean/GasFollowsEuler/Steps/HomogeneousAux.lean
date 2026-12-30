-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.LinStability

public import BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

import Mathlib.Tactic

@[expose] public section

/-! # Auxiliary lemmas for the homogeneous equation: estimates for functions of the velocity -/

namespace GasFollowsEuler.HomAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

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

/-! ### The linear equation for functions of the velocity -/

/-- `d` solves `∂_t d = 2 Q(G, d)` for `a ≤ t ≤ e`. -/
def HomLin (a e : ℝ) (G d : ℝ → Vec3 → ℝ) : Prop :=
  ∀ᵐ v : Vec3, IntervalIntegrable (fun s => 2 * Qbilin (G s) (d s) v) volume a e ∧
    ∀ s ∈ Icc a e, d s v = d a v + ∫ r in a..s, 2 * Qbilin (G r) (d r) v

lemma HomLin.sub {a e s₀ e' : ℝ} {G d : ℝ → Vec3 → ℝ} (h : HomLin a e G d) (h0 : a ≤ s₀) (h1 : s₀ ≤ e')
    (h2 : e' ≤ e) : HomLin s₀ e' G d := by
  filter_upwards [h] with v hv
  have hae : a ≤ e := h0.trans (h1.trans h2)
  have hi : ∀ x y, a ≤ x → x ≤ y → y ≤ e →
      IntervalIntegrable (fun s => 2 * Qbilin (G s) (d s) v) volume x y := fun x y h3 h4 h5 =>
    hv.1.mono_set (by rw [uIcc_of_le hae, uIcc_of_le h4]; exact Icc_subset_Icc h3 h5)
  refine ⟨hi _ _ h0 h1 h2, fun s hs => ?_⟩
  rw [hv.2 s ⟨h0.trans hs.1, hs.2.trans h2⟩, hv.2 s₀ ⟨h0, h1.trans h2⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hi a s₀ le_rfl h0 (h1.trans h2))
      (hi s₀ s h0 hs.1 (hs.2.trans h2))]

lemma HomLin.shift {a e c : ℝ} {G d : ℝ → Vec3 → ℝ} (h : HomLin (a + c) (e + c) G d) (hae : a ≤ e) :
    HomLin a e (fun s => G (s + c)) (fun s => d (s + c)) := by
  filter_upwards [h] with v hv
  constructor
  · have := hv.1.comp_add_right c
    simpa using this
  · intro s hs
    rw [hv.2 (s + c) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    congr 1
    exact (intervalIntegral.integral_comp_add_right
      (fun r => 2 * Qbilin (G r) (d r) v) c).symm

/-- Stability on bounded time intervals, a special case of Lemma 5.8. -/
lemma hom_stab (H : CitedInputs) {p W ν : ℝ} (hp : 6 < p) (hW : 0 < W) (hν : 0 < ν) :
    ∃ CS ≥ (1 : ℝ), ∀ (a b : ℝ) (G g : ℝ → Vec3 → ℝ), a ≤ b →
      Measurable (Function.uncurry G) → Measurable (Function.uncurry g) → (∀ t v, 0 ≤ G t v) →
      (∀ t ∈ Icc a b, ∀ᵐ v : Vec3, G t v ≤ W * ang v ^ (-p)) → (∀ t ∈ Icc a b, ∀ v, ν * ang v ≤ nu (G t) v) →
      (∃ B : ℝ, ∀ t ∈ Icc a b, ∀ᵐ v : Vec3, ang v ^ p * |g t v| ≤ B) → HomLin a b G g →
        ∀ t ∈ Icc a b, ∀ A : ℝ, 0 ≤ A → (∀ᵐ v : Vec3, ang v ^ p * |g a v| ≤ A) →
          ∀ᵐ v : Vec3, ang v ^ p * |g t v| ≤ CS * Real.exp (CS * (t - a)) * A := by
  obtain ⟨ℓ₀, hℓ, CS, hCS, hmain⟩ := linear_stability hp hW hν H
  refine ⟨CS, hCS, ?_⟩
  intro a b G g hab hG hg hGn hGb hGν ⟨B, hB⟩ hsol t ht A hA hgA
  have h1 := hmain a b (fun t z => G t z.2) (fun t z => g t z.2) (fun _ _ => 0) (fun _ => 1) hab
    (hG.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.2)))
    (hg.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.2)))
    measurable_const (fun t z => hGn t z.2)
    (fun t ht => (hom_phaseNorm_iff hW.le _).mpr (by
      filter_upwards [hGb t ht] with v hv
      rw [abs_of_nonneg (hGn t v)]; exact hom_unweight.mpr hv))
    (fun t ht => Eventually.of_forall fun x v => hGν t ht v)
    (fun _ => ⟨one_pos, le_rfl⟩)
    (fun x x' => by rw [one_mul]; exact Real.one_le_exp (by positivity))
    ⟨max B 0, fun t ht => (hom_phaseNorm_iff (le_max_right _ _) _).mpr (by
      filter_upwards [hB t ht] with v hv
      exact hv.trans (le_max_left _ _))⟩
    (by
      have h2 := hom_ae_vel.mpr hsol
      filter_upwards [h2] with z hz t ht
      simp only [add_zero]
      have hsub : uIcc a t ⊆ uIcc a b := by
        rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      exact ⟨hz.1.mono_set hsub, hz.2 t ht⟩)
    t ht A 0 hA le_rfl
    (by simpa only [one_mul] using (hom_phaseNorm_iff hA (g a)).mpr hgA)
    (fun s hs => by
      refine le_trans (le_of_eq (congrArg (phaseNorm p) ?_))
        ((hom_phaseNorm_iff le_rfl (fun _ : Vec3 => (0 : ℝ))).mpr (Eventually.of_forall fun v => by simp))
      funext z; simp)
  simp only [one_mul, add_zero] at h1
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

lemma hom_decay_pt {p W ν η C : ℝ} (hp : 6 < p) (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (hC0 : 0 < C)
    (hrhs : ∀ G g : Vec3 → ℝ, Measurable G → Measurable g →
      (∀ w, 0 ≤ G w) → (∀ᵐ w : Vec3, G w ≤ W * ang w ^ (-p)) → (∀ v, ν * ang v ≤ nu G v) →
      ∀ Y : ℝ, 0 < Y → (∀ᵐ w : Vec3, |g w| ≤ Y * ang w ^ (-p)) → ∀ v : Vec3,
        G v ≤ W * ang v ^ (-p) →
        ang v ^ p * |2 * Qbilin G g v + nu G v * g v| ≤
          (1 - η) * nu G v * Y + C * ang v * (∫ w, ang w * |g w|))
    {a e : ℝ} {G d : ℝ → Vec3 → ℝ}
    (hG : Measurable (Function.uncurry G)) (hd : Measurable (Function.uncurry d)) (hGn : ∀ t v, 0 ≤ G t v)
    (hGb : ∀ t ∈ Icc a e, ∀ᵐ v : Vec3, G t v ≤ W * ang v ^ (-p))
    (hGν : ∀ t ∈ Icc a e, ∀ v, ν * ang v ≤ nu (G t) v) {Y n : ℝ} (hY : 0 < Y)
    (hdY : ∀ t ∈ Icc a e, ∀ᵐ v : Vec3, ang v ^ p * |d t v| ≤ Y)
    (hn : ∀ t ∈ Icc a e, ∫ w, ang w * |d t w| ≤ n) :
    ∀ᵐ v : Vec3, ∀ᵐ s ∂volume.restrict (Icc a e),
      (ν * ang v ≤ nu (G s) v ∧ nu (G s) v ≤ 2 * ang v * (W * ∫ w : Vec3, ang w ^ (-(p - 1)))) ∧
      ang v ^ p * |2 * Qbilin (G s) (d s) v + nu (G s) v * d s v| ≤
        (1 - η) * nu (G s) v * Y + C * ang v * n := by
  have ham := linS_measurable_ang
  have hNm : Measurable fun q : ℝ × Vec3 => nu (G q.1) q.2 := hom_nu_meas hG
  have hRm : Measurable fun q : ℝ × Vec3 => Qbilin (G q.1) (d q.1) q.2 := hom_Qbilin_meas hG hd
  have hdm : Measurable fun q : ℝ × Vec3 => d q.1 q.2 := hd
  have ha2 : Measurable fun q : ℝ × Vec3 => ang q.2 := ham.comp measurable_snd
  have h1 : Measurable fun q : ℝ × Vec3 =>
      ang q.2 ^ p * |2 * Qbilin (G q.1) (d q.1) q.2 + nu (G q.1) q.2 * d q.1 q.2| :=
    (ha2.pow_const p).mul ((hRm.const_mul 2).add (hNm.mul hdm)).norm
  have h2 : Measurable fun q : ℝ × Vec3 => (1 - η) * nu (G q.1) q.2 * Y + C * ang q.2 * n :=
    ((hNm.const_mul _).mul_const _).add ((ha2.const_mul C).mul_const n)
  refine hom_ae_swap (P := fun q => (ν * ang q.2 ≤ nu (G q.1) q.2 ∧
      nu (G q.1) q.2 ≤ 2 * ang q.2 * (W * ∫ w : Vec3, ang w ^ (-(p - 1)))) ∧
      ang q.2 ^ p * |2 * Qbilin (G q.1) (d q.1) q.2 + nu (G q.1) q.2 * d q.1 q.2| ≤
        (1 - η) * nu (G q.1) q.2 * Y + C * ang q.2 * n)
    (((measurableSet_le (ha2.const_mul ν) hNm).inter
      (measurableSet_le hNm ((ha2.const_mul 2).mul_const _))).inter (measurableSet_le h1 h2)) ?_
  intro s hs
  have hGs : Measurable (G s) := hG.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))
  have hds : Measurable (d s) := hd.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))
  have hdb : ∀ᵐ w : Vec3, |d s w| ≤ Y * ang w ^ (-p) := by
    filter_upwards [hdY s hs] with w hw
    exact hom_unweight.mp hw
  filter_upwards [hGb s hs] with v hv
  have hav := ang_pos v
  refine ⟨⟨hGν s hs v, ?_⟩, ?_⟩
  · exact (linS_nu_le hp hGs (hGn s) (hGb s hs) v).trans
      (mul_le_mul_of_nonneg_left (linS_int_ang_le hp hGs (hGn s) (hGb s hs)) (by positivity))
  · refine (hrhs (G s) (d s) hGs hds (hGn s) (hGb s hs) (hGν s hs) Y hY hdb v hv).trans ?_
    have := mul_le_mul_of_nonneg_left (hn s hs) (mul_nonneg hC0.le hav.le)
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

lemma hom_nu_time_meas {G : ℝ → Vec3 → ℝ} (hG : Measurable (Function.uncurry G)) (v : Vec3) :
    Measurable fun s : ℝ => nu (G s) v := by
  unfold nu
  apply core_meas_integral
  have h1 : Measurable fun q : ℝ × Vec3 => ‖v - q.2‖ := by fun_prop
  exact h1.mul hG

/-- Decay of a solution of the linear equation, up to a part of its supremum and up to `∫ ang |d|`. -/
lemma hom_decay (H : CitedInputs) {p W ν : ℝ} (hp : 6 < p) (hW : 0 < W) (hν : 0 < ν) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 4), ∃ C ≥ (1 : ℝ), ∀ (a e : ℝ) (G d : ℝ → Vec3 → ℝ), a ≤ e →
      Measurable (Function.uncurry G) → Measurable (Function.uncurry d) → (∀ t v, 0 ≤ G t v) →
      (∀ t ∈ Icc a e, ∀ᵐ v : Vec3, G t v ≤ W * ang v ^ (-p)) → (∀ t ∈ Icc a e, ∀ v, ν * ang v ≤ nu (G t) v) →
      HomLin a e G d → ∀ Y > 0, (∀ t ∈ Icc a e, ∀ᵐ v : Vec3, ang v ^ p * |d t v| ≤ Y) →
      ∀ n : ℝ, (∀ t ∈ Icc a e, ∫ w, ang w * |d t w| ≤ n) →
      ∀ Y₀ : ℝ, (∀ᵐ v : Vec3, ang v ^ p * |d a v| ≤ Y₀) →
        ∀ᵐ v : Vec3, ang v ^ p * |d e v| ≤ Real.exp (-(ν * (e - a))) * Y₀ + ((1 - η) * Y + C * n) ∧
          ang v ^ p * |d e v| ≤ max Y₀ ((1 - η) * Y + C * n) := by
  obtain ⟨η, hη, C, hC, hrhs⟩ := hom_rhs H hp hW hν
  have hC0 : 0 < C := by linarith
  have hC1 : max 1 (C / ν) ≥ 1 := le_max_left _ _
  refine ⟨η, hη, max 1 (C / ν), hC1, ?_⟩
  intro a e G d hae hG hd hGn hGb hGν hsol Y hY hdY n hn Y₀ hY₀
  have hn0 : 0 ≤ n := (integral_nonneg fun w => mul_nonneg (ang_pos w).le (abs_nonneg _)).trans
    (hn a ⟨le_rfl, hae⟩)
  have hpt := hom_decay_pt hp hη hC0 hrhs hG hd hGn hGb hGν hY hdY hn
  have hsol' : ∀ᵐ v : Vec3, IntervalIntegrable (fun s => 2 * Qbilin (G s) (d s) v) volume a e ∧
    ∀ s ∈ Icc a e, d s v = d a v + ∫ r in a..s, 2 * Qbilin (G r) (d r) v := hsol
  filter_upwards [hsol', hpt, hY₀] with v hv hvP hv0
  have hm := hom_nu_time_meas hG v
  exact hom_decay_scalar (y := fun s => d s v) (D := fun s => 2 * Qbilin (G s) (d s) v)
    (N := fun s => nu (G s) v) hae hν (one_le_ang v) (Real.rpow_pos_of_pos (ang_pos v) p) hη hY hC0 hn0
    hm hv.1 hv.2 hvP hv0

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

end GasFollowsEuler.HomAux
