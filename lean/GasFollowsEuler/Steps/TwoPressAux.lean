-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoBulk

public import GasFollowsEuler.Steps.ErrDenseAux

import GasFollowsEuler.Steps.ErrThinAux

import GasFollowsEuler.Steps.ChangeRef

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Tactic

@[expose] public section

/-!
# Tools for the pressure

Moments and entropy of a function with a finite norm, the largest entropy for a given bulk, and the bound of `ρ θ` by the entropy
relative to a Maxwellian if the gas is hot.
-/

namespace GasFollowsEuler.PressAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology RealInnerProductSpace

/-! ### Moments -/

lemma vf_poly {f : Vec3 → ℝ} (hf : VelFin f) {φ : Vec3 → ℝ} (hφ : Measurable φ) {c : ℝ}
    (h : ∀ v, |φ v| ≤ c * ang v ^ 2) : Integrable fun v => φ v * f v := by
  refine (hf.integrable_ang_cube.const_mul c).mono' (hφ.mul hf.meas).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  have h1 := one_le_ang v
  have hc : 0 ≤ c * ang v ^ 2 := (abs_nonneg _).trans (h v)
  have h0 := hf.nonneg v
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  calc |φ v| * f v ≤ c * ang v ^ 2 * f v := mul_le_mul_of_nonneg_right (h v) h0
    _ ≤ c * ang v ^ 2 * f v * ang v := le_mul_of_one_le_right (mul_nonneg hc h0) h1
    _ = c * (ang v ^ 3 * f v) := by ring

lemma vf_log {f : Vec3 → ℝ} (hf : VelFin f) : Integrable fun v => f v * Real.log (f v) := by
  refine hf.integrable_mul_log.norm.mono' (hf.meas.mul (Real.measurable_log.comp hf.meas)).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [norm_mul (ang v ^ 2), Real.norm_of_nonneg (sq_nonneg (ang v))]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_ang v))

lemma vf_temp {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) : 0 < tempV f := by
  obtain ⟨p, hp, W, hg⟩ := hf
  obtain ⟨_, _, H⟩ := ErrAux.thin_means hp (le_max_left 1 W)
  exact (H f ⟨hg.meas, hg.nonneg, hg.bound.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩ hρ).1

lemma sub_sq_le (U v : Vec3) : ‖v - U‖ ^ 2 ≤ (1 + ‖U‖) ^ 2 * ang v ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h1 := norm_sub_le v U
  have h2 := norm_le_ang v
  have h3 := one_le_ang v
  nlinarith [norm_nonneg U]

lemma vf_sub_sq {f : Vec3 → ℝ} (hf : VelFin f) (U : Vec3) : Integrable fun v => ‖v - U‖ ^ 2 * f v :=
  vf_poly hf (by fun_prop) (c := (1 + ‖U‖) ^ 2) fun v => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact sub_sq_le U v

lemma vf_smul {f : Vec3 → ℝ} (hf : VelFin f) : Integrable fun v : Vec3 => f v • v := by
  refine hf.integrable_ang_cube.mono' (hf.meas.smul measurable_id).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hf.nonneg v), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg v)
  have h1 := one_le_ang v
  calc ‖v‖ ≤ ang v := norm_le_ang v
    _ ≤ ang v ^ 3 := le_self_pow₀ h1 (by norm_num)

lemma vf_temp_eq {f : Vec3 → ℝ} (hρ : 0 < dens f) : (∫ v, ‖v - meanV f‖ ^ 2 * f v) = 3 * dens f * tempV f := by
  unfold tempV; field_simp

lemma vf_mean {f : Vec3 → ℝ} (hρ : 0 < dens f) : (∫ v : Vec3, f v • v) = dens f • meanV f := by
  unfold meanV; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]

lemma vf_second {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) :
    (∫ v, ‖v‖ ^ 2 * f v) = 3 * dens f * tempV f + dens f * ‖meanV f‖ ^ 2 := by
  have i1 := vf_smul hf
  have j1 : Integrable (fun v : Vec3 => ⟪meanV f, f v • v⟫) := i1.const_inner _
  have e1 : (∫ v : Vec3, ⟪meanV f, f v • v⟫) = dens f * ‖meanV f‖ ^ 2 := by
    rw [integral_inner i1, vf_mean hρ, inner_smul_right, real_inner_self_eq_norm_sq]
  have hpt : (fun v : Vec3 => ‖v‖ ^ 2 * f v) = fun v : Vec3 =>
      (‖v - meanV f‖ ^ 2 * f v + 2 * ⟪meanV f, f v • v⟫) - ‖meanV f‖ ^ 2 * f v := by
    ext v
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]
    ring
  have i2 := vf_sub_sq hf (meanV f)
  rw [hpt]
  have e2 : (∫ v : Vec3, ((‖v - meanV f‖ ^ 2 * f v + 2 * ⟪meanV f, f v • v⟫) - ‖meanV f‖ ^ 2 * f v)) =
      (∫ v : Vec3, (‖v - meanV f‖ ^ 2 * f v + 2 * ⟪meanV f, f v • v⟫)) - ∫ v, ‖meanV f‖ ^ 2 * f v :=
    integral_sub (i2.add (j1.const_mul 2)) (hf.integrable.const_mul _)
  have e3 : (∫ v : Vec3, (‖v - meanV f‖ ^ 2 * f v + 2 * ⟪meanV f, f v • v⟫)) =
      (∫ v : Vec3, ‖v - meanV f‖ ^ 2 * f v) + ∫ v : Vec3, 2 * ⟪meanV f, f v • v⟫ :=
    integral_add i2 (j1.const_mul 2)
  rw [e2, e3, integral_const_mul, integral_const_mul, e1, vf_temp_eq hρ]
  change _ + _ - _ * dens f = _
  ring

/-! ### The entropy relative to a Maxwellian -/

lemma log_maxw {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u v : Vec3) :
    Real.log (maxwellian ρ u θ v) = Real.log ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ)
      - (2 * θ)⁻¹ * ‖v - u‖ ^ 2 := by
  unfold maxwellian
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

lemma rel_maxw {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u v : Vec3) {x : ℝ} (hx : 0 ≤ x) :
    relDensity x (maxwellian ρ u θ v) = ((x * Real.log x -
      (Real.log ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ) + 1) * x) + (2 * θ)⁻¹ * (‖v - u‖ ^ 2 * x)) +
        maxwellian ρ u θ v := by
  unfold relDensity
  have hM := maxwellian_pos hρ hθ u v
  rcases hx.eq_or_lt with h | h
  · rw [← h]; ring
  · rw [Real.log_div h.ne' hM.ne', log_maxw hρ hθ]; ring

lemma maxw_int {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u : Vec3) : Integrable (maxwellian ρ u θ) :=
  (tb_maxw_velFin hρ hθ u).integrable

lemma rel_int {f : Vec3 → ℝ} (hf : VelFin f) {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u : Vec3) :
    Integrable (fun v => relDensity (f v) (maxwellian ρ u θ v)) ∧
      (∫ v, relDensity (f v) (maxwellian ρ u θ v)) = (∫ v, f v * Real.log (f v)) -
        (Real.log ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ) + 1) * dens f +
          (2 * θ)⁻¹ * (∫ v, ‖v - u‖ ^ 2 * f v) + ρ := by
  have hpt : (fun v => relDensity (f v) (maxwellian ρ u θ v)) = fun v => ((f v * Real.log (f v) -
      (Real.log ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ) + 1) * f v) + (2 * θ)⁻¹ * (‖v - u‖ ^ 2 * f v)) +
        maxwellian ρ u θ v := by
    ext v; exact rel_maxw hρ hθ u v (hf.nonneg v)
  have k1 := (vf_log hf).sub (hf.integrable.const_mul
    (Real.log ρ - 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ) + 1))
  have k2 := k1.add ((vf_sub_sq hf u).const_mul (2 * θ)⁻¹)
  have k3 := k2.add (maxw_int hρ hθ u)
  rw [hpt]
  refine ⟨k3, ?_⟩
  refine (integral_add k2 (maxw_int hρ hθ u)).trans ?_
  rw [integral_maxwellian hθ]
  congr 1
  refine (integral_add k1 ((vf_sub_sq hf u).const_mul (2 * θ)⁻¹)).trans ?_
  rw [integral_const_mul]
  congr 1
  refine (integral_sub (vf_log hf) (hf.integrable.const_mul _)).trans ?_
  rw [integral_const_mul]
  rfl

lemma rel_locMax {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) :
    (∫ v, relDensity (f v) (locMax f v)) = (∫ v, f v * Real.log (f v)) - dens f * Real.log (dens f) +
      3 / 2 * dens f * Real.log (tempV f) + dens f * (3 / 2 * Real.log (2 * Real.pi) + 3 / 2) := by
  have hT := vf_temp hf hρ
  have h := (rel_int hf hρ hT (meanV f)).2
  unfold locMax
  rw [h, vf_temp_eq hρ]
  field_simp
  ring

/-! ### The radius of the bulk and the entropy -/

lemma mass_split {f : Vec3 → ℝ} (hi : Integrable f) (U : Vec3) (r : ℝ) :
    (∫ v in Metric.closedBall U r, f v) + (∫ v in (Metric.closedBall U r)ᶜ, f v) = dens f :=
  integral_add_compl Metric.isClosed_closedBall.measurableSet hi

lemma radius_le_temp {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) : bulkRadius f ≤ 4 * √(tempV f) := by
  have hT := vf_temp hf hρ
  have hs := Real.sqrt_pos.mpr hT
  refine bulkRadius_le (by positivity) (U := meanV f) ?_
  unfold IsFull
  have h1 := mass_split hf.integrable (meanV f) (4 * √(tempV f))
  have h2 : (∫ v in (Metric.closedBall (meanV f) (4 * √(tempV f)))ᶜ, f v) ≤
      (16 * tempV f)⁻¹ * (3 * dens f * tempV f) := by
    rw [← vf_temp_eq hρ, ← integral_const_mul]
    have i2 := (vf_sub_sq hf (meanV f)).const_mul (16 * tempV f)⁻¹
    refine (setIntegral_mono_on hf.integrable.integrableOn i2.integrableOn
      Metric.isClosed_closedBall.measurableSet.compl fun v hv => ?_).trans
      (setIntegral_le_integral i2 (ae_of_all _ fun v => ?_))
    · have h3 : 4 * √(tempV f) < ‖v - meanV f‖ := by
        rw [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hv; exact hv
      have h4 : 16 * tempV f ≤ ‖v - meanV f‖ ^ 2 := by
        calc 16 * tempV f = (4 * √(tempV f)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hT.le]; norm_num
          _ ≤ _ := pow_le_pow_left₀ (by positivity) h3.le 2
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (hf.nonneg v) ?_
      rw [inv_mul_eq_div, one_le_div (by positivity)]; exact h4
    · exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hf.nonneg v))
  have h5 : (16 * tempV f)⁻¹ * (3 * dens f * tempV f) = 3 / 16 * dens f := by field_simp
  rw [h5] at h2
  linarith

lemma ball_vol (U : Vec3) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.closedBall U r) = r ^ 3 * volume.real (Metric.ball (0 : Vec3) 1) := by
  have h3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  rw [Measure.real, Measure.addHaar_closedBall volume U hr.le, h3, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Measure.real]

/-- The largest entropy of a function with the mass `ρ`, the temperature `θ` and the radius `r_b`. -/
lemma ent_upper : ∃ C ≥ (0 : ℝ), ∀ f : Vec3 → ℝ, VelFin f → 0 < dens f →
    -(∫ v, f v * Real.log (f v)) ≤ dens f * (-Real.log (dens f) + 9 / 4 * Real.log (bulkRadius f) +
      3 / 8 * Real.log (tempV f) + C) := by
  set V := volume.real (Metric.ball (0 : Vec3) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set G : ℝ := (2 * Real.pi) ^ ((3 : ℝ) / 2) with hG
  have hG0 : 0 < G := by positivity
  refine ⟨3 + V + G, by positivity, fun f hf hρ => ?_⟩
  have hT := vf_temp hf hρ
  have hr := bulkRadius_pos hf.nonneg hρ
  have hrT := radius_le_temp hf hρ
  set ρ := dens f with hρd
  set θ := tempV f with hθ
  set r := bulkRadius f with hrd
  set Bb := Metric.closedBall (bulkCenter f) r with hBb
  have hBm : MeasurableSet Bb := Metric.isClosed_closedBall.measurableSet
  set mb := ∫ v in Bb, f v with hmb
  have hfull : 3 / 4 * ρ ≤ mb := isFull_bulkCenter hf.nonneg hρ
  have hle : mb ≤ ρ := setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)
  -- the pointwise bound
  have hpt : ∀ v, ((((Real.log ρ + 1 - 3 / 2 * Real.log θ) * f v + (3 / 2 * Real.log θ - 3 * Real.log r) * Bb.indicator f v)
      - (2 * θ)⁻¹ * (‖v - meanV f‖ ^ 2 * f v)) - Bb.indicator (fun _ => ρ * (r ^ 3)⁻¹) v)
        - G * maxwellian ρ (meanV f) θ v ≤ f v * Real.log (f v) := by
    intro v
    have hM := maxwellian_pos hρ hT (meanV f) v
    have h0 := hf.nonneg v
    have hlogG : Real.log G = 3 / 2 * Real.log (2 * Real.pi) := Real.log_rpow (by positivity) _
    by_cases hv : v ∈ Bb
    · rw [indicator_of_mem hv, indicator_of_mem hv]
      have hb : 0 < ρ * (r ^ 3)⁻¹ := by positivity
      have h1 := relEntropy_integrand_nonneg h0 hb
      have h2 : f v * Real.log (f v / (ρ * (r ^ 3)⁻¹)) = f v * Real.log (f v) - (Real.log ρ - 3 * Real.log r) * f v := by
        rcases h0.eq_or_lt with h | h
        · rw [← h]; ring
        · rw [Real.log_div h.ne' hb.ne', Real.log_mul hρ.ne' (by positivity), Real.log_inv, Real.log_pow]
          push_cast; ring
      rw [h2] at h1
      have h3 : 0 ≤ (2 * θ)⁻¹ * (‖v - meanV f‖ ^ 2 * f v) := by positivity
      have h4 : 0 ≤ G * maxwellian ρ (meanV f) θ v := by positivity
      linarith
    · rw [indicator_of_notMem hv, indicator_of_notMem hv]
      have hb : 0 < G * maxwellian ρ (meanV f) θ v := by positivity
      have h1 := relEntropy_integrand_nonneg h0 hb
      have h2 : f v * Real.log (f v / (G * maxwellian ρ (meanV f) θ v)) = f v * Real.log (f v) -
          (Real.log ρ - 3 / 2 * Real.log θ) * f v + (2 * θ)⁻¹ * (‖v - meanV f‖ ^ 2 * f v) := by
        rcases h0.eq_or_lt with h | h
        · rw [← h]; ring
        · rw [Real.log_div h.ne' hb.ne', Real.log_mul hG0.ne' hM.ne', log_maxw hρ hT, hlogG]
          ring
      rw [h2] at h1
      linarith
  have hfin : volume Bb ≠ ⊤ := measure_closedBall_lt_top.ne
  have j1 := (hf.integrable.const_mul (Real.log ρ + 1 - 3 / 2 * Real.log θ)).add
    ((hf.integrable.indicator hBm).const_mul (3 / 2 * Real.log θ - 3 * Real.log r))
  have j2 := j1.sub ((vf_sub_sq hf (meanV f)).const_mul (2 * θ)⁻¹)
  have j3' : Integrable (Bb.indicator (fun _ : Vec3 => ρ * (r ^ 3)⁻¹)) :=
    (integrableOn_const hfin).integrable_indicator hBm
  have j3 := j2.sub j3'
  have j4' := (maxw_int hρ hT (meanV f)).const_mul G
  have j4 := j3.sub j4'
  have h := integral_mono j4 (vf_log hf) hpt
  have e4 := integral_sub j3 j4'
  have e3 := integral_sub j2 j3'
  have e2 := integral_sub j1 ((vf_sub_sq hf (meanV f)).const_mul (2 * θ)⁻¹)
  have e1 := integral_add (hf.integrable.const_mul (Real.log ρ + 1 - 3 / 2 * Real.log θ))
    ((hf.integrable.indicator hBm).const_mul (3 / 2 * Real.log θ - 3 * Real.log r))
  have e5 : (∫ v, Bb.indicator (fun _ : Vec3 => ρ * (r ^ 3)⁻¹) v) = ρ * V := by
    rw [integral_indicator hBm, setIntegral_const, ball_vol _ hr, smul_eq_mul]
    field_simp
    rfl
  simp only [Pi.sub_apply, Pi.add_apply] at h e4 e3 e2 e1
  rw [e4, e3, e2, e1, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_indicator hBm, e5, integral_maxwellian hT, vf_temp_eq hρ] at h
  change (Real.log ρ + 1 - 3 / 2 * Real.log θ) * ρ + (3 / 2 * Real.log θ - 3 * Real.log r) * mb -
    (2 * θ)⁻¹ * (3 * ρ * θ) - ρ * V - G * ρ ≤ _ at h
  have h6 : (2 * θ)⁻¹ * (3 * ρ * θ) = 3 / 2 * ρ := by field_simp
  rw [h6] at h
  -- the radius and the temperature
  have h7 : Real.log r - 1 / 2 * Real.log θ ≤ 2 := by
    have h8 := Real.log_le_log hr hrT
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hT).ne', Real.log_sqrt hT.le] at h8
    have h9 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast; linarith
    linarith
  have h10 : (mb - 3 / 4 * ρ) * (Real.log r - 1 / 2 * Real.log θ) ≤ (mb - 3 / 4 * ρ) * 2 :=
    mul_le_mul_of_nonneg_left h7 (by linarith)
  nlinarith

/-! ### Hot gas -/

lemma maxw_second {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u : Vec3) :
    (∫ v, ang v ^ 2 * maxwellian ρ u θ v) = ρ * (1 + 3 * θ + ‖u‖ ^ 2) := by
  have hf := tb_maxw_velFin hρ hθ u
  have hd : dens (maxwellian ρ u θ) = ρ := integral_maxwellian hθ u
  have hd0 : 0 < dens (maxwellian ρ u θ) := by rw [hd]; exact hρ
  have hm : meanV (maxwellian ρ u θ) = u := by
    unfold meanV
    rw [hd, integral_maxwellian_smul hθ, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have ht : tempV (maxwellian ρ u θ) = θ := by
    unfold tempV
    rw [hd, hm, integral_maxwellian_norm_sub_sq hθ]; field_simp
  have h := vf_second hf hd0
  rw [hd, hm, ht] at h
  have hpt : (fun v => ang v ^ 2 * maxwellian ρ u θ v) = fun v => maxwellian ρ u θ v + ‖v‖ ^ 2 * maxwellian ρ u θ v := by
    ext v; rw [ang_sq]; ring
  have i2 : Integrable fun v => ‖v‖ ^ 2 * maxwellian ρ u θ v := by simpa using vf_sub_sq hf 0
  rw [hpt, integral_add hf.integrable i2, integral_maxwellian hθ, h]
  ring

/-- A gas that is much hotter than the reference is far from it, and `ρ θ` is at most a multiple of the entropy. -/
lemma hot_ent {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ Θ ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ f : Vec3 → ℝ, VelFin f → 0 < dens f → Θ ≤ tempV f →
      dens f * tempV f ≤ C * velEnt f S.gas := by
  obtain ⟨C₁, hC₁, H⟩ := change_reference hm hB
  have hC0 : 0 < C₁ := by linarith
  set K := B * (1 + 3 * B + B ^ 2) with hK
  have hK0 : 0 < K := by positivity
  set δ := min 1 (m / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨max 1 (2 * (K + 1) / m), le_max_left _ _, C₁ + (1 + K) * (4 * C₁ / δ ^ 2), ?_, ?_⟩
  · have : 0 ≤ (1 + K) * (4 * C₁ / δ ^ 2) := by positivity
    linarith
  intro S hS f hf hρ hΘ
  obtain ⟨b1, b2, b3, b4, b5⟩ := hS
  have hSρ : 0 < S.ρ := hm.trans_le b1
  have hSθ : 0 < S.θ := hm.trans_le b4
  have hT := vf_temp hf hρ
  have hMf := tb_maxw_velFin hSρ hSθ (S.u • e1)
  obtain ⟨ri, -⟩ := rel_int hf hSρ hSθ (S.u • e1)
  have hrel0 : ∀ v, 0 ≤ relDensity (f v) (S.gas v) := fun v =>
    relEntropy_integrand_nonneg (hf.nonneg v) (maxwellian_pos hSρ hSθ _ v)
  set I := ∫ v, ang v ^ 2 * |f v - S.gas v| with hI
  have i1 : Integrable fun v => ang v ^ 2 * f v :=
    vf_poly hf (by unfold ang angR; fun_prop) (c := 1) fun v => by rw [abs_of_nonneg (sq_nonneg _), one_mul]
  have i2 : Integrable fun v => ang v ^ 2 * S.gas v :=
    vf_poly hMf (by unfold ang angR; fun_prop) (c := 1) fun v => by rw [abs_of_nonneg (sq_nonneg _), one_mul]
  have i3 : Integrable fun v => ang v ^ 2 * |f v - S.gas v| := by
    have := (i1.sub i2).norm
    refine this.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply]
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  have hs : ∀ s ∈ Icc (0 : ℝ) C₁⁻¹, s * I ≤ velEnt f S.gas + C₁ * s ^ 2 := by
    intro s hs
    have h := (H S S f ⟨b1, b2, b3, b4, b5⟩ ⟨b1, b2, b3, b4, b5⟩ hf.meas hf.nonneg).2 s hs
    have e1 : (∫⁻ v, ENNReal.ofReal (s * ang v ^ 2 * |f v - S.gas v|)) = ENNReal.ofReal (s * I) := by
      rw [hI, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (i3.const_mul s)
        (ae_of_all _ fun v => mul_nonneg hs.1 (by positivity))]
      refine lintegral_congr fun v => ?_
      rw [mul_assoc]
    have e2 : (∫⁻ v, ENNReal.ofReal (relDensity (f v) (S.gas v))) = ENNReal.ofReal (velEnt f S.gas) :=
      (ofReal_integral_eq_lintegral_ofReal ri (ae_of_all _ hrel0)).symm
    have hve : 0 ≤ velEnt f S.gas := integral_nonneg hrel0
    rw [e1, e2, ← ENNReal.ofReal_add hve (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  -- the lower bounds for `I`
  have eM : (∫ v, ang v ^ 2 * S.gas v) ≤ K := by
    change (∫ v, ang v ^ 2 * maxwellian S.ρ (S.u • e1) S.θ v) ≤ K
    rw [maxw_second hSρ hSθ, hK, norm_smul, show ‖e1‖ = 1 from stdBasis_norm 0, mul_one, Real.norm_eq_abs]
    gcongr
  have ef : (∫ v, ang v ^ 2 * f v) = dens f + (3 * dens f * tempV f + dens f * ‖meanV f‖ ^ 2) := by
    have i4 : Integrable fun v => ‖v‖ ^ 2 * f v := by simpa using vf_sub_sq hf 0
    have hpt : (fun v => ang v ^ 2 * f v) = fun v => f v + ‖v‖ ^ 2 * f v := by
      ext v; rw [ang_sq]; ring
    rw [hpt, integral_add hf.integrable i4, vf_second hf hρ]; rfl
  have l1 : 3 * (dens f * tempV f) - K ≤ I := by
    have h1 : (∫ v, ang v ^ 2 * f v) - (∫ v, ang v ^ 2 * S.gas v) ≤ I := by
      rw [← integral_sub i1 i2]
      refine integral_mono (i1.sub i2) i3 fun v => ?_
      simp only
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    have h2 : 0 ≤ dens f * ‖meanV f‖ ^ 2 := by positivity
    linarith
  have l2 : S.ρ - dens f ≤ I := by
    have h0 : (∫ v, S.gas v) = S.ρ := integral_maxwellian hSθ _
    have h0' : S.ρ - dens f = ∫ v, (S.gas v - f v) := by
      rw [← h0]; exact (integral_sub hMf.integrable hf.integrable).symm
    rw [h0']
    refine integral_mono (hMf.integrable.sub hf.integrable) i3 fun v => ?_
    simp only
    have h3 := neg_le_abs (f v - S.gas v)
    have h4 : 1 ≤ ang v ^ 2 := one_le_pow₀ (one_le_ang v)
    have h5 := le_mul_of_one_le_left (abs_nonneg (f v - S.gas v)) h4
    change maxwellian S.ρ (S.u • e1) S.θ v - f v ≤ _
    change -(f v - maxwellian S.ρ (S.u • e1) S.θ v) ≤ _ at h3
    linarith
  have l3 : δ ≤ I := by
    rcases le_or_gt (K + 1) (dens f * tempV f) with h | h
    · refine (min_le_left _ _).trans ?_
      linarith
    · refine (min_le_right _ _).trans ?_
      have h1 : 2 * (K + 1) / m ≤ tempV f := (le_max_right _ _).trans hΘ
      have h2 : dens f * (2 * (K + 1) / m) ≤ K + 1 := (mul_le_mul_of_nonneg_left h1 hρ.le).trans h.le
      have h3 : dens f * (2 * (K + 1)) ≤ (K + 1) * m := by
        rw [← mul_div_assoc, div_le_iff₀ hm] at h2; exact h2
      have h4 : dens f ≤ m / 2 := by nlinarith
      linarith
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have h1 := hs (δ / (2 * C₁)) ⟨by positivity, by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hC0]; nlinarith⟩
  have h2 : δ ^ 2 / (4 * C₁) ≤ velEnt f S.gas := by
    have h3 : δ / (2 * C₁) * δ ≤ δ / (2 * C₁) * I := by gcongr
    have h4 : δ / (2 * C₁) * δ - C₁ * (δ / (2 * C₁)) ^ 2 = δ ^ 2 / (4 * C₁) := by field_simp; ring
    linarith
  have h5 := hs C₁⁻¹ ⟨by positivity, le_rfl⟩
  have h6 : I ≤ C₁ * velEnt f S.gas + 1 := by
    have h7 := mul_le_mul_of_nonneg_left h5 hC0.le
    have h8 : C₁ * (C₁⁻¹ * I) = I := by field_simp
    have h9 : C₁ * (velEnt f S.gas + C₁ * C₁⁻¹ ^ 2) = C₁ * velEnt f S.gas + 1 := by field_simp
    rw [h8, h9] at h7; exact h7
  have h10 : 1 ≤ 4 * C₁ / δ ^ 2 * velEnt f S.gas := by
    have h11 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * C₁ / δ ^ 2)
    have h12 : 4 * C₁ / δ ^ 2 * (δ ^ 2 / (4 * C₁)) = 1 := by field_simp
    linarith
  have h13 : 1 + K ≤ (1 + K) * (4 * C₁ / δ ^ 2 * velEnt f S.gas) := le_mul_of_one_le_right (by positivity) h10
  have h14 : 0 < dens f * tempV f := by positivity
  linarith

/-! ### The numbers in Lemma 10.1 (i) -/

lemma much_real {Cq Ch Θ pm pM C₁ : ℝ} (hCq : 1 ≤ Cq) (hCh : 1 ≤ Ch) (hΘ : 1 ≤ Θ) (hpm : 0 < pm) (hpM : pm ≤ pM)
    (hC₁ : 1 ≤ C₁) :
    ∃ A₀ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ A ρ r θ q pb a D e : ℝ, 0 < A → A ≤ A₀ → 0 < ρ → 0 < r → 0 < θ → 0 < q →
      pm ≤ pb → pb ≤ pM → 0 ≤ a → a ≤ C₁ * A → 0 ≤ D → 0 ≤ e → q ≤ Cq * (ρ * r ^ (3 / 2 : ℝ) * θ ^ (1 / 4 : ℝ)) →
      r ≤ 4 * √θ → (Θ ≤ θ → ρ * θ ≤ Ch * e) → ρ ^ 2 * r ≤ A ^ (-(2 / 25) : ℝ) * D → 0 < 1 + Real.log (q / pb) →
        a * (ρ * pb * (1 + Real.log (q / pb))) ≤ A ^ (1 / 4 : ℝ) * D + C * A ^ (3 / 2 : ℝ) * e := by
  have hpM0 : 0 < pM := hpm.trans_le hpM
  set C₂ : ℝ := 1 + |Real.log (2 * Cq / pm)| with hC₂
  have hC₂1 : 1 ≤ C₂ := by rw [hC₂]; linarith [abs_nonneg (Real.log (2 * Cq / pm))]
  set c : ℝ := min 1 ((pm / (6 * Cq)) ^ 2) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc0
  set C₆ : ℝ := (C₂ + 1) * (√c)⁻¹ * Ch with hC₆
  have hC₆0 : 0 < C₆ := by positivity
  set C₅ : ℝ := 1 + C₁ * pM * (C₂ + 6) with hC₅
  have hC₅1 : 1 ≤ C₅ := by
    have : 0 ≤ C₁ * pM * (C₂ + 6) := by positivity
    linarith
  have hC₅0 : 0 < C₅ := by linarith
  refine ⟨min (c / Θ) (C₅⁻¹ ^ (100 / 7 : ℝ)), ⟨lt_min (by positivity) (by positivity), (min_le_right _ _).trans
    (Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ hC₅1) (by norm_num))⟩, 1 + C₁ * pM * C₆, ?_, ?_⟩
  · have : 0 ≤ C₁ * pM * C₆ := by positivity
    linarith
  intro A ρ r θ q pb a D e hA hA₀ hρ hr hθ hq hpb1 hpb2 ha0 ha hD he hqC hrθ hhot hX hL
  have hpb : 0 < pb := hpm.trans_le hpb1
  have hAc : A ≤ c / Θ := hA₀.trans (min_le_left _ _)
  have hA1 : A ≤ 1 := hAc.trans (by rw [div_le_one (by linarith)]; linarith)
  have hA5 : C₅ * A ^ (7 / 100 : ℝ) ≤ 1 := by
    have h1 : A ^ (7 / 100 : ℝ) ≤ C₅⁻¹ := by
      calc A ^ (7 / 100 : ℝ) ≤ (C₅⁻¹ ^ (100 / 7 : ℝ)) ^ (7 / 100 : ℝ) :=
            Real.rpow_le_rpow hA.le (hA₀.trans (min_le_right _ _)) (by norm_num)
        _ = C₅⁻¹ := by rw [← Real.rpow_mul (by positivity)]; norm_num
    calc C₅ * A ^ (7 / 100 : ℝ) ≤ C₅ * C₅⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hC₅0.ne'
  have hsθ : 0 < √θ := Real.sqrt_pos.mpr hθ
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  set X := ρ * r with hXd
  have hX0 : 0 < X := by positivity
  -- the pressure
  have hq2 : q ≤ 2 * Cq * (X * √θ) := by
    refine hqC.trans ?_
    have h1 : r ^ (3 / 2 : ℝ) = r * r ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr, Real.rpow_one]
    have h2 : r ^ (1 / 2 : ℝ) ≤ 2 * θ ^ (1 / 4 : ℝ) := by
      calc r ^ (1 / 2 : ℝ) ≤ (4 * √θ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hr.le hrθ (by norm_num)
        _ = 2 * θ ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hsθ.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hθ.le,
            show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
    have h3 : θ ^ (1 / 4 : ℝ) * θ ^ (1 / 4 : ℝ) = √θ := by
      rw [← Real.rpow_add hθ, Real.sqrt_eq_rpow]; norm_num
    calc Cq * (ρ * r ^ (3 / 2 : ℝ) * θ ^ (1 / 4 : ℝ)) ≤ Cq * (ρ * (r * (2 * θ ^ (1 / 4 : ℝ))) * θ ^ (1 / 4 : ℝ)) := by
          rw [h1]; gcongr
      _ = 2 * Cq * (ρ * r * (θ ^ (1 / 4 : ℝ) * θ ^ (1 / 4 : ℝ))) := by ring
      _ = _ := by rw [h3]
  have hqp : q / pb ≤ 2 * Cq / pm * (X * √θ) := by
    calc q / pb ≤ 2 * Cq * (X * √θ) / pm := by gcongr
      _ = _ := by ring
  have hLle : 1 + Real.log (q / pb) ≤ C₂ + Real.log X + 1 / 2 * Real.log θ := by
    have h1 := Real.log_le_log (by positivity) hqp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hX0.ne' hsθ.ne', Real.log_sqrt hθ.le] at h1
    have h2 := le_abs_self (Real.log (2 * Cq / pm))
    rw [hC₂]; linarith
  have hlX : Real.log X ≤ X := (Real.log_le_sub_one_of_pos hX0).trans (by linarith)
  have hρX : ρ * X ≤ A ^ (-(2 / 25) : ℝ) * D := by rw [hXd]; convert hX using 1; ring
  -- the common bound
  have hmain : ρ * (1 + Real.log (q / pb)) ≤ (C₂ + 6) * A ^ (-(17 / 25) : ℝ) * D + C₆ * √A * e := by
    have hpow : A ^ (-(17 / 25) : ℝ) = A ^ (-(3 / 5) : ℝ) * A ^ (-(2 / 25) : ℝ) := by
      rw [← Real.rpow_add hA]; norm_num
    have h35 : 1 ≤ A ^ (-(3 / 5) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hA hA1 (by norm_num)
    have hAD : 0 ≤ A ^ (-(2 / 25) : ℝ) * D := by positivity
    rcases le_or_gt (c / A) θ with h | h
    · -- hot gas
      have hθΘ : Θ ≤ θ := by
        refine le_trans ?_ h
        rw [le_div_iff₀ hA]
        rw [le_div_iff₀ (by linarith)] at hAc
        linarith
      have hθ1 : 1 ≤ θ := hΘ.trans hθΘ
      have hs1 : 1 ≤ √θ := by rw [Real.one_le_sqrt]; exact hθ1
      have h1 : 1 / 2 * Real.log θ ≤ √θ := by
        have h2 := Real.log_le_sub_one_of_pos hsθ
        rw [Real.log_sqrt hθ.le] at h2
        linarith
      have h3 : √c ≤ √θ * √A := by
        rw [← Real.sqrt_mul hθ.le]
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_iff₀ hA] at h; exact h
      have h4 : √θ ≤ (√c)⁻¹ * √A * θ := by
        have h5 : 1 ≤ (√c)⁻¹ * (√θ * √A) := by
          rw [inv_mul_eq_div, one_le_div hsc]; exact h3
        calc √θ ≤ √θ * ((√c)⁻¹ * (√θ * √A)) := le_mul_of_one_le_right hsθ.le h5
          _ = (√c)⁻¹ * √A * (√θ * √θ) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hθ.le]
      have h6 : 1 + Real.log (q / pb) ≤ X + (C₂ + 1) * √θ := by
        have : C₂ ≤ C₂ * √θ := le_mul_of_one_le_right (by linarith) hs1
        linarith
      have h7 : ρ * ((C₂ + 1) * √θ) ≤ C₆ * √A * e := by
        calc ρ * ((C₂ + 1) * √θ) ≤ ρ * ((C₂ + 1) * ((√c)⁻¹ * √A * θ)) := by gcongr
          _ = (C₂ + 1) * (√c)⁻¹ * √A * (ρ * θ) := by ring
          _ ≤ (C₂ + 1) * (√c)⁻¹ * √A * (Ch * e) := mul_le_mul_of_nonneg_left (hhot hθΘ) (by positivity)
          _ = _ := by rw [hC₆]; ring
      have h8 : A ^ (-(2 / 25) : ℝ) * D ≤ (C₂ + 6) * A ^ (-(17 / 25) : ℝ) * D := by
        rw [hpow]
        calc A ^ (-(2 / 25) : ℝ) * D ≤ ((C₂ + 6) * A ^ (-(3 / 5) : ℝ)) * (A ^ (-(2 / 25) : ℝ) * D) :=
              le_mul_of_one_le_left hAD (by nlinarith)
          _ = _ := by ring
      calc ρ * (1 + Real.log (q / pb)) ≤ ρ * (X + (C₂ + 1) * √θ) := by gcongr
        _ = ρ * X + ρ * ((C₂ + 1) * √θ) := by ring
        _ ≤ _ := by linarith
    · -- the gas is not hot
      have hXA : √A ≤ X := by
        by_contra! hlt
        have h1 : √A * √θ ≤ pm / (6 * Cq) := by
          rw [← Real.sqrt_mul hA.le]
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [lt_div_iff₀ hA] at h
          have := min_le_right 1 ((pm / (6 * Cq)) ^ 2)
          linarith
        have h2 : q / pb ≤ 1 / 3 := by
          calc q / pb ≤ 2 * Cq / pm * (X * √θ) := hqp
            _ ≤ 2 * Cq / pm * (√A * √θ) := by gcongr
            _ ≤ 2 * Cq / pm * (pm / (6 * Cq)) := by gcongr
            _ = 1 / 3 := by field_simp; norm_num
        have h3 := Real.log_le_log (by positivity) h2
        have h4 : 1 < Real.log 3 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
        rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv] at h3
        linarith
      have h10 : 1 ≤ A ^ (-(1 / 10) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hA hA1 (by norm_num)
      have h1 : Real.log θ ≤ 10 * A ^ (-(1 / 10) : ℝ) := by
        have h2 : θ ≤ A⁻¹ := by
          refine h.le.trans ?_
          rw [div_eq_mul_inv]
          exact mul_le_of_le_one_left (by positivity) hc1
        have h3 := Real.log_le_log hθ h2
        have h4 := Real.log_le_rpow_div (inv_pos.mpr hA).le (by norm_num : (0 : ℝ) < 1 / 10)
        rw [Real.inv_rpow hA.le, ← Real.rpow_neg hA.le] at h4
        linarith
      have h5 : 1 + Real.log (q / pb) ≤ X + (C₂ + 5) * A ^ (-(1 / 10) : ℝ) := by
        have : C₂ ≤ C₂ * A ^ (-(1 / 10) : ℝ) := le_mul_of_one_le_right (by linarith) h10
        linarith
      have h6 : ρ ≤ ρ * X * A ^ (-(1 / 2) : ℝ) := by
        have h7 : 1 ≤ X * A ^ (-(1 / 2) : ℝ) := by
          rw [Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, one_le_div hsA]; exact hXA
        calc ρ ≤ ρ * (X * A ^ (-(1 / 2) : ℝ)) := le_mul_of_one_le_right hρ.le h7
          _ = _ := by ring
      have h8 : A ^ (-(1 / 2) : ℝ) * A ^ (-(1 / 10) : ℝ) = A ^ (-(3 / 5) : ℝ) := by
        rw [← Real.rpow_add hA]; norm_num
      have h9 : 0 ≤ C₆ * √A * e := by positivity
      calc ρ * (1 + Real.log (q / pb)) ≤ ρ * (X + (C₂ + 5) * A ^ (-(1 / 10) : ℝ)) := by gcongr
        _ = ρ * X + (C₂ + 5) * A ^ (-(1 / 10) : ℝ) * ρ := by ring
        _ ≤ ρ * X + (C₂ + 5) * A ^ (-(1 / 10) : ℝ) * (ρ * X * A ^ (-(1 / 2) : ℝ)) := by gcongr
        _ = ρ * X + (C₂ + 5) * (A ^ (-(1 / 2) : ℝ) * A ^ (-(1 / 10) : ℝ)) * (ρ * X) := by ring
        _ = ρ * X * (1 + (C₂ + 5) * A ^ (-(3 / 5) : ℝ)) := by rw [h8]; ring
        _ ≤ ρ * X * ((C₂ + 6) * A ^ (-(3 / 5) : ℝ)) := by gcongr; linarith
        _ ≤ (A ^ (-(2 / 25) : ℝ) * D) * ((C₂ + 6) * A ^ (-(3 / 5) : ℝ)) := by gcongr
        _ = (C₂ + 6) * A ^ (-(17 / 25) : ℝ) * D := by rw [hpow]; ring
        _ ≤ _ := by linarith
  have hρL : 0 ≤ ρ * (1 + Real.log (q / pb)) := by positivity
  have p1 : A * A ^ (-(17 / 25) : ℝ) = A ^ (7 / 100 : ℝ) * A ^ (1 / 4 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one A]
    rw [← Real.rpow_add hA, ← Real.rpow_add hA]; norm_num
  have p2 : A * √A = A ^ (3 / 2 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one A]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hA]; norm_num
  calc a * (ρ * pb * (1 + Real.log (q / pb))) = a * pb * (ρ * (1 + Real.log (q / pb))) := by ring
    _ ≤ C₁ * A * pM * ((C₂ + 6) * A ^ (-(17 / 25) : ℝ) * D + C₆ * √A * e) := by gcongr
    _ = C₁ * pM * (C₂ + 6) * (A * A ^ (-(17 / 25) : ℝ)) * D + C₁ * pM * C₆ * (A * √A) * e := by ring
    _ = C₁ * pM * (C₂ + 6) * A ^ (7 / 100 : ℝ) * (A ^ (1 / 4 : ℝ) * D) + C₁ * pM * C₆ * A ^ (3 / 2 : ℝ) * e := by
        rw [p1, p2]; ring
    _ ≤ 1 * (A ^ (1 / 4 : ℝ) * D) + (1 + C₁ * pM * C₆) * A ^ (3 / 2 : ℝ) * e := by
        have h1 : C₁ * pM * (C₂ + 6) * A ^ (7 / 100 : ℝ) ≤ 1 := by
          refine le_trans ?_ hA5
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hC₅]; linarith
        gcongr
        linarith
    _ = _ := by ring

end GasFollowsEuler.PressAux
