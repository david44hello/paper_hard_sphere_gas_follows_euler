-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoNear

public import GasFollowsEuler.Steps.TwoTail

public import GasFollowsEuler.Steps.TwoPressAux

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Tactic

@[expose] public section

/-!
# The entropy and the pressure of a normal function near a Maxwellian

The comparison in the proof of Lemma 10.1 (ii), in the units of the bulk.
-/

namespace GasFollowsEuler.PressAux

open MeasureTheory Set Filter BoltzmannRelaxation GasFollowsEuler.ErrDenseAux

open scoped ENNReal Topology RealInnerProductSpace

/-! ### Tails -/

/-- A function that decays like `⟨v⟩^{-(N+4)}` outside of the ball with the radius `R`. -/
lemma tail_int : ∃ J ≥ (1 : ℝ), ∀ N : ℕ, ∀ F : Vec3 → ℝ, Measurable F → ∀ K ≥ (0 : ℝ), ∀ R ≥ (1 : ℝ),
    (∀ v ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, |F v| ≤ K * (ang v ^ (N + 4))⁻¹) →
      IntegrableOn F (Metric.closedBall (0 : Vec3) R)ᶜ ∧
        |∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, F v| ≤ K * J * (R ^ N)⁻¹ := by
  have hi : Integrable fun v : Vec3 => ang v ^ (-(4 : ℝ)) := integrable_ang_rpow_neg (by norm_num)
  have hI0 : 0 ≤ ∫ v : Vec3, ang v ^ (-(4 : ℝ)) := integral_nonneg fun v => ang_rpow_nonneg v _
  refine ⟨1 + ∫ v : Vec3, ang v ^ (-(4 : ℝ)), by linarith, fun N F hF K hK R hR h => ?_⟩
  have hR0 : 0 < R := by linarith
  have hTm : MeasurableSet (Metric.closedBall (0 : Vec3) R)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have hb : ∀ v ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, |F v| ≤ K * (R ^ N)⁻¹ * ang v ^ (-(4 : ℝ)) := by
    intro v hv
    refine (h v hv).trans ?_
    have h1 : R ≤ ang v := by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
      exact hv.le.trans (norm_le_ang v)
    have ha := ang_pos v
    have h2 : ang v ^ (-(4 : ℝ)) = (ang v ^ 4)⁻¹ := by
      rw [Real.rpow_neg ha.le]; norm_cast
    rw [h2, pow_add, mul_inv, mul_assoc]
    gcongr
  have hi' := (hi.const_mul (K * (R ^ N)⁻¹)).integrableOn (s := (Metric.closedBall (0 : Vec3) R)ᶜ)
  refine ⟨hi'.mono' hF.aestronglyMeasurable ((ae_restrict_iff' hTm).mpr (ae_of_all _ hb)), ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi' ((ae_restrict_iff' hTm).mpr (ae_of_all _ hb))).trans ?_
  refine (setIntegral_le_integral (hi.const_mul _) (ae_of_all _ fun v => ?_)).trans ?_
  · exact mul_nonneg (by positivity) (ang_rpow_nonneg v _)
  · rw [integral_const_mul]
    have h0 : 0 ≤ K * (R ^ N)⁻¹ := by positivity
    nlinarith

/-- The part of a Maxwellian outside of a ball. -/
lemma maxw_tail {P : ℝ} (hP : 1 ≤ P) (N : ℕ) : ∃ K ≥ (1 : ℝ), ∀ (a : ℝ) (U : Vec3) (θ : ℝ), ParBox P a U θ →
    ∀ R ≥ (1 : ℝ), ∀ φ : Vec3 → ℝ, Measurable φ → ∀ c ≥ (0 : ℝ), (∀ v, |φ v| ≤ c * ang v ^ 4) →
      |∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, φ v * maxwellian a U θ v| ≤ c * (K * (R ^ N)⁻¹) := by
  obtain ⟨J, hJ, HJ⟩ := tail_int
  obtain ⟨K, hK, hb⟩ := maxwellian_le_ang hP (q := (N + 8 : ℕ)) (by positivity)
  refine ⟨K * J, by nlinarith, fun a U θ hbox R hR φ hφ c hc h => ?_⟩
  have hP0 : 0 < P⁻¹ := inv_pos.mpr (by linarith)
  have hpos := maxwellian_pos (hP0.trans_le hbox.ρ_ge) (hP0.trans_le hbox.θ_ge) U
  have h1 := (HJ N (fun v => φ v * maxwellian a U θ v) (hφ.mul (measurable_maxwellian a U θ)) (c * K) (by positivity)
    R hR (fun v _ => ?_)).2
  · calc _ ≤ _ := h1
      _ = _ := by ring
  · have h2 := hb a U θ hbox v
    rw [Real.rpow_neg (ang_pos v).le, Real.rpow_natCast] at h2
    have ha := ang_pos v
    rw [abs_mul, abs_of_pos (hpos v)]
    calc |φ v| * maxwellian a U θ v ≤ (c * ang v ^ 4) * (K * (ang v ^ (N + 8))⁻¹) := by
          have := (hpos v).le
          gcongr
          exact h v
      _ = _ := by
          rw [show N + 8 = (N + 4) + 4 by ring, pow_add (ang v) (N + 4) 4]
          field_simp

/-- The part of `e^{-|v|}` outside of a ball. -/
lemma exp_tail (N : ℕ) : ∃ K ≥ (1 : ℝ), ∀ R ≥ (1 : ℝ),
    IntegrableOn (fun v : Vec3 => Real.exp (-‖v‖)) (Metric.closedBall (0 : Vec3) R)ᶜ ∧
      (∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, Real.exp (-‖v‖)) ≤ K * (R ^ N)⁻¹ := by
  obtain ⟨J, hJ, HJ⟩ := tail_int
  set c : ℝ := 2 ^ (N + 4) * ((N + 4).factorial : ℝ) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨1 + c * J, by nlinarith, fun R hR => ?_⟩
  obtain ⟨h1, h2⟩ := HJ N (fun v : Vec3 => Real.exp (-‖v‖)) (by fun_prop) c hc0.le R hR (fun v hv => by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
    have hv1 : 1 ≤ ‖v‖ := hR.trans hv.le
    have h3 : ang v ≤ 2 * ‖v‖ := by
      have h4 := ang_sq v
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [h4]; nlinarith
    have h5 := Real.pow_div_factorial_le_exp ‖v‖ (norm_nonneg v) (N + 4)
    have h6 : (0 : ℝ) < ((N + 4).factorial : ℝ) := by positivity
    rw [div_le_iff₀ h6] at h5
    have ha := ang_pos v
    rw [abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    calc ang v ^ (N + 4) ≤ (2 * ‖v‖) ^ (N + 4) := by gcongr
      _ = 2 ^ (N + 4) * ‖v‖ ^ (N + 4) := by rw [mul_pow]
      _ ≤ 2 ^ (N + 4) * (Real.exp ‖v‖ * ((N + 4).factorial : ℝ)) := by gcongr
      _ = _ := by rw [hc]; ring)
  refine ⟨h1, (le_abs_self _).trans (h2.trans ?_)⟩
  have : 0 ≤ (R ^ N)⁻¹ := by positivity
  linarith

/-! ### The moments on the ball -/

/-- The integrals of `(g - M) (α + β |v - U|²)` over the ball vanish. -/
lemma same_sq {R : ℝ} {g M : Vec3 → ℝ} (hg : VelFin g) (hM : VelFin M) (h : SameMoments R g M) (U : Vec3) :
    (∫ v in Metric.closedBall (0 : Vec3) R, ‖v - U‖ ^ 2 * g v) =
      ∫ v in Metric.closedBall (0 : Vec3) R, ‖v - U‖ ^ 2 * M v := by
  obtain ⟨h0, h1, h2⟩ := h
  have i0 := (hg.integrable.sub hM.integrable).integrableOn (s := Metric.closedBall (0 : Vec3) R)
  have i1 : IntegrableOn (fun v : Vec3 => (g v - M v) • v) (Metric.closedBall (0 : Vec3) R) := by
    refine ((vf_smul hg).sub (vf_smul hM)).integrableOn.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply, sub_smul]
  have i2 : IntegrableOn (fun v : Vec3 => (g v - M v) * ‖v‖ ^ 2) (Metric.closedBall (0 : Vec3) R) := by
    have j1 := vf_sub_sq hg 0
    have j2 := vf_sub_sq hM 0
    refine (j1.sub j2).integrableOn.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply, sub_zero]; ring
  have j1 : IntegrableOn (fun v : Vec3 => ⟪U, (g v - M v) • v⟫) (Metric.closedBall (0 : Vec3) R) := i1.const_inner _
  have e1 : (∫ v in Metric.closedBall (0 : Vec3) R, ⟪U, (g v - M v) • v⟫) = 0 := by
    rw [integral_inner i1, h1, inner_zero_right]
  rw [← sub_eq_zero, ← integral_sub (vf_sub_sq hg U).integrableOn (vf_sub_sq hM U).integrableOn]
  have hpt : (fun v : Vec3 => ‖v - U‖ ^ 2 * g v - ‖v - U‖ ^ 2 * M v) = fun v : Vec3 =>
      ((g v - M v) * ‖v‖ ^ 2 - 2 * ⟪U, (g v - M v) • v⟫) + ‖U‖ ^ 2 * (g v - M v) := by
    ext v
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]
    ring
  rw [hpt]
  refine (integral_add (i2.sub (j1.const_mul 2)) (i0.const_mul _)).trans ?_
  have e2 : (∫ v in Metric.closedBall (0 : Vec3) R, ((g v - M v) * ‖v‖ ^ 2 - 2 * ⟪U, (g v - M v) • v⟫)) = 0 := by
    refine (integral_sub i2 (j1.const_mul 2)).trans ?_
    rw [integral_const_mul, e1, h2]; ring
  have e3 : (∫ v in Metric.closedBall (0 : Vec3) R, ‖U‖ ^ 2 * (g v - M v)) = 0 := by
    rw [integral_const_mul, h0, mul_zero]
  calc _ = _ := congrArg₂ (· + ·) e2 e3
    _ = 0 := add_zero _

lemma coord_int {g : Vec3 → ℝ} (hg : VelFin g) : Integrable fun v : Vec3 => v 0 * g v :=
  vf_poly hg (by fun_prop) (c := 1) fun v => by
    rw [one_mul]
    exact (abs_apply_le_ang v 0).trans (le_self_pow₀ (one_le_ang v) (by norm_num))

lemma same_coord {R : ℝ} {g M : Vec3 → ℝ} (hg : VelFin g) (hM : VelFin M) (h : SameMoments R g M) :
    (∫ v in Metric.closedBall (0 : Vec3) R, v 0 * g v) = ∫ v in Metric.closedBall (0 : Vec3) R, v 0 * M v := by
  obtain ⟨-, h1, -⟩ := h
  have i1 : IntegrableOn (fun v : Vec3 => (g v - M v) • v) (Metric.closedBall (0 : Vec3) R) := by
    refine ((vf_smul hg).sub (vf_smul hM)).integrableOn.congr (ae_of_all _ fun v => ?_)
    simp only [Pi.sub_apply, sub_smul]
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm i1
  rw [h1, map_zero] at hproj
  rw [← sub_eq_zero, ← integral_sub (coord_int hg).integrableOn (coord_int hM).integrableOn, ← hproj]
  congr 1; ext v
  simp [EuclideanSpace.proj]
  ring

lemma same_mass {R : ℝ} {g M : Vec3 → ℝ} (hg : VelFin g) (hM : VelFin M) (h : SameMoments R g M) :
    (∫ v in Metric.closedBall (0 : Vec3) R, g v) = ∫ v in Metric.closedBall (0 : Vec3) R, M v := by
  rw [← sub_eq_zero, ← integral_sub hg.integrable.integrableOn hM.integrable.integrableOn]
  exact h.1

/-! ### The comparison -/

/-- The parameters near `M^♮` are in a box. -/
lemma nat_box : ∃ P ≥ (1 : ℝ), ∃ η > (0 : ℝ), η ≤ 1 / 2 ∧ ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η → ParBox P a U θ := by
  have hn := natTemp_pos
  set P : ℝ := max 2 (max (2 / natTemp) (2 * natTemp)) with hP
  have h2 : 2 ≤ P := le_max_left _ _
  have h3 : 2 / natTemp ≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : 2 * natTemp ≤ P := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P, by linarith, min (1 / 2) (natTemp / 2), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun a U θ h => ?_⟩
  have h5 := h.trans (min_le_left _ _)
  have h6 := h.trans (min_le_right _ _)
  unfold natDist at h5 h6
  have a1 := abs_nonneg (a - 1)
  have a2 := norm_nonneg U
  have a3 := abs_nonneg (θ - natTemp)
  have b1 := abs_le.mp (show |a - 1| ≤ 1 / 2 by linarith)
  have b2 := abs_le.mp (show |θ - natTemp| ≤ natTemp / 2 by linarith)
  have hP2 : P⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
  refine ⟨by linarith [b1.1], by linarith [b1.2], by linarith, ?_, by linarith [b2.2]⟩
  have h7 : P⁻¹ ≤ (2 / natTemp)⁻¹ := inv_anti₀ (by positivity) h3
  rw [inv_div] at h7
  linarith [b2.1]

/-- The fast particles: the integral of `|v| g` outside of the ball. -/
lemma fast_first : ∃ C ≥ (1 : ℝ), ∀ N : ℕ, ∃ CN ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, IsNormal g → entProd g ≠ ⊤ → ∀ R ≥ (2 : ℝ),
    (∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, ‖v‖ * g v) ≤ C * (entProd g).toReal + CN * (R ^ N)⁻¹ := by
  obtain ⟨C, hC, H⟩ := fast_particles
  refine ⟨2 * C, by linarith, fun N => ?_⟩
  obtain ⟨CN, hCN, HN⟩ := H N
  refine ⟨2 * CN, by linarith, fun g hg htop R hR => ?_⟩
  have hTm : MeasurableSet (Metric.closedBall (0 : Vec3) R)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have hR0 : 0 < R := by linarith
  have h1 := HN g hg R hR
  have h2 : ENNReal.ofReal (∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, ‖v‖ * g v) ≤
      ENNReal.ofReal (2 * C * (entProd g).toReal + 2 * CN * (R ^ N)⁻¹) := by
    rw [ofReal_integral_eq_lintegral_ofReal (tb_norm_int hg.fin).integrableOn
      (ae_of_all _ fun v => mul_nonneg (norm_nonneg v) (hg.nonneg v))]
    calc (∫⁻ v in (Metric.closedBall (0 : Vec3) R)ᶜ, ENNReal.ofReal (‖v‖ * g v))
        ≤ ∫⁻ v in (Metric.closedBall (0 : Vec3) R)ᶜ, ENNReal.ofReal 2 * ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v) := by
          refine setLIntegral_mono' hTm fun v hv => ?_
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : 1 / 2 ≤ Real.log ‖v‖ := by
            have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (hR.trans hv.le)
            linarith [Real.log_two_gt_d9]
          have h4 : 0 ≤ ‖v‖ * g v := mul_nonneg (norm_nonneg v) (hg.nonneg v)
          nlinarith
      _ = ENNReal.ofReal 2 * ∫⁻ v in (Metric.closedBall (0 : Vec3) R)ᶜ, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal 2 * ∫⁻ v in {v : Vec3 | R ≤ ‖v‖}, ENNReal.ofReal (‖v‖ * Real.log ‖v‖ * g v) := by
          gcongr
          intro v hv
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
          exact hv.le
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal C * entProd g + ENNReal.ofReal (CN * (R ^ N)⁻¹)) := by gcongr
      _ = _ := by
          nth_rewrite 1 [← ENNReal.ofReal_toReal htop]
          have h5 := ENNReal.toReal_nonneg (a := entProd g)
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have h5 := ENNReal.toReal_nonneg (a := entProd g)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

/-- The entropy of `g` and of the Maxwellian on the ball. -/
lemma ent_ball {R a θ : ℝ} {U : Vec3} {g : Vec3 → ℝ} (hg : VelFin g) (ha : 0 < a) (hθ : 0 < θ)
    (h : SameMoments R g (maxwellian a U θ)) :
    (Real.log a - 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ)) *
        (∫ v in Metric.closedBall (0 : Vec3) R, maxwellian a U θ v) -
      (2 * θ)⁻¹ * (∫ v in Metric.closedBall (0 : Vec3) R, ‖v - U‖ ^ 2 * maxwellian a U θ v) ≤
        ∫ v in Metric.closedBall (0 : Vec3) R, g v * Real.log (g v) := by
  have hM := tb_maxw_velFin ha hθ U
  have hBm : MeasurableSet (Metric.closedBall (0 : Vec3) R) := Metric.isClosed_closedBall.measurableSet
  have m0 := same_mass hg hM h
  have m2 := same_sq hg hM h U
  set α := Real.log a - 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ) with hα
  have i1 := (hg.integrable.const_mul (α + 1)).integrableOn (s := Metric.closedBall (0 : Vec3) R)
  have i2 := ((vf_sub_sq hg U).const_mul (2 * θ)⁻¹).integrableOn (s := Metric.closedBall (0 : Vec3) R)
  have i3 := hM.integrable.integrableOn (s := Metric.closedBall (0 : Vec3) R)
  have hle := setIntegral_mono_on ((i1.sub i2).sub i3) (vf_log hg).integrableOn hBm (fun v _ => by
    have h1 := relEntropy_integrand_nonneg (hg.nonneg v) (maxwellian_pos ha hθ U v)
    have h2 := rel_maxw ha hθ U v (hg.nonneg v)
    unfold relDensity at h2
    rw [h2, ← hα] at h1
    change (α + 1) * g v - (2 * θ)⁻¹ * (‖v - U‖ ^ 2 * g v) - maxwellian a U θ v ≤ g v * Real.log (g v)
    linarith)
  have e1 := integral_sub (i1.sub i2) i3
  have e2 := integral_sub i1 i2
  simp only [Pi.sub_apply] at hle e1 e2
  rw [e1, e2, integral_const_mul, integral_const_mul, m0, m2] at hle
  linarith

/-- The entropy of the fast particles. -/
lemma ent_out {R : ℝ} {g : Vec3 → ℝ} (hg : VelFin g)
    (he : IntegrableOn (fun v : Vec3 => Real.exp (-‖v‖)) (Metric.closedBall (0 : Vec3) R)ᶜ) :
    -(∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, ‖v‖ * g v) - (∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, Real.exp (-‖v‖)) ≤
      ∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, g v * Real.log (g v) := by
  have i1 := (tb_norm_int hg).integrableOn (s := (Metric.closedBall (0 : Vec3) R)ᶜ)
  rw [← integral_neg]
  refine (integral_sub i1.neg he).symm.le.trans ?_
  refine setIntegral_mono (i1.neg.sub he) (vf_log hg).integrableOn fun v => ?_
  have h0 := hg.nonneg v
  have h1 := relEntropy_integrand_nonneg h0 (Real.exp_pos (-‖v‖))
  have h2 : g v * Real.log (g v / Real.exp (-‖v‖)) = g v * Real.log (g v) + ‖v‖ * g v := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; ring
    · rw [Real.log_div h.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  rw [h2] at h1
  change -(‖v‖ * g v) - Real.exp (-‖v‖) ≤ g v * Real.log (g v)
  linarith

lemma ang_pow_mono (v : Vec3) {i j : ℕ} (h : i ≤ j) : ang v ^ i ≤ ang v ^ j := pow_le_pow_right₀ (one_le_ang v) h

lemma fin_press {I1 E2 T2 X J a θ P K0 t1 t2 Z KE : ℝ} (h1 : I1 + X ≤ J) (h6 : -(8 * K0 * (t1 + t2)) ≤ X)
    (hs : E2 + T2 = 3 * a * θ) (h5 : T2 ≤ 4 * t2) (h4 : θ - P * (t1 + t2) ≤ a * θ)
    (h7 : (8 * K0 + P + 2) * (t1 + t2) + KE ≤ Z) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (hK : 0 ≤ KE) :
    I1 - 1 / 3 * E2 + θ - Z ≤ J := by
  have e : (8 * K0 + P + 2) * (t1 + t2) = 8 * K0 * (t1 + t2) + P * (t1 + t2) + 2 * (t1 + t2) := by ring
  rw [e] at h7
  have e2 : 3 * a * θ = 3 * (a * θ) := by ring
  rw [e2] at hs
  linarith

lemma fin_stress {Cn x y E s CNn Ke : ℝ} (hCn : 1 ≤ Cn) (hx : 0 ≤ x) (hy : 0 ≤ y) (hE : 0 ≤ E) (hs : 0 ≤ s) (hN : 0 ≤ CNn)
    (hK : 0 ≤ Ke) : Cn * s + CNn * E ≤ (Cn + x) * (s + (CNn + y + Ke) * E) := by
  have h1 : (CNn + y + Ke) * E ≤ (Cn + x) * ((CNn + y + Ke) * E) := le_mul_of_one_le_left (by positivity) (by linarith)
  have h2 : 0 ≤ x * s := by positivity
  have h3 : 0 ≤ (y + Ke) * E := by positivity
  linarith

lemma fin_num {Cn c Cf q E D CNn Ke l : ℝ} (hCn : 1 ≤ Cn) (hx : 0 ≤ c * Cf) (hy : 0 ≤ c * q) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hN : 0 ≤ CNn) (hK : 0 ≤ Ke) (h : l ≤ c * (Cf * D + q * E)) :
    l + Ke * E ≤ (Cn + c * Cf) * (D + (CNn + c * q + Ke) * E) := by
  have h1 : (CNn + c * q + Ke) * E ≤ (Cn + c * Cf) * ((CNn + c * q + Ke) * E) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have h2 : 0 ≤ Cn * D := mul_nonneg (by linarith) hD
  have h3 : 0 ≤ CNn * E := by positivity
  linarith

set_option maxHeartbeats 1600000 in
/-- **The comparison in the units of the bulk.** -/
lemma little_core (H : CitedInputs) :
    ∃ η > (0 : ℝ), ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (1 : ℝ), ∀ N : ℕ, ∃ CN ≥ (1 : ℝ), ∀ R ≥ R₀, ∀ g : Vec3 → ℝ, IsNormal g →
      entProd g ≤ ENNReal.ofReal (R ^ 16)⁻¹ → ∀ (a : ℝ) (U : Vec3) (θ : ℝ), natDist a U θ ≤ η →
        SameMoments R g (maxwellian a U θ) → 0 < θ ∧
          -(∫ v, g v * Real.log (g v)) ≤ 3 / 2 * Real.log (2 * Real.pi) + 3 / 2 + 3 / 2 * Real.log θ +
            C * ((entProd g).toReal + CN * (R ^ N)⁻¹) ∧
          (∫ v in Metric.closedBall (0 : Vec3) R, ((v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3) * g v) + θ -
            C * ((entProd g).toReal + CN * (R ^ N)⁻¹) ≤ ∫ v, (v 0 - velU g) ^ 2 * g v ∧
          |∫ v in Metric.closedBall (0 : Vec3) R, ((v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3) * g v| ≤
            C * (√(entProd g).toReal + CN * (R ^ N)⁻¹) := by
  obtain ⟨η₁, hη₁, R₀, hR₀, Cn, hCn, Hn⟩ := near_bounds H
  obtain ⟨P, hP, η₂, hη₂, hη₂', Hbox⟩ := nat_box
  obtain ⟨Cf, hCf, Hf⟩ := fast_first
  obtain ⟨K0, hK0, HK0⟩ := maxw_tail hP 0
  have hP0 : 0 < P := by linarith
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP
  set l2 := |Real.log (2 * Real.pi)| with hl2
  have hl20 : 0 ≤ l2 := abs_nonneg _
  set X0 : ℝ := 3 / 2 * (l2 + Real.log P) + 3 / 2 with hX0
  set cM : ℝ := Real.log P + X0 + 2 * P with hcM
  set c : ℝ := 8 * K0 + P + 2 + (X0 + 2 + cM) with hc
  have hX00 : 0 ≤ X0 := by positivity
  have hcM0 : 0 ≤ cM := by positivity
  have hc0 : 0 < c := by positivity
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, R₀, hR₀, Cn + c * Cf, by nlinarith, fun N => ?_⟩
  obtain ⟨CNn, hCNn, Hn'⟩ := Hn N
  obtain ⟨CNf, hCNf, Hf'⟩ := Hf N
  obtain ⟨Kt, hKt, HKt⟩ := maxw_tail hP N
  obtain ⟨Ke, hKe, HKe⟩ := exp_tail N
  refine ⟨CNn + c * (CNf + Kt) + Ke, by nlinarith [mul_pos hc0 (by linarith : 0 < CNf + Kt)], ?_⟩
  intro R hR g hg hD a U θ hη hS
  have hR2 : 2 ≤ R := le_trans hR₀ hR
  have hR1 : 1 ≤ R := by linarith
  have hbox := Hbox a U θ (hη.trans (min_le_right _ _))
  have hNB := Hn' R hR g hg hD a U θ (hη.trans (min_le_left _ _)) hS
  have hPi : 0 < P⁻¹ := inv_pos.mpr hP0
  have ha : 0 < a := hPi.trans_le hbox.ρ_ge
  have hθ : 0 < θ := hPi.trans_le hbox.θ_ge
  have htop : entProd g ≠ ⊤ := (hD.trans_lt ENNReal.ofReal_lt_top).ne
  have hU1 : ‖U‖ ≤ 1 := by
    have := hη.trans (min_le_right _ _)
    unfold natDist at this
    linarith [abs_nonneg (a - 1), abs_nonneg (θ - natTemp)]
  have hM := tb_maxw_velFin ha hθ U
  have hBm : MeasurableSet (Metric.closedBall (0 : Vec3) R) := Metric.isClosed_closedBall.measurableSet
  set D := (entProd g).toReal with hDd
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  set E := (R ^ N)⁻¹ with hE
  have hE0 : 0 < E := by positivity
  set t1 := ∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, ‖v‖ * g v with ht1
  set t2 := Kt * E with ht2
  have ht1' : t1 ≤ Cf * D + CNf * E := Hf' g hg htop R hR2
  have ht10 : 0 ≤ t1 := integral_nonneg fun v => mul_nonneg (norm_nonneg v) (hg.nonneg v)
  have ht20 : 0 ≤ t2 := by positivity
  have hsplit : ∀ {F : Vec3 → ℝ}, Integrable F → (∫ v in Metric.closedBall (0 : Vec3) R, F v) +
      (∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, F v) = ∫ v, F v := fun hF => integral_add_compl hBm hF
  have hMt : ∀ φ : Vec3 → ℝ, Measurable φ → ∀ c' ≥ (0 : ℝ), (∀ v, |φ v| ≤ c' * ang v ^ 4) →
      |∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, φ v * maxwellian a U θ v| ≤ c' * t2 := HKt a U θ hbox R hR1
  have hout : ∀ v ∈ (Metric.closedBall (0 : Vec3) R)ᶜ, 1 ≤ ‖v‖ := fun v hv => by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv; linarith
  -- the mass
  have f0 : |∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, g v| ≤ t1 := by
    rw [abs_of_nonneg (integral_nonneg hg.nonneg)]
    refine setIntegral_mono_on hg.integrable.integrableOn (tb_norm_int hg.fin).integrableOn hBm.compl fun v hv => ?_
    exact le_mul_of_one_le_left (hg.nonneg v) (hout v hv)
  have f0' : |∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, maxwellian a U θ v| ≤ t2 := by
    have := hMt (fun _ => 1) measurable_const 1 zero_le_one fun v => by
      rw [abs_one, one_mul]; exact one_le_pow₀ (one_le_ang v)
    simpa using this
  have mB := same_mass hg.fin hM hS
  have sg := hsplit hg.integrable
  have sM := hsplit hM.integrable
  rw [integral_maxwellian hθ] at sM
  have hgm : (∫ v, g v) = 1 := hg.mass
  rw [hgm] at sg
  have f1 : |a - 1| ≤ t1 + t2 := by
    have e : a - 1 = (∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, maxwellian a U θ v) -
        ∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, g v := by linarith
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  -- the mean velocity
  have huM : (∫ v : Vec3, v 0 * maxwellian a U θ v) = a * U 0 := by
    have h1 := integral_smul_apply (vf_smul hM) 0
    rw [integral_maxwellian_smul hθ] at h1
    have h2 : (a • U : Vec3) 0 = a * U 0 := by simp
    rw [← h2, h1]
    congr 1; ext v; ring
  have hug : (∫ v : Vec3, v 0 * g v) = velU g := by
    unfold velU massFlux; rw [hg.mass, div_one]
  have hU0 : |U 0| ≤ 1 := by
    have h2 : |U 0| ≤ ‖U‖ := by simpa using PiLp.norm_apply_le U 0
    linarith
  have cB := same_coord hg.fin hM hS
  have sg1 := hsplit (coord_int hg.fin)
  have sM1 := hsplit (coord_int hM)
  rw [hug] at sg1
  rw [huM] at sM1
  have f2 : |U 0 - velU g| ≤ 2 * (t1 + t2) := by
    have g1 : |∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, v 0 * g v| ≤ t1 := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (tb_norm_int hg.fin).integrableOn (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg v)]
      refine mul_le_mul_of_nonneg_right ?_ (hg.nonneg v)
      simpa using PiLp.norm_apply_le v 0
    have g2 : |∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, v 0 * maxwellian a U θ v| ≤ t2 := by
      have := hMt (fun v => v 0) (by fun_prop) 1 zero_le_one fun v => by
        rw [one_mul]
        exact (abs_apply_le_ang v 0).trans (le_self_pow₀ (one_le_ang v) (by norm_num))
      simpa using this
    have e : U 0 - velU g = -((a - 1) * U 0) + ((∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, v 0 * maxwellian a U θ v) -
        ∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, v 0 * g v) := by linarith
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have g3 : |-((a - 1) * U 0)| ≤ t1 + t2 := by
      rw [abs_neg, abs_mul]
      calc |a - 1| * |U 0| ≤ |a - 1| * 1 := by gcongr
        _ ≤ _ := by linarith
    have g4 := abs_sub (∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, v 0 * maxwellian a U θ v)
      (∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, v 0 * g v)
    linarith
  -- the energy
  have eB := same_sq hg.fin hM hS U
  have sM2 := hsplit (vf_sub_sq hM U)
  rw [integral_maxwellian_norm_sub_sq hθ] at sM2
  have hsq4 : ∀ v : Vec3, ‖v - U‖ ^ 2 ≤ 4 * ang v ^ 4 := fun v => by
    refine (sub_sq_le U v).trans ?_
    have h1 : (1 + ‖U‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg U]
    have h2 := ang_pow_mono v (show 2 ≤ 4 by norm_num)
    have h3 := sq_nonneg (ang v)
    gcongr
  have f3 : |∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, ‖v - U‖ ^ 2 * maxwellian a U θ v| ≤ 4 * t2 :=
    hMt (fun v => ‖v - U‖ ^ 2) (by fun_prop) 4 (by norm_num) fun v => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hsq4 v
  -- the momentum on the ball
  have hcU : ∀ v : Vec3, |v 0 - U 0| ≤ 2 * ang v := fun v => by
    have h1 := abs_sub (v 0) (U 0)
    have h2 := abs_apply_le_ang v 0
    have h3 := one_le_ang v
    linarith
  have iU : ∀ {k : Vec3 → ℝ}, VelFin k → Integrable fun v => (v 0 - U 0) * k v := fun hk =>
    vf_poly hk (by fun_prop) (c := 2) fun v => (hcU v).trans (by
      have := ang_pow_mono v (show 1 ≤ 2 by norm_num)
      rw [pow_one] at this
      linarith)
  have eU : ∀ {k : Vec3 → ℝ}, VelFin k → (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * k v) =
      (∫ v in Metric.closedBall (0 : Vec3) R, v 0 * k v) - U 0 * ∫ v in Metric.closedBall (0 : Vec3) R, k v := by
    intro k hk
    rw [← integral_const_mul, ← integral_sub (coord_int hk).integrableOn (hk.integrable.const_mul _).integrableOn]
    congr 1; ext v; ring
  have f4 : |∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * g v| ≤ 2 * K0 := by
    rw [eU hg.fin, cB, mB, ← eU hM]
    have h1 := hsplit (iU hM)
    have h2 : (∫ v : Vec3, (v 0 - U 0) * maxwellian a U θ v) = 0 := by
      have h3 : (fun v : Vec3 => (v 0 - U 0) * maxwellian a U θ v) = fun v =>
          v 0 * maxwellian a U θ v - U 0 * maxwellian a U θ v := by ext v; ring
      rw [h3, integral_sub (coord_int hM) (hM.integrable.const_mul _), integral_const_mul, huM, integral_maxwellian hθ]
      ring
    have h3 := HK0 a U θ hbox R hR1 (fun v => v 0 - U 0) (by fun_prop) 2 (by norm_num) fun v => (hcU v).trans (by
      have := ang_pow_mono v (show 1 ≤ 4 by norm_num)
      rw [pow_one] at this
      linarith)
    rw [pow_zero, inv_one, mul_one] at h3
    have h4 : (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * maxwellian a U θ v) =
        -∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, (v 0 - U 0) * maxwellian a U θ v := by linarith
    rw [h4, abs_neg]; exact h3
  -- the final numbers
  have hfin : ∀ c' ≤ c, 0 ≤ c' → c' * (t1 + t2) + Ke * E ≤ (Cn + c * Cf) * (D + (CNn + c * (CNf + Kt) + Ke) * E) := by
    intro c' hc' hc'0
    have h1 : c' * (t1 + t2) ≤ c * (Cf * D + (CNf + Kt) * E) := by
      have : t1 + t2 ≤ Cf * D + (CNf + Kt) * E := by rw [ht2]; linarith
      gcongr
    exact fin_num hCn (by positivity) (by positivity) hE0.le hD0 (by linarith) (by linarith) h1
  have hKeE : 0 ≤ Ke * E := by positivity
  refine ⟨hθ, ?_, ?_, ?_⟩
  · -- the entropy
    obtain ⟨ie, he⟩ := HKe R hR1
    have b1 := ent_ball hg.fin ha hθ hS
    have b2 := ent_out hg.fin ie
    have b3 := hsplit (vf_log hg.fin)
    set α := Real.log a - 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ) with hα
    set mM := ∫ v in Metric.closedBall (0 : Vec3) R, maxwellian a U θ v with hmM
    set eM := ∫ v in Metric.closedBall (0 : Vec3) R, ‖v - U‖ ^ 2 * maxwellian a U θ v with heM
    have hlt : |Real.log θ| ≤ Real.log P := by
      rw [abs_le]
      refine ⟨?_, Real.log_le_log hθ hbox.θ_le⟩
      have := Real.log_le_log hPi hbox.θ_ge
      rw [Real.log_inv] at this; exact this
    have hla : |Real.log a| ≤ Real.log P := by
      rw [abs_le]
      refine ⟨?_, Real.log_le_log ha hbox.ρ_le⟩
      have := Real.log_le_log hPi hbox.ρ_ge
      rw [Real.log_inv] at this; exact this
    have hαb : |α| ≤ Real.log P + X0 := by
      have h1 := abs_sub (Real.log a) (3 / 2 * (Real.log (2 * Real.pi) + Real.log θ))
      have h2 := abs_add_le (Real.log (2 * Real.pi)) (Real.log θ)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h1
      rw [hX0]; linarith
    have hθi : (2 * θ)⁻¹ ≤ P / 2 := by
      have h1 : θ⁻¹ ≤ P := inv_le_of_inv_le₀ hP0 hbox.θ_ge
      rw [mul_inv]; linarith
    have hθi0 : 0 < (2 * θ)⁻¹ := by positivity
    -- compare with the whole integrals
    have c1 : |α * (a - mM)| ≤ (Real.log P + X0) * t2 := by
      have : a - mM = ∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, maxwellian a U θ v := by linarith
      rw [this, abs_mul]
      gcongr
    have c2 : (2 * θ)⁻¹ * eM ≤ 3 / 2 * a := by
      have h1 : eM ≤ 3 * a * θ := by
        have : 0 ≤ ∫ v in (Metric.closedBall (0 : Vec3) R)ᶜ, ‖v - U‖ ^ 2 * maxwellian a U θ v :=
          integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hM.nonneg v)
        linarith
      calc (2 * θ)⁻¹ * eM ≤ (2 * θ)⁻¹ * (3 * a * θ) := by gcongr
        _ = _ := by field_simp
    have c3 := (abs_le.mp c1).2
    have c4 : -(∫ v, g v * Real.log (g v)) ≤ -(α * a) + 3 / 2 * a + (Real.log P + X0) * t2 + t1 + Ke * E := by
      have : α * (a - mM) = α * a - α * mM := by ring
      linarith
    have c5 : -(a * Real.log a) ≤ |a - 1| := by
      have h1 := Real.one_sub_inv_le_log_of_pos ha
      have h2 := mul_le_mul_of_nonneg_left h1 ha.le
      have h3 : a * (1 - a⁻¹) = a - 1 := by field_simp
      have h4 := neg_abs_le (a - 1)
      linarith
    set Y := 3 / 2 * (Real.log (2 * Real.pi) + Real.log θ) + 3 / 2 with hY
    have hYb : |Y| ≤ X0 := by
      have h1 := abs_add_le (3 / 2 * (Real.log (2 * Real.pi) + Real.log θ)) (3 / 2)
      have h2 := abs_add_le (Real.log (2 * Real.pi)) (Real.log θ)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h1
      rw [hX0]; linarith
    have c6 : a * Y ≤ Y + X0 * (t1 + t2) := by
      have h1 : (a - 1) * Y ≤ |a - 1| * |Y| := by rw [← abs_mul]; exact le_abs_self _
      have h2 : |a - 1| * |Y| ≤ (t1 + t2) * X0 := by gcongr
      nlinarith
    have c7 : -(α * a) + 3 / 2 * a = -(a * Real.log a) + a * Y := by rw [hα, hY]; ring
    have c8 : (Real.log P + X0) * t2 + t1 + |a - 1| + X0 * (t1 + t2) ≤ (X0 + 2 + cM) * (t1 + t2) := by
      have h1 : 0 ≤ (Real.log P + X0) * t1 := by positivity
      have h2 : 0 ≤ 2 * P * (t1 + t2) := by positivity
      rw [hcM]; nlinarith
    have c9 := hfin (X0 + 2 + cM) (by rw [hc]; linarith) (by positivity)
    rw [hY] at c6 c7
    linarith
  · -- the pressure
    set u := velU g with hu
    set d := U 0 - u with hd
    have i1 : Integrable fun v : Vec3 => (v 0 - U 0) ^ 2 * g v := vf_poly hg.fin (by fun_prop) (c := 4) fun v => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      calc |v 0 - U 0| ^ 2 ≤ (2 * ang v) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hcU v) 2
        _ = _ := by ring
    have i2 : Integrable fun v : Vec3 => (v 0 - u) ^ 2 * g v := by
      refine ((i1.add ((iU hg.fin).const_mul (2 * d))).add (hg.integrable.const_mul (d ^ 2))).congr (ae_of_all _ fun v => ?_)
      simp only [Pi.add_apply]; rw [hd]; ring
    have i3 := (vf_sub_sq hg.fin U).const_mul (1 / 3 : ℝ)
    have h1 : (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) ^ 2 * g v) +
        2 * d * (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * g v) ≤ ∫ v, (v 0 - u) ^ 2 * g v := by
      rw [← integral_const_mul, ← integral_add i1.integrableOn ((iU hg.fin).const_mul _).integrableOn]
      refine (setIntegral_mono (i1.add ((iU hg.fin).const_mul (2 * d))).integrableOn i2.integrableOn fun v => ?_).trans
        (setIntegral_le_integral i2 (ae_of_all _ fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v)))
      have : 0 ≤ d ^ 2 * g v := mul_nonneg (sq_nonneg _) (hg.nonneg v)
      have e : (v 0 - u) ^ 2 * g v = (v 0 - U 0) ^ 2 * g v + 2 * d * ((v 0 - U 0) * g v) + d ^ 2 * g v := by
        rw [hd]; ring
      change (v 0 - U 0) ^ 2 * g v + 2 * d * ((v 0 - U 0) * g v) ≤ (v 0 - u) ^ 2 * g v
      rw [e]; linarith
    have h2 : (∫ v in Metric.closedBall (0 : Vec3) R, ((v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3) * g v) =
        (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) ^ 2 * g v) -
          1 / 3 * ∫ v in Metric.closedBall (0 : Vec3) R, ‖v - U‖ ^ 2 * g v := by
      rw [← integral_const_mul, ← integral_sub i1.integrableOn i3.integrableOn]
      congr 1; ext v; ring
    have h3 : |2 * d * (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * g v)| ≤ 8 * K0 * (t1 + t2) := by
      rw [abs_mul, abs_mul, abs_two]
      calc 2 * |d| * |∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * g v| ≤ 2 * (2 * (t1 + t2)) * (2 * K0) := by gcongr
        _ = _ := by ring
    have h4 : θ - P * (t1 + t2) ≤ a * θ := by
      have h5 : -((t1 + t2) * P) ≤ (a - 1) * θ := by
        have h6 : |(a - 1) * θ| ≤ (t1 + t2) * P := by
          rw [abs_mul, abs_of_pos hθ]
          have := hbox.θ_le
          gcongr
        exact (abs_le.mp h6).1
      nlinarith
    have h5 := (abs_le.mp f3).2
    have h6 := (abs_le.mp h3).1
    have h7 := hfin (8 * K0 + P + 2) (by rw [hc]; linarith) (by positivity)
    rw [h2, eB]
    exact fin_press h1 h6 sM2 h5 h4 h7 ht10 ht20 hKeE
  · -- the stress
    have h1 := hNB.linear
    have h2 := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * ‖v - U‖ ^ 2 * g v)
    have h3 := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * (v 1 - U 1) * g v)
    have h4 := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) R, (v 0 - U 0) * (v 2 - U 2) * g v)
    have h5 := fin_stress hCn (by positivity : 0 ≤ c * Cf) (by positivity : 0 ≤ c * (CNf + Kt)) hE0.le (Real.sqrt_nonneg D)
      (by linarith : 0 ≤ CNn) (by linarith : 0 ≤ Ke)
    linarith

end GasFollowsEuler.PressAux
