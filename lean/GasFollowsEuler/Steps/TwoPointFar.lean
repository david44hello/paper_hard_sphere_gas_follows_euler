-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPointMoments

public import GasFollowsEuler.Steps.TwoPointParts

import GasFollowsEuler.Steps.TwoPointMuchAux

import GasFollowsEuler.Steps.TwoPointFarAuxA

import GasFollowsEuler.Steps.TwoPressAuxB

import GasFollowsEuler.Steps.TwoMacroAux

import GasFollowsEuler.Steps.ErrDenseAux

import Mathlib.Tactic

@[expose] public section

/-!
# The pointwise bound, Case 2

Little entropy production, and the gas is not near the wave.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The radius -/

private lemma far_b_pos {c : RefList} (hc : c.Good) : 0 < c.b := by
  unfold RefList.b
  exact div_pos hc.ϖ_pos (by norm_num)

private lemma far_b_le {c : RefList} (hc : c.Good) : c.b ≤ 1 := by
  unfold RefList.b
  linarith [hc.ϖ_le]

private lemma far_choose_N {c : RefList} (hc : c.Good) :
    ∃ N : ℕ, 0 < N ∧ 3 ≤ c.b * (N : ℝ) := by
  have hb := far_b_pos hc
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / c.b)
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN
  refine ⟨N, by exact_mod_cast hn, ?_⟩
  have h := (div_lt_iff₀ hb).mp hN
  linarith

private lemma far_radius_large {c : RefList} (hc : c.Good)
    {T : ℝ} (hT : 2 ≤ T) :
    ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ (ε : ℝ) (R : Ref) (t y : ℝ),
      AdmAt c ε R t y → ε ≤ ε₀ → T ≤ radR c.b ε t := by
  have hb := far_b_pos hc
  have hT0 : 0 < T := by linarith
  let d := T ^ c.b⁻¹
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min 1 d⁻¹, ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩, ?_⟩
  intro ε R t y hR hε
  have hi : d ≤ ε⁻¹ := by
    have h := one_div_le_one_div_of_le hR.ε_pos (hε.trans (min_le_right _ _))
    simpa only [one_div, inv_inv] using h
  calc
    T = d ^ c.b := by
      unfold d
      rw [← Real.rpow_mul hT0.le, inv_mul_cancel₀ hb.ne', Real.rpow_one]
    _ ≤ radR c.b ε t := by
      unfold radR
      exact Real.rpow_le_rpow hd.le (hi.trans (le_add_of_nonneg_right hR.t_nonneg)) hb.le

private lemma far_radius_tail {c : RefList} (hc : c.Good)
    {N : ℕ} (hN : 3 ≤ c.b * (N : ℝ))
    {ε : ℝ} {R : Ref} {t y : ℝ} (hR : AdmAt c ε R t y) :
    (radR c.b ε t ^ N)⁻¹ ≤ slopeA ε t ^ 3 := by
  have hA := slopeA_pos hR.ε_pos t
  have hA1 := (slopeA_le hR.ε_pos t).trans hR.ε_le
  have hr := (radR_bounds (far_b_pos hc) (far_b_le hc)
    ⟨hR.ε_pos, hR.ε_le⟩ hR.t_nonneg).1
  have hp : 0 < slopeA ε t ^ (-c.b) := by positivity
  calc
    (radR c.b ε t ^ N)⁻¹ ≤ ((slopeA ε t ^ (-c.b)) ^ N)⁻¹ := by
      simpa only [one_div] using
        one_div_le_one_div_of_le (pow_pos hp N) (pow_le_pow_left₀ hp.le hr N)
    _ = slopeA ε t ^ (c.b * (N : ℝ)) := by
      rw [← Real.rpow_natCast (slopeA ε t ^ (-c.b)) N,
        ← Real.rpow_mul hA.le, neg_mul, Real.rpow_neg hA.le, inv_inv]
    _ ≤ slopeA ε t ^ ((3 : ℕ) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_ge hA hA1
      simpa using hN
    _ = slopeA ε t ^ 3 := Real.rpow_natCast _ _

/-! ### The gas in the units of its bulk -/

set_option maxHeartbeats 1600000 in
/-- What is used of the gas with little entropy production in the units of its bulk. -/
private lemma far_facts (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (N : ℕ) :
    ∃ T ≥ (2 : ℝ), ∃ L ≥ (1 : ℝ), ∀ Rc ≥ T, ∀ f : Vec3 → ℝ, VelFin f → 0 < dens f →
      entProd (bulkScale f) ≤ ENNReal.ofReal (Rc ^ 16)⁻¹ →
      (entProd (bulkScale f)).toReal ≤ Rc⁻¹ ∧ Real.sqrt (entProd (bulkScale f)).toReal ≤ Rc⁻¹ ∧
      |entFlux (bulkScale f)| ≤ L * (Real.sqrt (entProd (bulkScale f)).toReal + Rc ^ 12 * (entProd (bulkScale f)).toReal + (Rc ^ N)⁻¹) ∧
      (∫ v in Metric.closedBall (0 : Vec3) Rc, ang v ^ 4 * bulkScale f v) ≤ L ∧
      (∫ v in (Metric.closedBall (0 : Vec3) Rc)ᶜ, ang v * bulkScale f v) ≤ L * ((entProd (bulkScale f)).toReal + (Rc ^ N)⁻¹) ∧
      (∫ v, ang v * bulkScale f v) ≤ L ∧
      ∃ θM : ℝ, natTemp / 2 ≤ θM ∧ θM ≤ 2 * natTemp ∧ ∀ τb θb : ℝ, m ≤ τb → τb ≤ B → m ≤ θb → θb ≤ B →
        dens f * (θb / τb) * (psiF (dens f * bulkRadius f ^ 2 * θM / (θb / τb)) + 5 / 3 * psiF (τb⁻¹ / dens f)) -
          L * (dens f * (dens f * bulkRadius f ^ 2)) * (Real.sqrt (entProd (bulkScale f)).toReal + (Rc ^ N)⁻¹) -
          L * (dens f * (1 + dens f * bulkRadius f ^ 2)) * ((entProd (bulkScale f)).toReal + (Rc ^ N)⁻¹) ≤
            pressZ τb (Real.log τb + 3 / 2 * Real.log θb) f := by
  obtain ⟨η, hη, hη1, hη2, ⟨T₁, hT₁, C₁, hC₁, hnear⟩, hlimit⟩ := near_equilibrium H
  obtain ⟨ηp, hηp, T₂, hT₂, Cp, hCp, hpress⟩ := press_little H hm hB
  obtain ⟨T₃, hT₃, hsmall⟩ := hlimit ηp hηp
  obtain ⟨P, hP, ηb, hηb, -, hbox⟩ := PressAux.nat_box
  obtain ⟨T₄, hT₄, hsmall'⟩ := hlimit ηb hηb
  obtain ⟨C₂, hC₂, hn⟩ := hnear N
  obtain ⟨CN, hCN, hp⟩ := hpress N
  obtain ⟨Cf, hCf, hfast⟩ := PressAux.fast_first
  obtain ⟨CfN, hCfN, hfN⟩ := hfast N
  obtain ⟨KM, hKM, hMb⟩ := ErrDenseAux.maxwellian_pbd hP (q := 8) (by norm_num)
  have hnT := natTemp_pos
  set J : ℝ := ∫ v : Vec3, ang v ^ (-((8 : ℝ) - 4)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have hcp : 0 < Cp := by linarith
  have hcn : 0 < CN := by linarith
  have l1 : 0 ≤ natTemp⁻¹ * (C₁ + C₂) := by positivity
  have l2 : 0 ≤ KM * J := by positivity
  have l3 : 0 < Cp * CN := by positivity
  set L : ℝ := C₁ + C₂ + natTemp⁻¹ * (C₁ + C₂) + KM * J + 2 * Cf + 2 * CfN + Cp * CN with hL
  have hL1 : 1 ≤ L := by linarith
  refine ⟨max T₁ (max T₂ (max T₃ T₄)), hT₁.trans (le_max_left _ _), L, hL1, ?_⟩
  intro Rc hRc f hf hρ hDs
  have r1 : T₁ ≤ Rc := (le_max_left _ _).trans hRc
  have r2 : T₂ ≤ Rc := (le_max_left _ _).trans ((le_max_right _ _).trans hRc)
  have r3 : T₃ ≤ Rc := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRc))
  have r4 : T₄ ≤ Rc := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRc))
  have hR2 : 2 ≤ Rc := hT₁.trans r1
  have hR1 : 1 ≤ Rc := by linarith
  have hR0 : 0 < Rc := by linarith
  have hnorm := isNormal_bulkScale hf hρ
  obtain ⟨α, U, θ, hd, hsm, -, hb⟩ := hn Rc r1 (bulkScale f) hnorm hDs
  have hdp := hsmall Rc r3 (bulkScale f) hnorm hDs α U θ hd hsm
  have hdb := hsmall' Rc r4 (bulkScale f) hnorm hDs α U θ hd hsm
  have hpar := hbox α U θ hdb
  have hDfin : entProd (bulkScale f) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hDs
  have hDr : (entProd (bulkScale f)).toReal ≤ (Rc ^ 16)⁻¹ := ENNReal.toReal_le_of_le_ofReal (by positivity) hDs
  have hD0 : 0 ≤ (entProd (bulkScale f)).toReal := ENNReal.toReal_nonneg
  have hfst := hfN (bulkScale f) hnorm hDfin Rc hR2
  have hpr := fun (τb θb : ℝ) (h1 : m ≤ τb) (h2 : τb ≤ B) (h3 : m ≤ θb) (h4 : θb ≤ B) => hp τb θb Rc h1 h2 h3 h4 r2 f hf hρ hDs α U θ hdp hsm
  have hg0 := hnorm.nonneg
  have hgi := hnorm.integrable
  obtain ⟨b1, -, b3, b4⟩ := hb
  set g := bulkScale f with hgd
  set Db := (entProd g).toReal with hDbd
  set E := (Rc ^ N)⁻¹ with hE
  have hE0 : 0 < E := by positivity
  have hE1 : E ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR1)
  have hs0 : 0 ≤ Real.sqrt Db := Real.sqrt_nonneg _
  have hsq : Real.sqrt Db ≤ (Rc ^ 8)⁻¹ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, hDr.trans (le_of_eq ?_)⟩
    rw [inv_pow, ← pow_mul]
  have hinv : ∀ j : ℕ, 1 ≤ j → (Rc ^ j)⁻¹ ≤ Rc⁻¹ := fun j hj => by
    refine inv_anti₀ hR0 ?_
    calc Rc = Rc ^ 1 := (pow_one _).symm
      _ ≤ Rc ^ j := pow_le_pow_right₀ hR1 hj
  have hRi : Rc⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
  have hDb1 : Db ≤ Rc⁻¹ := hDr.trans (hinv 16 (by norm_num))
  have hθ1 : natTemp / 2 ≤ θ := by
    have h := hd.trans hη2
    unfold natDist at h
    linarith [abs_nonneg (α - 1), norm_nonneg U, neg_le_abs (θ - natTemp)]
  have hθ2 : θ ≤ 2 * natTemp := by
    have h := hd.trans hη2
    unfold natDist at h
    linarith [abs_nonneg (α - 1), norm_nonneg U, le_abs_self (θ - natTemp)]
  have hθ : 0 < θ := by linarith
  -- the fourth moment on the ball
  have hMpos : ∀ v, 0 < maxwellian α U θ v := fun v => by
    have hP0 : 0 < P⁻¹ := by positivity
    exact maxwellian_pos (hP0.trans_le hpar.ρ_ge) hθ U v
  have hMint : (∫ v, ang v ^ 4 * maxwellian α U θ v) ≤ KM * J ∧ Integrable fun v => ang v ^ 4 * maxwellian α U θ v := by
    have h1 := hMb α U θ hpar
    have e1 : (fun v => ang v ^ (4 : ℝ) * |maxwellian α U θ v|) = fun v => ang v ^ 4 * maxwellian α U θ v := by
      funext v
      rw [abs_of_pos (hMpos v)]
      congr 1
      exact_mod_cast Real.rpow_natCast (ang v) 4
    have h2 := h1.wInt_le (k := 4) (by norm_num)
    have h3 := h1.integrable (k := 4) (by norm_num)
    unfold wInt at h2
    rw [e1] at h2 h3
    exact ⟨h2, h3⟩
  have hang4 : Continuous fun v : Vec3 => ang v ^ 4 := ErrDenseAux.continuous_ang.pow 4
  have ig4 : IntegrableOn (fun v => ang v ^ 4 * g v) (Metric.closedBall (0 : Vec3) Rc) :=
    IntegrableOn.continuousOn_mul hang4.continuousOn hgi.integrableOn (isCompact_closedBall _ _)
  have hball4 : (∫ v in Metric.closedBall (0 : Vec3) Rc, ang v ^ 4 * g v) ≤ C₁ + C₂ + KM * J := by
    have i1 : IntegrableOn (fun v => ang v ^ 4 * maxwellian α U θ v) (Metric.closedBall (0 : Vec3) Rc) := hMint.2.integrableOn
    have i2 : IntegrableOn (fun v => ang v ^ 4 * |g v - maxwellian α U θ v|) (Metric.closedBall (0 : Vec3) Rc) := by
      refine (ig4.sub i1).abs.congr (Eventually.of_forall fun v => ?_)
      simp only [Pi.sub_apply]
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (ang_pos v).le 4)]
    have h1 : (∫ v in Metric.closedBall (0 : Vec3) Rc, ang v ^ 4 * g v) ≤
        ∫ v in Metric.closedBall (0 : Vec3) Rc, (ang v ^ 4 * |g v - maxwellian α U θ v| + ang v ^ 4 * maxwellian α U θ v) := by
      refine integral_mono ig4 (i2.add i1) fun v => ?_
      change ang v ^ 4 * g v ≤ ang v ^ 4 * |g v - maxwellian α U θ v| + ang v ^ 4 * maxwellian α U θ v
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (ang_pos v).le 4)
      linarith [le_abs_self (g v - maxwellian α U θ v)]
    rw [integral_add i2 i1] at h1
    have h2 : (∫ v in Metric.closedBall (0 : Vec3) Rc, ang v ^ 4 * maxwellian α U θ v) ≤ KM * J :=
      (setIntegral_le_integral hMint.2 (Eventually.of_forall fun v => mul_nonneg (pow_nonneg (ang_pos v).le 4) (hMpos v).le)).trans hMint.1
    have h3 : Rc ^ 3 * Real.sqrt Db ≤ 1 := by
      calc Rc ^ 3 * Real.sqrt Db ≤ Rc ^ 8 * (Rc ^ 8)⁻¹ :=
            mul_le_mul (pow_le_pow_right₀ hR1 (by norm_num)) hsq hs0 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have h4 : C₁ * Rc ^ 3 * Real.sqrt Db ≤ C₁ := by
      calc _ = C₁ * (Rc ^ 3 * Real.sqrt Db) := by ring
        _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = C₁ := mul_one _
    have h5 : C₂ * E ≤ C₂ := mul_le_of_le_one_right (by linarith) hE1
    linarith
  -- the fast particles
  have ig1 : Integrable fun v => ang v * g v := by
    refine velFin_int hnorm.fin (φ := ang) ErrDenseAux.measurable_ang zero_le_one fun v => ?_
    rw [abs_of_pos (ang_pos v)]
    nlinarith only [one_le_ang v]
  have hSm : MeasurableSet (Metric.closedBall (0 : Vec3) Rc)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have htail : (∫ v in (Metric.closedBall (0 : Vec3) Rc)ᶜ, ang v * g v) ≤ 2 * (Cf * Db + CfN * E) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hfst (by norm_num))
    rw [← integral_const_mul]
    refine setIntegral_mono_on ig1.integrableOn ((tb_norm_int hnorm.fin).const_mul 2).integrableOn hSm fun v hv => ?_
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hv
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 v)
    have h1 := ang_sq v
    have h2 := ang_pos v
    nlinarith only [h1, h2, hv, hR2, norm_nonneg v]
  have hDbE : Cf * Db + CfN * E ≤ (Cf + CfN) * (Db + E) := by
    have h1 : 0 ≤ Cf * E := mul_nonneg (by linarith) hE0.le
    have h2 : 0 ≤ CfN * Db := mul_nonneg (by linarith) hD0
    linarith
  refine ⟨hDb1, hsq.trans (hinv 8 (by norm_num)), ?_, ?_, ?_, ?_, θ, hθ1, hθ2, ?_⟩
  · -- the entropy flux
    generalize hX : (∫ v in Metric.closedBall (0 : Vec3) Rc, (v 0 - U 0) * ‖v - U‖ ^ 2 * g v) = X at b3 b4
    have h1 : |X| ≤ C₁ * Real.sqrt Db + C₂ * E := by
      refine le_trans ?_ b4
      have := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) Rc, ((v 0 - U 0) ^ 2 - ‖v - U‖ ^ 2 / 3) * g v)
      have := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) Rc, (v 0 - U 0) * (v 1 - U 1) * g v)
      have := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) Rc, (v 0 - U 0) * (v 2 - U 2) * g v)
      linarith
    have h2 : (2 * θ)⁻¹ ≤ natTemp⁻¹ := inv_anti₀ hnT (by linarith)
    have h3 : |entFlux g| ≤ |entFlux g + (2 * θ)⁻¹ * X| + natTemp⁻¹ * (C₁ * Real.sqrt Db + C₂ * E) := by
      calc |entFlux g| = |(entFlux g + (2 * θ)⁻¹ * X) - (2 * θ)⁻¹ * X| := by ring_nf
        _ ≤ |entFlux g + (2 * θ)⁻¹ * X| + |(2 * θ)⁻¹ * X| := abs_sub _ _
        _ ≤ _ := by
          gcongr
          rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * θ)⁻¹)]
          exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    have h4 : 0 ≤ Rc ^ 12 * Db := by positivity
    have k0 : 0 < natTemp⁻¹ := by positivity
    calc |entFlux g| ≤ (C₁ * Rc ^ 12 * Db + C₂ * E) + natTemp⁻¹ * (C₁ * Real.sqrt Db + C₂ * E) := h3.trans (by gcongr)
      _ ≤ (C₁ + C₂ + natTemp⁻¹ * (C₁ + C₂)) * (Real.sqrt Db + Rc ^ 12 * Db + E) := by
          have hC10 : 0 < C₁ := by linarith
          have hC20 : 0 < C₂ := by linarith
          have m1 : 0 ≤ C₁ * (Real.sqrt Db + E) := by positivity
          have m2 : 0 ≤ C₂ * (Real.sqrt Db + Rc ^ 12 * Db) := by positivity
          have m3 : 0 ≤ natTemp⁻¹ * (C₁ * (Rc ^ 12 * Db + E)) := by positivity
          have m4 : 0 ≤ natTemp⁻¹ * (C₂ * (Rc ^ 12 * Db + Real.sqrt Db)) := by positivity
          linarith only [m1, m2, m3, m4]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · linarith
  · refine htail.trans ?_
    calc _ ≤ 2 * ((Cf + CfN) * (Db + E)) := mul_le_mul_of_nonneg_left hDbE (by norm_num)
      _ = (2 * Cf + 2 * CfN) * (Db + E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h1 : (∫ v in Metric.closedBall (0 : Vec3) Rc, ang v * g v) ≤ ∫ v in Metric.closedBall (0 : Vec3) Rc, ang v ^ 4 * g v := by
      refine integral_mono ig1.integrableOn ig4 fun v => mul_le_mul_of_nonneg_right ?_ (hg0 v)
      calc ang v = ang v ^ 1 := (pow_one _).symm
        _ ≤ ang v ^ 4 := pow_le_pow_right₀ (one_le_ang v) (by norm_num)
    have h2 := integral_add_compl (μ := volume) (s := Metric.closedBall (0 : Vec3) Rc) Metric.isClosed_closedBall.measurableSet ig1
    have h3 : Cf * Db ≤ Cf := mul_le_of_le_one_right (by linarith) (hDb1.trans hRi)
    have h4 : CfN * E ≤ CfN := mul_le_of_le_one_right (by linarith) hE1
    linarith
  · intro τb θb h1 h2 h3 h4
    obtain ⟨q1, q2⟩ := hpr τb θb h1 h2 h3 h4
    have hrb := bulkRadius_pos hf.nonneg hρ
    have q3 : dens f * bulkStress Rc f U ≥ -(L * (dens f * (dens f * bulkRadius f ^ 2)) * (Real.sqrt Db + E)) := by
      have k1 : Real.sqrt Db + CN * E ≤ CN * (Real.sqrt Db + E) := by linarith only [mul_nonneg (sub_nonneg.2 hCN) hs0]
      have k2 : |bulkStress Rc f U| ≤ L * (dens f * bulkRadius f ^ 2) * (Real.sqrt Db + E) := by
        refine q2.trans ?_
        calc _ ≤ Cp * dens f * bulkRadius f ^ 2 * (CN * (Real.sqrt Db + E)) := mul_le_mul_of_nonneg_left k1 (by positivity)
          _ = (Cp * CN) * ((dens f * bulkRadius f ^ 2) * (Real.sqrt Db + E)) := by ring
          _ ≤ L * ((dens f * bulkRadius f ^ 2) * (Real.sqrt Db + E)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      have k3 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le k2) hρ.le
      linarith
    have q4 : Cp * dens f * (1 + dens f * bulkRadius f ^ 2) * (Db + CN * E) ≤ L * (dens f * (1 + dens f * bulkRadius f ^ 2)) * (Db + E) := by
      have k1 : Db + CN * E ≤ CN * (Db + E) := by linarith only [mul_nonneg (sub_nonneg.2 hCN) hD0]
      calc _ ≤ Cp * dens f * (1 + dens f * bulkRadius f ^ 2) * (CN * (Db + E)) := mul_le_mul_of_nonneg_left k1 (by positivity)
        _ = (Cp * CN) * ((dens f * (1 + dens f * bulkRadius f ^ 2)) * (Db + E)) := by ring
        _ ≤ L * ((dens f * (1 + dens f * bulkRadius f ^ 2)) * (Db + E)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    linarith

set_option maxHeartbeats 1600000 in
/-- The two integrals of the correction, with the factor `min(1, r_b)` that is small for a cold bulk. -/
private lemma far_integrals {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) {Rc L E : ℝ} (hL : 1 ≤ L)
    (h4 : (∫ v in Metric.closedBall (0 : Vec3) Rc, ang v ^ 4 * bulkScale f v) ≤ L)
    (ht : (∫ v in (Metric.closedBall (0 : Vec3) Rc)ᶜ, ang v * bulkScale f v) ≤ L * E)
    (h1 : (∫ v, ang v * bulkScale f v) ≤ L) :
    dens f * (∫ v, OffAux.pairW ‖v - bulkCenter f‖ * f v) ≤ dens f ^ 2 * bulkRadius f * ((1 + L) * L * (min 1 (bulkRadius f) + E)) ∧
    (∫ v, |v 0 * dens f - massFlux f| * min 1 ‖v - bulkCenter f‖ * f v) ≤
      dens f ^ 2 * bulkRadius f * ((1 + L) * L * (min 1 (bulkRadius f) + E)) := by
  have hr := bulkRadius_pos hf.nonneg hρ
  have hn := isNormal_bulkScale hf hρ
  set r := bulkRadius f with hrd
  set g := bulkScale f with hgd
  have hg0 := hn.nonneg
  have hmr : 0 < min 1 r := lt_min one_pos hr
  have ig1 : Integrable fun v => ang v * g v := by
    refine velFin_int hn.fin (φ := ang) ErrDenseAux.measurable_ang zero_le_one fun v => ?_
    rw [abs_of_pos (ang_pos v)]
    nlinarith only [one_le_ang v]
  have hang4 : Continuous fun v : Vec3 => ang v ^ 4 := ErrDenseAux.continuous_ang.pow 4
  have ig4 : IntegrableOn (fun v => ang v ^ 4 * g v) (Metric.closedBall (0 : Vec3) Rc) :=
    IntegrableOn.continuousOn_mul hang4.continuousOn hn.integrable.integrableOn (isCompact_closedBall _ _)
  -- the weight `⟨z⟩ min(1, r|z|)`
  have m1 : ∀ z : Vec3, min 1 (r * ‖z‖) ≤ min 1 r * ang z := fun z => by
    have k1 := norm_le_ang z
    have k2 := one_le_ang z
    rcases le_total 1 r with h | h
    · rw [min_eq_left h, one_mul]; exact (min_le_left _ _).trans k2
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left k1 hr.le)
  have m0 : ∀ z : Vec3, 0 ≤ min 1 (r * ‖z‖) := fun z => le_min zero_le_one (by positivity)
  have hang := ErrDenseAux.measurable_ang
  have iw : Integrable fun z => ang z * min 1 (r * ‖z‖) * g z := by
    refine ig1.mono' ((hang.mul (by fun_prop)).mul hn.meas).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (ang_pos z).le (m0 z)) (hg0 z))]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (ang_pos z).le (min_le_left _ _)) (hg0 z)
  have hw : (∫ z, ang z * min 1 (r * ‖z‖) * g z) ≤ L * (min 1 r + E) := by
    rw [← integral_add_compl (μ := volume) (s := Metric.closedBall (0 : Vec3) Rc) Metric.isClosed_closedBall.measurableSet iw]
    have k1 : (∫ z in Metric.closedBall (0 : Vec3) Rc, ang z * min 1 (r * ‖z‖) * g z) ≤ min 1 r * L := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 hmr.le)
      rw [← integral_const_mul]
      refine integral_mono iw.integrableOn (ig4.const_mul _) fun z => ?_
      change ang z * min 1 (r * ‖z‖) * g z ≤ min 1 r * (ang z ^ 4 * g z)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 z)
      calc ang z * min 1 (r * ‖z‖) ≤ ang z * (min 1 r * ang z) := mul_le_mul_of_nonneg_left (m1 z) (ang_pos z).le
        _ = min 1 r * ang z ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_ang z) (by norm_num)) hmr.le
    have k2 : (∫ z in (Metric.closedBall (0 : Vec3) Rc)ᶜ, ang z * min 1 (r * ‖z‖) * g z) ≤ L * E := by
      refine le_trans ?_ ht
      refine integral_mono iw.integrableOn ig1.integrableOn fun z => ?_
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (ang_pos z).le (min_le_left _ _)) (hg0 z)
    linarith
  have hW : 0 < dens f ^ 2 * r := by positivity
  have hw0 : 0 ≤ ∫ z, ang z * min 1 (r * ‖z‖) * g z :=
    integral_nonneg fun z => mul_nonneg (mul_nonneg (ang_pos z).le (m0 z)) (hg0 z)
  have hw' : (1 + L) * (∫ z, ang z * min 1 (r * ‖z‖) * g z) ≤ (1 + L) * L * (min 1 r + E) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw (by linarith)
  constructor
  · rw [OffAux.bulk_radial hf hρ OffAux.pairW]
    have k1 : (∫ z, OffAux.pairW (r * ‖z‖) * g z) ≤ r * ∫ z, ang z * min 1 (r * ‖z‖) * g z := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (OffAux.pairW_nonneg (by positivity)) (hg0 z))
        (iw.const_mul r) (Eventually.of_forall fun z => ?_)
      change OffAux.pairW (r * ‖z‖) * g z ≤ r * (ang z * min 1 (r * ‖z‖) * g z)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 z)
      unfold OffAux.pairW
      have x0 : 0 ≤ r * ‖z‖ := by positivity
      generalize hx : r * ‖z‖ = x at x0
      have k2 : min 1 (x ^ 2) ^ 2 ≤ min 1 x := by
        have k3 := OffAux.min_sq_nonneg x
        have k4 : min 1 (x ^ 2) ≤ 1 := min_le_left _ _
        have k5 : min 1 (x ^ 2) ≤ min 1 x := by
          rcases le_total 1 x with h | h
          · rw [min_eq_left h]; exact k4
          · rw [min_eq_right h]; exact (min_le_right _ _).trans (by nlinarith only [x0, h])
        nlinarith only [k3, k4, k5]
      calc x * min 1 (x ^ 2) ^ 2 ≤ x * min 1 x := mul_le_mul_of_nonneg_left k2 x0
        _ ≤ (r * ang z) * min 1 x := by
          refine mul_le_mul_of_nonneg_right ?_ (le_min zero_le_one x0)
          rw [← hx]; exact mul_le_mul_of_nonneg_left (norm_le_ang z) hr.le
        _ = _ := by ring
    calc dens f * (dens f * ∫ z, OffAux.pairW (r * ‖z‖) * g z)
        ≤ dens f * (dens f * (r * ∫ z, ang z * min 1 (r * ‖z‖) * g z)) := by gcongr
      _ = dens f ^ 2 * r * (1 * ∫ z, ang z * min 1 (r * ‖z‖) * g z) := by ring
      _ ≤ dens f ^ 2 * r * ((1 + L) * ∫ z, ang z * min 1 (r * ‖z‖) * g z) := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hw' hW.le
  · rw [OffAux.bulk_transport hf hρ]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hw') hW.le
    rw [← integral_const_mul]
    have hμ : |massFlux g| ≤ L := by
      refine le_trans ?_ h1
      unfold massFlux
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ig1 (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg0 v)]
      exact mul_le_mul_of_nonneg_right ((OffAux.abs_coord_norm v).trans (norm_le_ang v)) (hg0 v)
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (mul_nonneg (abs_nonneg _) (m0 z)) (hg0 z))
      (iw.const_mul (1 + L)) (Eventually.of_forall fun z => ?_)
    change |z 0 - massFlux g| * min 1 (r * ‖z‖) * g z ≤ (1 + L) * (ang z * min 1 (r * ‖z‖) * g z)
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (m0 z)) (hg0 z)
    calc |z 0 - massFlux g| ≤ |z 0| + |massFlux g| := abs_sub _ _
      _ ≤ ang z + L * ang z := add_le_add ((OffAux.abs_coord_norm z).trans (norm_le_ang z))
          (hμ.trans (le_mul_of_one_le_right (by linarith) (one_le_ang z)))
      _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- Case 2: little entropy production, and the gas is not near the wave. -/
theorem point_far (H : CitedInputs) {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁)
    (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) :
    ∃ κ₁ ∈ Ioc (0 : ℝ) 1, ∀ κ₀ ∈ Ioc 0 κ₁, ∀ δ₂ ∈ Ioo (0 : ℝ) 1, ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ c₃ > (0 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ε ≤ ε₁ →
        ∀ rs zs bs : ℝ, ErrBounds R ε t y rs zs bs → ∀ g : Vec3 → ℝ, VelFin g → 0 < dens g → entProd (bulkScale g) ≤ ENNReal.ofReal (radR c.b ε t ^ 16)⁻¹ →
          ¬ NearWave κ₀ R t y g → PointBound c₃ C κ₀ R χ₁ χ₄ δ₂ c.b ε t y rs zs bs g := by
  classical
  obtain ⟨N, hN0, hN⟩ := far_choose_N hc
  obtain ⟨T, hT, L, hL, hfacts⟩ := far_facts H hc.m_pos hc.one_le_B N
  obtain ⟨Cv, hCv, hdev⟩ := OffAux.flux_dev hc
  obtain ⟨Ca, hCa, hslope⟩ := OffAux.slope_rates hc
  obtain ⟨Cr, hCr, hrad⟩ := second_radius hc
  refine ⟨1, ⟨one_pos, le_rfl⟩, fun κ₀ hκ₀ δ₂ hδ => ?_⟩
  obtain ⟨Ct, hCt, hterm⟩ := OffAux.point_terms hc h₁ h₄ hδ
  have hm := hc.m_pos
  have hcC := hc.one_le_C
  have hcB := hc.one_le_B
  have hnT := natTemp_pos
  have hk₀ := hκ₀.1
  have hk₁ : κ₀ ≤ 1 := hκ₀.2
  have p1 : 0 < L := by linarith
  have p3 : 0 < Cv := by linarith
  have p4 : 0 < Ca := by linarith
  have p5 : 0 < Cr := by linarith
  have p7 : 0 < Ct := by linarith
  have p8 : 0 < c.C := by linarith
  have p9 : 0 < c.B := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ z, z = (1 + L) * L := ⟨_, rfl⟩
  have pΛ : 0 < Λ := by rw [hΛ]; positivity
  obtain ⟨c₁, hc₁⟩ : ∃ z, z = c.m / (12 * c.B ^ 2) * min 1 (natTemp / 2) := ⟨_, rfl⟩
  have pc : 0 < c₁ := by
    have : 0 < min 1 (natTemp / 2) := lt_min one_pos (by positivity)
    rw [hc₁]; positivity
  obtain ⟨Kb, hKb⟩ : ∃ z, z = 8 * c.B / c.m := ⟨_, rfl⟩
  have pKb : 0 < Kb := by rw [hKb]; positivity
  obtain ⟨K₇, hK₇⟩ : ∃ z, z = 2 * Kb ^ 2 / natTemp := ⟨_, rfl⟩
  have pK₇ : 0 < K₇ := by rw [hK₇]; positivity
  obtain ⟨Kr, hKr⟩ : ∃ z, z = 1 + K₇ := ⟨_, rfl⟩
  have pKr : 0 < Kr := by rw [hKr]; positivity
  obtain ⟨K₆, hK₆⟩ : ∃ z, z = 2 * natTemp * Kb * Kr := ⟨_, rfl⟩
  have pK₆ : 0 < K₆ := by rw [hK₆]; positivity
  obtain ⟨S, hS⟩ : ∃ z, z = Ct * L * (c.C * Ca) + Ct * Λ * (c.C ^ 2 * Ca) + Ct * Λ * Cr + L * (K₆ + Kr) * c.C := ⟨_, rfl⟩
  have pS : 0 < S := by rw [hS]; positivity
  obtain ⟨σ, hσ⟩ : ∃ z, z = min (c.m / (4 * (1 + S))) (min (c₁ / (16 * L)) (c₁ / (4 * (Ct * Λ * (c.C * Ca))))) := ⟨_, rfl⟩
  have pσ : 0 < σ := by rw [hσ]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have σ1 : (1 + S) * σ ≤ c.m / 4 := by
    calc _ ≤ (1 + S) * (c.m / (4 * (1 + S))) := mul_le_mul_of_nonneg_left (by rw [hσ]; exact min_le_left _ _) (by positivity)
      _ = _ := by field_simp
  have σ2 : 16 * L * σ ≤ c₁ := by
    calc _ ≤ 16 * L * (c₁ / (16 * L)) :=
          mul_le_mul_of_nonneg_left (by rw [hσ]; exact (min_le_right _ _).trans (min_le_left _ _)) (by positivity)
      _ = _ := by field_simp
  have σ3 : Ct * Λ * (c.C * Ca) * σ ≤ c₁ / 4 := by
    calc _ ≤ Ct * Λ * (c.C * Ca) * (c₁ / (4 * (Ct * Λ * (c.C * Ca)))) :=
          mul_le_mul_of_nonneg_left (by rw [hσ]; exact (min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      _ = _ := by field_simp
  obtain ⟨q₁, hq₁⟩ : ∃ z, z = 2 * (Ct * L) ^ 2 / c.m * c.C ^ 2 := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ z, z = Ct * L * c.C + Ct * Λ * (c.C ^ 2 * Ca) + Ct * Λ * Cr := ⟨_, rfl⟩
  obtain ⟨q₃, hq₃⟩ : ∃ z, z = (Ct * Λ) ^ 2 / c₁ := ⟨_, rfl⟩
  obtain ⟨q₄, hq₄⟩ : ∃ z, z = 2 * (L * Kr) ^ 2 / c.m * c.C ^ 2 := ⟨_, rfl⟩
  obtain ⟨q₅, hq₅⟩ : ∃ z, z = L * (2 * Kr + K₆) * c.C := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ z, z = Ct * Λ * (c.C ^ 2 * Ca) * (K₇ / κ₀) := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ z, z = 2 * Ct * Cv / κ₀ := ⟨_, rfl⟩
  obtain ⟨w₃, hw₃⟩ : ∃ z, z = 2 * Cv / κ₀ := ⟨_, rfl⟩
  obtain ⟨w₄, hw₄⟩ : ∃ z, z = Ct * Λ * (K₇ / κ₀) := ⟨_, rfl⟩
  have z1 : 0 ≤ q₁ := by rw [hq₁]; positivity
  have z2 : 0 ≤ q₂ := by rw [hq₂]; positivity
  have z3 : 0 ≤ q₃ := by rw [hq₃]; positivity
  have z4 : 0 ≤ q₄ := by rw [hq₄]; positivity
  have z5 : 0 ≤ q₅ := by rw [hq₅]; positivity
  have z6 : 0 ≤ w₁ := by rw [hw₁]; positivity
  have z7 : 0 ≤ w₂ := by rw [hw₂]; positivity
  have z8 : 0 ≤ w₃ := by rw [hw₃]; positivity
  have z9 : 0 ≤ w₄ := by rw [hw₄]; positivity
  obtain ⟨C, hC⟩ : ∃ z, z = 1 + q₁ + q₂ + q₃ + q₄ + q₅ + w₁ + w₂ + w₃ + w₄ := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀, hlarge⟩ := far_radius_large hc (T := max T σ⁻¹) (hT.trans (le_max_left _ _))
  refine ⟨min ε₀ (σ ^ 2), ⟨lt_min hε₀.1 (by positivity), (min_le_left _ _).trans hε₀.2⟩, c.m / 4, by positivity, C,
    by rw [hC]; linarith, ?_⟩
  intro ε R t y hR hε rs zs bs hb g hg hρ hlittle hn hD
  have hε4 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hR.ε_pos, hR.ε_le⟩
  have hRl := hlarge ε R t y hR (hε.trans (min_le_left _ _))
  have hsσ : Real.sqrt ε ≤ σ := by
    calc Real.sqrt ε ≤ Real.sqrt (σ ^ 2) := Real.sqrt_le_sqrt (hε.trans (min_le_right _ _))
      _ = σ := Real.sqrt_sq pσ.le
  have hsharp : sharpProd κ₀ R χ₁ χ₄ δ₂ c.b ε t y g = entProd g := by
    unfold sharpProd
    rw [if_neg]
    rintro ⟨h, _⟩
    exact hn h
  rw [hsharp]
  refine ⟨hD, ?_⟩
  obtain ⟨hDb, hDe⟩ := OffAux.prod_split hg hρ hD
  obtain ⟨e0, v1, v2, -⟩ := hdev ε R t y hR g hg
  obtain ⟨s1, s2, -⟩ := hslope ε hε4 t hR.t_nonneg
  obtain ⟨r1, -, -⟩ := hrad ε R t y hR
  obtain ⟨u1, u2, u3, u4, u5, u6, θM, hθ1, hθ2, hpress⟩ := hfacts (radR c.b ε t) ((le_max_left _ _).trans hRl) g hg hρ hlittle
  obtain ⟨i1, i2⟩ := far_integrals hg hρ hL u4 u5 u6
  have hpr := hpress (R.τ t y) (R.θ t y) hR.box_τ.1 hR.box_τ.2 hR.box_θ.1 hR.box_θ.2
  change _ ≤ pressZ (R.τ t y) (R.ent t y) g at hpr
  have htail := far_radius_tail hc hN hR
  have hterm' := hterm ε R t y hR g hg hD
  have hr := bulkRadius_pos hg.nonneg hρ
  have hq0 : 0 < dens g * bulkRadius g ^ 2 * θM := by
    have : 0 < θM := by linarith
    positivity
  obtain ⟨hG0, hgood⟩ := FarAux.good_term hm hc.m_le hcB hR.box_τ.1 hR.box_τ.2 hR.box_θ.1 hR.box_θ.2 hρ hq0
  have hRc := one_le_radR (OffAux.b_pos hc) hε4 hR.t_nonneg
  have hA := slopeA_pos hR.ε_pos t
  have hAe := slopeA_le hR.ε_pos t
  have hA1 : slopeA ε t ≤ 1 := hAe.trans hR.ε_le
  have ha := hR.a_nonneg
  have haA := hR.a_le
  have hrr := R.rr_nonneg t y
  have hrs : 0 ≤ R.rs ε t y := add_nonneg hrr (mul_nonneg ha hA.le)
  have hrrs : R.rr t y ≤ rs := (le_add_of_nonneg_right (mul_nonneg ha hA.le) : R.rr t y ≤ R.rs ε t y).trans hb.rs
  have hD0 : 0 ≤ (entProd g).toReal := ENNReal.toReal_nonneg
  have hDb0 : 0 ≤ (entProd (bulkScale g)).toReal := ENNReal.toReal_nonneg
  have hεs : ε ≤ Real.sqrt ε := by
    have h1 := Real.sq_sqrt hR.ε_pos.le
    have h2 : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hR.ε_le
    nlinarith only [h1, h2, Real.sqrt_nonneg ε]
  have hRσ : (radR c.b ε t)⁻¹ ≤ σ := by
    rw [inv_le_comm₀ (by linarith) pσ]
    exact (le_max_right _ _).trans hRl
  have hfl : dens g * |entFlux g| = dens g ^ 2 * bulkRadius g * |entFlux (bulkScale g)| := by
    rw [entFlux_rescale hg hρ (bulkCenter g) hr, abs_mul, abs_of_pos (mul_pos hρ hr)]
    unfold bulkScale
    ring
  rw [hfl] at hterm'
  have hbs := hb.bs_nonneg
  have hbs' := hb.bs
  have hzz : |R.r₀ t y| ≤ zs := hb.zs
  have hrsb : R.rs ε t y ≤ rs := hb.rs
  have hθD : c.m * (entProd g).toReal ≤ R.θ t y * (entProd g).toReal := mul_le_mul_of_nonneg_right hR.box_θ.1 hD0
  have hE2 : errTwo κ₀ R c.b ε t y bs g = (slopeA ε t ^ 2 + radR c.b ε t ^ 8 * bs) * (dens g ^ 2 * bulkRadius g) := by
    unfold errTwo; rw [if_neg hn]
  have hE3 : errThree κ₀ R c.b ε t y g = 0 := by unfold errThree; rw [if_neg hn]
  have hn1 : κ₀ < velEnt g (R.gas t y) := not_le.1 hn
  have hE1 : errOne c.b ε t rs zs (velEnt g (R.gas t y)) = slopeA ε t ^ (3 / 2 : ℝ) * velEnt g (R.gas t y) +
      radR c.b ε t ^ 6 * rs * velEnt g (R.gas t y) + zs * velEnt g (R.gas t y) := by unfold errOne; ring
  rw [hE1, hE2, hE3]
  rw [← hKb] at hgood
  exact FarAux.far_real (A := slopeA ε t) (Ah := slopeA ε t ^ (3 / 2 : ℝ)) (Rc := radR c.b ε t) (a := R.a t y) (q := R.rr t y) (q' := R.rs ε t y)
    (rs := rs) (zs := zs) (bs := bs) (e := velEnt g (R.gas t y)) (E := (radR c.b ε t ^ N)⁻¹) (s := Real.sqrt ε)
    (Z := pressZ (R.τ t y) (R.ent t y) g) (V := |massFlux g - dens g * R.u t y|) (z₀ := |R.r₀ t y|) (θM := θM) (r := bulkRadius g) (ρ := dens g)
    (mr := min 1 (bulkRadius g))
    hm hnT hk₀ hk₁ p1 p3 p4 p5 p7 p8 hΛ pΛ (by positivity) hc₁ pc pKb hK₇ pK₇ hKr pKr hK₆ pK₆ hS pS pσ σ1 σ2 σ3
    hq₁ hq₂ hq₃ hq₄ hq₅ hw₁ hw₂ hw₃ hw₄ z1 z2 z3 z4 z5 z6 z7 z8 z9 hC
    hρ hr rfl (by positivity) rfl (lt_min one_pos hr) (min_le_left _ _) (min_le_right _ _)
    hA hA1 (by positivity) hRc ha haA hrr hrrs hrs hrsb hbs hbs' (abs_nonneg _) hzz hn1
    (by have : 0 < radR c.b ε t := by linarith
        positivity) htail (Real.sqrt_nonneg _) (Real.sq_sqrt hDb0) hDb0 hDe hD0
    (Real.sqrt_nonneg _) (by simpa using Real.sqrt_le_sqrt hR.ε_le) (hAe.trans hεs) hsσ hRσ u1 u2
    s1 s2 r1 hθD hθ1 hθ2 u3 i1 i2 v1 v2 hG0 hpr hgood hterm'

end GasFollowsEuler
