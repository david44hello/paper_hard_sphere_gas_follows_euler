-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoRef

public import GasFollowsEuler.Steps.TwoNear

public import GasFollowsEuler.Steps.Pressure

import GasFollowsEuler.Steps.TwoPressAux

import GasFollowsEuler.Steps.TwoPressAuxB

import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Tactic

@[expose] public section

/-!
# The pressure (Section 10.2, Lemma 10.1)

The pressure and the stress together. The only danger is a gas whose pressure in the direction of `x` is smaller than the pressure
that belongs to its entropy.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `𝖹` in (10.9): `𝖺 𝖯 + ρ 𝖺 σ = 𝖺 𝖹`. -/
noncomputable def pressZ (τb sb : ℝ) (g : Vec3 → ℝ) : ℝ := macroP τb sb g + dens g * stress g

/-- The entropy `s_f` of the gas per mass, (6.7): `∫ f log f dv = -ρ (s_f + c₀)` with `c₀ = (3/2) log(2π) + 3/2`. -/
noncomputable def massEnt (g : Vec3 → ℝ) : ℝ :=
  -((dens g)⁻¹ * ∫ v, g v * Real.log (g v)) - (3 / 2 * Real.log (2 * Real.pi) + 3 / 2)

/-- `p_* = ρ^{5/3} e^{2 s_f / 3}`, the pressure that belongs to the density and the entropy of the gas. -/
noncomputable def entPres (g : Vec3 → ℝ) : ℝ := pressureFn (dens g)⁻¹ (massEnt g)

/-- `P = ∫ (v₁ - u)² f dv`. -/
noncomputable def dirPres (g : Vec3 → ℝ) : ℝ := ∫ v, (v 0 - velU g) ^ 2 * g v

/-- `Ψ(z) = z - 1 - log z`. -/
noncomputable def psiF (z : ℝ) : ℝ := z - 1 - Real.log z

theorem psiF_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ psiF z := by
  unfold psiF; linarith [Real.log_le_sub_one_of_pos hz]

private lemma pr_pressure {τ θ : ℝ} (hτ : 0 < τ) (hθ : 0 < θ) :
    pressureFn τ (Real.log τ + 3 / 2 * Real.log θ) = θ / τ := by
  unfold pressureFn
  rw [show 2 * (Real.log τ + 3 / 2 * Real.log θ) / 3 = Real.log τ * (2 / 3) + Real.log θ by ring, Real.exp_add,
    Real.exp_log hθ, ← Real.rpow_def_of_pos hτ, ← mul_assoc, ← Real.rpow_add hτ]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp

private lemma pr_log {τ s : ℝ} (hτ : 0 < τ) : 0 < pressureFn τ s ∧
    Real.log (pressureFn τ s) = -(5 / 3) * Real.log τ + 2 * s / 3 := by
  refine ⟨mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos _), ?_⟩
  rw [pressureFn, Real.log_mul (Real.rpow_pos_of_pos hτ _).ne' (Real.exp_pos _).ne', Real.log_rpow hτ, Real.log_exp]

/-- The algebra of (10.9): for each entropy `s` with the pressure `q = p(ρ⁻¹, s)`. -/
private lemma pr_psi {ρ τb θb s q : ℝ} (hρ : 0 < ρ) (hτ : 0 < τb) (hθ : 0 < θb) (hq : 0 < q)
    (hs : Real.log q = 5 / 3 * Real.log ρ + 2 / 3 * s) :
    q - θb / τb - 2 / 3 * (θb / τb) * (s - (Real.log τb + 3 / 2 * Real.log θb)) + 5 / 3 * (θb / τb) * (τb⁻¹ / ρ - 1) =
      θb / τb * (psiF (q / (θb / τb)) + 5 / 3 * psiF (τb⁻¹ / ρ)) := by
  unfold psiF
  rw [Real.log_div hq.ne' (by positivity), Real.log_div hθ.ne' hτ.ne', Real.log_div (by positivity) hρ.ne', Real.log_inv, hs]
  field_simp
  ring

/-- (10.9), the first formula. -/
theorem pressZ_eq {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) {τb θb : ℝ} (hτ : 0 < τb) (hθ : 0 < θb) :
    let sb := Real.log τb + 3 / 2 * Real.log θb
    pressZ τb sb f = dens f * (dirPres f - θb / τb - 2 / 3 * (θb / τb) * (massEnt f - sb) +
      5 / 3 * (θb / τb) * (τb⁻¹ / dens f - 1)) := by
  intro sb
  have hT := PressAux.vf_temp hf hρ
  have hg : gasEnt f = Real.log (dens f)⁻¹ + 3 / 2 * Real.log (tempV f) := by rw [gasEnt, Real.log_inv]
  unfold pressZ macroP relPressure stress dirPres
  rw [if_neg hρ.ne', hg, pr_pressure (inv_pos.mpr hρ) hT, pr_pressure hτ hθ, PressAux.rel_locMax hf hρ, Real.log_inv]
  unfold massEnt
  field_simp
  ring

private lemma entPres_pos {f : Vec3 → ℝ} (hρ : 0 < dens f) : 0 < entPres f := (pr_log (inv_pos.mpr hρ)).1

private lemma log_entPres {f : Vec3 → ℝ} (hρ : 0 < dens f) :
    Real.log (entPres f) = 5 / 3 * Real.log (dens f) + 2 / 3 * massEnt f := by
  rw [entPres, (pr_log (inv_pos.mpr hρ)).2, Real.log_inv]; ring

/-- (10.9), the second formula. -/
theorem pressZ_eq' {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) {τb θb : ℝ} (hτ : 0 < τb) (hθ : 0 < θb) :
    let sb := Real.log τb + 3 / 2 * Real.log θb
    pressZ τb sb f = dens f * (dirPres f - entPres f) +
      dens f * (θb / τb) * (psiF (entPres f / (θb / τb)) + 5 / 3 * psiF (τb⁻¹ / dens f)) := by
  intro sb
  have h := pr_psi hρ hτ hθ (entPres_pos hρ) (log_entPres hρ)
  rw [pressZ_eq hf hρ hτ hθ, mul_assoc (dens f) (θb / τb), ← h]
  ring

/-- **Lemma 10.1 (i)**, the first claim: `p_* ≤ C ρ r_b^{3/2} θ^{1/4}` with an absolute constant. -/
theorem entPres_le :
    ∃ C ≥ (1 : ℝ), ∀ f : Vec3 → ℝ, VelFin f → 0 < dens f →
      entPres f ≤ C * (dens f * bulkRadius f ^ (3 / 2 : ℝ) * tempV f ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := PressAux.ent_upper
  refine ⟨Real.exp C, Real.one_le_exp hC, fun f hf hρ => ?_⟩
  have hT := PressAux.vf_temp hf hρ
  have hr := bulkRadius_pos hf.nonneg hρ
  have h1 := H f hf hρ
  have hp := entPres_pos hρ
  rw [← Real.log_le_log_iff hp (by positivity), log_entPres hρ, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_rpow hr,
    Real.log_rpow hT]
  have h2 : (dens f)⁻¹ * -(∫ v, f v * Real.log (f v)) ≤ -Real.log (dens f) + 9 / 4 * Real.log (bulkRadius f) +
      3 / 8 * Real.log (tempV f) + C := by
    rw [inv_mul_le_iff₀ hρ]; exact h1
  have h3 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  unfold massEnt
  linarith

/-- **Lemma 10.1 (i).** If the gas produces much entropy in the units of its bulk, `𝔇(g) ≥ R^{-16}`, then
`-𝖺 𝖹 ≤ A^{1/4} 𝔇 + C A^{3/2} 𝖾`. Here `A` is any small number, `0 ≤ 𝖺 ≤ C₁ A` and `R ≤ A^{-1/200}`, so that `R¹⁶` is a small power of
`1/A`. -/
theorem press_much {m B C₁ : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hC₁ : 1 ≤ C₁) :
    ∃ A₀ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ (τb ub θb A a Rc : ℝ), m ≤ τb → τb ≤ B → |ub| ≤ B → m ≤ θb → θb ≤ B →
      0 < A → A ≤ A₀ → 0 ≤ a → a ≤ C₁ * A → 1 ≤ Rc → Rc ≤ A ^ (-(1 / 200) : ℝ) → ∀ f : Vec3 → ℝ, VelFin f → 0 < dens f →
        ENNReal.ofReal (Rc ^ 16)⁻¹ ≤ entProd (bulkScale f) →
          ENNReal.ofReal (-(a * pressZ τb (Real.log τb + 3 / 2 * Real.log θb) f)) ≤
            ENNReal.ofReal (A ^ (1 / 4 : ℝ)) * entProd f +
              ENNReal.ofReal (C * A ^ (3 / 2 : ℝ) * velEnt f (maxwellian τb⁻¹ (ub • e1) θb)) := by
  have hB0 : 0 < B := by linarith
  obtain ⟨Cq, hCq, Hq⟩ := entPres_le
  have hm' : 0 < min m B⁻¹ := lt_min hm (by positivity)
  obtain ⟨Θ, hΘ, Ch, hCh, Hh⟩ := PressAux.hot_ent hm' (le_max_left 1 (max B m⁻¹))
  obtain ⟨A₀, hA₀, C, hC, H⟩ := PressAux.much_real (pm := m / B) (pM := max (m / B) (B / m)) hCq hCh hΘ (by positivity)
    (le_max_left _ _) hC₁
  refine ⟨A₀, hA₀, C, hC, ?_⟩
  intro τb ub θb A a Rc h1 h2 h3 h4 h5 hA hA' ha0 ha hR1 hR f hf hρ hprod
  have hτ : 0 < τb := hm.trans_le h1
  have hθ : 0 < θb := hm.trans_le h4
  have hr := bulkRadius_pos hf.nonneg hρ
  have hT := PressAux.vf_temp hf hρ
  have hq := entPres_pos hρ
  have hA4 : 0 < A ^ (1 / 4 : ℝ) := by positivity
  have hpb : 0 < θb / τb := by positivity
  set pb := θb / τb with hpbd
  set L := 1 + Real.log (entPres f / pb) with hLd
  -- the pressure
  have hZ : -(a * pressZ τb (Real.log τb + 3 / 2 * Real.log θb) f) ≤ a * (dens f * pb * L) := by
    have hP : 0 ≤ dirPres f := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hf.nonneg v)
    have hψ : 0 ≤ psiF (τb⁻¹ / dens f) := psiF_nonneg (by positivity)
    rw [pressZ_eq' hf hρ hτ hθ, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ ha0
    rw [← hpbd, hLd]
    have e : psiF (entPres f / pb) = entPres f / pb - 1 - Real.log (entPres f / pb) := rfl
    rw [e]
    have e2 : dens f * pb * (entPres f / pb) = dens f * entPres f := by field_simp
    have h6 : 0 ≤ dens f * dirPres f := by positivity
    have h7 : 0 ≤ dens f * pb * (5 / 3 * psiF (τb⁻¹ / dens f)) := by positivity
    nlinarith
  rcases le_or_gt L 0 with hL | hL
  · rw [ENNReal.ofReal_of_nonpos (hZ.trans (mul_nonpos_of_nonneg_of_nonpos ha0
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL)))]
    exact bot_le
  by_cases htop : entProd f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA4).ne', top_add]; exact le_top
  set D := (entProd f).toReal with hD
  have hDe : entProd f = ENNReal.ofReal D := (ENNReal.ofReal_toReal htop).symm
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  -- the state of the reference
  set S : State := ⟨τb⁻¹, ub, θb⟩ with hS
  have hSg : S.gas = maxwellian τb⁻¹ (ub • e1) θb := rfl
  have hSb : S.InBox (min m B⁻¹) (max 1 (max B m⁻¹)) := by
    refine ⟨(min_le_right _ _).trans (inv_anti₀ hτ h2), ?_, ?_, (min_le_left _ _).trans h4, ?_⟩
    · exact (inv_anti₀ hm h1).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact h3.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact h5.trans ((le_max_left _ _).trans (le_max_right _ _))
  have he0 : 0 ≤ velEnt f S.gas := integral_nonneg fun v =>
    relEntropy_integrand_nonneg (hf.nonneg v) (maxwellian_pos (inv_pos.mpr hτ) hθ _ v)
  have hX : dens f ^ 2 * bulkRadius f ≤ A ^ (-(2 / 25) : ℝ) * D := by
    have hR16 : 0 < Rc ^ 16 := by positivity
    have h6 : ENNReal.ofReal (dens f ^ 2 * bulkRadius f * (Rc ^ 16)⁻¹) ≤ ENNReal.ofReal D := by
      rw [← hDe, entProd_bulkScale hf hρ, ENNReal.ofReal_mul (by positivity)]
      gcongr
    have h7 := (ENNReal.ofReal_le_ofReal_iff hD0).mp h6
    rw [← div_eq_mul_inv, div_le_iff₀ hR16] at h7
    have h8 : Rc ^ 16 ≤ A ^ (-(2 / 25) : ℝ) := by
      calc Rc ^ 16 ≤ (A ^ (-(1 / 200) : ℝ)) ^ 16 := by gcongr
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]; norm_num
    calc _ ≤ D * Rc ^ 16 := h7
      _ ≤ D * A ^ (-(2 / 25) : ℝ) := by gcongr
      _ = _ := by ring
  have hfin := H A (dens f) (bulkRadius f) (tempV f) (entPres f) pb a D (velEnt f S.gas) hA hA' hρ hr hT hq
    (div_le_div₀ hθ.le h4 hτ h2) ((div_le_div₀ hB0.le h5 hm h1).trans (le_max_right _ _)) ha0 ha hD0 he0 (Hq f hf hρ)
    (PressAux.radius_le_temp hf hρ) (Hh S hSb f hf hρ) hX hL
  rw [hDe, ← ENNReal.ofReal_mul hA4.le, ← hSg, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hZ.trans hfin)

/-- `σ_b`, the integral of `(c₁² - |c|²/3) f` over the ball with the center `U_b` and the radius `R r_b`, where `c` is the difference of `v`
and the velocity `U_b + r_b U`. -/
noncomputable def bulkStress (Rc : ℝ) (f : Vec3 → ℝ) (U : Vec3) : ℝ :=
  ∫ v in Metric.closedBall (bulkCenter f) (Rc * bulkRadius f),
    ((v 0 - (bulkCenter f + bulkRadius f • U) 0) ^ 2 - ‖v - (bulkCenter f + bulkRadius f • U)‖ ^ 2 / 3) * f v

/-- The mean velocity, the pressure in the direction of `x`, the stress of the bulk and the entropy in the units of the bulk. -/
private lemma pr_units {f : Vec3 → ℝ} (hf : VelFin f) (hρ : 0 < dens f) (Rc : ℝ) (U : Vec3) :
    dirPres f = dens f * bulkRadius f ^ 2 * (∫ w, (w 0 - velU (bulkScale f)) ^ 2 * bulkScale f w) ∧
    bulkStress Rc f U = dens f * bulkRadius f ^ 2 *
      (∫ w in Metric.closedBall (0 : Vec3) Rc, ((w 0 - U 0) ^ 2 - ‖w - U‖ ^ 2 / 3) * bulkScale f w) ∧
    massEnt f = -(∫ w, bulkScale f w * Real.log (bulkScale f w)) - Real.log (dens f) + 3 * Real.log (bulkRadius f) -
      (3 / 2 * Real.log (2 * Real.pi) + 3 / 2) := by
  have hr := bulkRadius_pos hf.nonneg hρ
  have hn := isNormal_bulkScale hf hρ
  set r := bulkRadius f with hrd
  set V := bulkCenter f with hV
  set g := bulkScale f with hg
  have hgdef : g = rescale V r f := rfl
  have hgi := hn.integrable
  have hg1 : ∫ w, g w = 1 := hn.mass
  have hc : ∀ w : Vec3, (V + r • w) 0 = V 0 + r * w 0 := fun w => by simp
  have hu : velU f = V 0 + r * velU g := by
    have h1 := integral_rescale hρ V hr fun v => v 0
    rw [← hgdef] at h1
    have h2 : ∫ w, (V + r • w) 0 * g w = V 0 + r * velU g := by
      have h3 : velU g = ∫ w, w 0 * g w := by unfold velU massFlux; rw [hn.mass, div_one]
      rw [h3]
      have h4 : Integrable fun w : Vec3 => r * (w 0 * g w) := (PressAux.coord_int hn.fin).const_mul r
      calc ∫ w, (V + r • w) 0 * g w = ∫ w, (V 0 * g w + r * (w 0 * g w)) := by
            refine integral_congr_ae (ae_of_all _ fun w => ?_)
            beta_reduce; rw [hc]; ring
        _ = _ := by rw [integral_add (hgi.const_mul _) h4, integral_const_mul, integral_const_mul, hg1, mul_one]
    unfold velU massFlux
    rw [h1, h2, mul_div_cancel_left₀ _ hρ.ne']
    rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold dirPres
    rw [integral_rescale hρ V hr fun v => (v 0 - velU f) ^ 2, ← hgdef, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    beta_reduce
    rw [hc, hu]; ring
  · unfold bulkStress
    set φ : Vec3 → ℝ := fun v => (v 0 - (V + r • U) 0) ^ 2 - ‖v - (V + r • U)‖ ^ 2 / 3 with hφ
    have h1 : (∫ v in Metric.closedBall V (Rc * r), φ v * f v) =
        ∫ v, (Metric.closedBall V (Rc * r)).indicator φ v * f v := by
      rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      by_cases h : v ∈ Metric.closedBall V (Rc * r)
      · simp only [indicator_of_mem h]
      · simp only [indicator_of_notMem h, zero_mul]
    rw [h1, integral_rescale hρ V hr, ← hgdef, mul_assoc]
    congr 1
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hmem : V + r • w ∈ Metric.closedBall V (Rc * r) ↔ w ∈ Metric.closedBall (0 : Vec3) Rc := by
      rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_zero_right, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, mul_comm, mul_le_mul_iff_left₀ hr]
    by_cases h : w ∈ Metric.closedBall (0 : Vec3) Rc
    · simp only [indicator_of_mem h, indicator_of_mem (hmem.2 h), hφ]
      have e1 : V + r • w - (V + r • U) = r • (w - U) := by module
      rw [e1, norm_smul, Real.norm_of_nonneg hr.le, hc, hc]; ring
    · simp only [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hmem.1 h')), zero_mul, mul_zero]
  · unfold massEnt
    have h1 : (∫ v, f v * Real.log (f v)) = dens f * ∫ w, Real.log (f (V + r • w)) * g w := by
      rw [hgdef, ← integral_rescale hρ V hr fun v => Real.log (f v)]
      exact integral_congr_ae (ae_of_all _ fun v => mul_comm _ _)
    have h2 : (∫ w, Real.log (f (V + r • w)) * g w) = (Real.log (dens f) - 3 * Real.log r) + ∫ w, g w * Real.log (g w) := by
      have h3 : ∀ w, Real.log (f (V + r • w)) * g w = (Real.log (dens f) - 3 * Real.log r) * g w + g w * Real.log (g w) := by
        intro w
        have hgw : g w = (dens f)⁻¹ * r ^ 3 * f (V + r • w) := rfl
        rcases (hf.nonneg (V + r • w)).eq_or_lt with h0 | h0
        · rw [hgw, ← h0]; simp
        · have h4 : Real.log (g w) = -Real.log (dens f) + 3 * Real.log r + Real.log (f (V + r • w)) := by
            rw [hgw, Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow]
            norm_num
          rw [h4]; ring
      simp_rw [h3]
      rw [integral_add (hgi.const_mul _) (PressAux.vf_log hn.fin), integral_const_mul, hg1, mul_one]
    rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
    ring

/-- **Lemma 10.1 (ii).** Let the gas produce little entropy in the units of its bulk, `𝔇(g) ≤ R^{-16}`, and let `a`, `U`, `θ_M` be the
parameters of the Maxwellian in Lemma 7.6, and `p_b = ρ r_b² θ_M`. Then `𝖹` is at least the good term, plus `ρ σ_b`, up to a small error,
and `|σ_b| ≤ C ρ r_b² (𝔇(g)^{1/2} + 𝖭)`. -/
theorem press_little (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ η > (0 : ℝ), ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (1 : ℝ), ∀ N : ℕ, ∃ CN ≥ (1 : ℝ), ∀ (τb θb Rc : ℝ), m ≤ τb → τb ≤ B → m ≤ θb → θb ≤ B →
      R₀ ≤ Rc → ∀ f : Vec3 → ℝ, VelFin f → 0 < dens f → entProd (bulkScale f) ≤ ENNReal.ofReal (Rc ^ 16)⁻¹ →
        ∀ (a : ℝ) (U : Vec3) (θM : ℝ), natDist a U θM ≤ η → SameMoments Rc (bulkScale f) (maxwellian a U θM) →
          dens f * (θb / τb) * (psiF (dens f * bulkRadius f ^ 2 * θM / (θb / τb)) + 5 / 3 * psiF (τb⁻¹ / dens f)) +
              dens f * bulkStress Rc f U -
              C * dens f * (1 + dens f * bulkRadius f ^ 2) * ((entProd (bulkScale f)).toReal + CN * (Rc ^ N)⁻¹) ≤
            pressZ τb (Real.log τb + 3 / 2 * Real.log θb) f ∧
          |bulkStress Rc f U| ≤
            C * dens f * bulkRadius f ^ 2 * (Real.sqrt (entProd (bulkScale f)).toReal + CN * (Rc ^ N)⁻¹) := by
  obtain ⟨η, hη, R₀, hR₀, C, hC, hcore⟩ := PressAux.little_core H
  have hB0 : 0 < B := by linarith
  have hBm0 : 0 < B / m := by positivity
  refine ⟨η, hη, R₀, hR₀, C * (1 + B / m), one_le_mul_of_one_le_of_one_le hC (by linarith), fun N => ?_⟩
  obtain ⟨CN, hCN, hcore⟩ := hcore N
  refine ⟨CN, hCN, ?_⟩
  intro τb θb Rc hτ1 hτ2 hθ1 hθ2 hRc f hf hρ hD a U θM hdist hS
  have hr := bulkRadius_pos hf.nonneg hρ
  obtain ⟨hθM, c1, c2, c3⟩ := hcore Rc hRc _ (isNormal_bulkScale hf hρ) hD a U θM hdist hS
  obtain ⟨u1, u2, u3⟩ := pr_units hf hρ Rc U
  have hτ : 0 < τb := by linarith
  have hθ : 0 < θb := by linarith
  have hz := pressZ_eq hf hρ hτ hθ
  simp only at hz
  set ρ := dens f with hρd
  set r := bulkRadius f with hrd
  set D := (entProd (bulkScale f)).toReal with hDd
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hRc0 : 0 < Rc := by linarith
  set E := D + CN * (Rc ^ N)⁻¹ with hE
  have hE0 : 0 ≤ E := by positivity
  set σ := ∫ w in Metric.closedBall (0 : Vec3) Rc, ((w 0 - U 0) ^ 2 - ‖w - U‖ ^ 2 / 3) * bulkScale f w with hσ
  have hBm : 0 < B / m := by positivity
  constructor
  · set pb := θb / τb with hpb
    have hpb0 : 0 < pb := by positivity
    have hpbB : pb ≤ B / m := by rw [hpb]; gcongr
    set q := ρ * r ^ 2 * θM with hq
    have hq0 : 0 < q := by positivity
    set sb := -Real.log ρ + 3 * Real.log r + 3 / 2 * Real.log θM with hsb
    have hlog : Real.log q = 5 / 3 * Real.log ρ + 2 / 3 * sb := by
      rw [hq, Real.log_mul (by positivity) hθM.ne', Real.log_mul hρ.ne' (by positivity), Real.log_pow, hsb]
      push_cast; ring
    have hgood := pr_psi hρ hτ hθ hq0 hlog
    rw [← hpb] at hgood
    have hs : massEnt f - sb ≤ C * E := by rw [u3, hsb]; linarith
    have hP : ρ * r ^ 2 * σ + q - ρ * r ^ 2 * (C * E) ≤ dirPres f := by
      rw [u1, hq]
      have h1 : 0 ≤ ρ * r ^ 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left c2 h1
      linarith
    have e1 : ρ * pb * (psiF (q / pb) + 5 / 3 * psiF (τb⁻¹ / ρ)) = ρ * (pb * (psiF (q / pb) + 5 / 3 * psiF (τb⁻¹ / ρ))) := by ring
    rw [hz, e1, ← hgood, u2]
    have h3 : 2 / 3 * pb * (massEnt f - sb) ≤ B / m * (C * E) := by
      calc 2 / 3 * pb * (massEnt f - sb) ≤ 2 / 3 * pb * (C * E) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ ≤ 1 * (B / m) * (C * E) := by gcongr; norm_num
        _ = _ := by ring
    have h4 : ρ * r ^ 2 * (C * E) + B / m * (C * E) ≤ C * (1 + B / m) * (1 + ρ * r ^ 2) * E := by
      have h5 : 0 ≤ C * E := by positivity
      have h6 : 0 ≤ B / m * (ρ * r ^ 2) * (C * E) := by positivity
      have h7 : C * (1 + B / m) * (1 + ρ * r ^ 2) * E = C * E + ρ * r ^ 2 * (C * E) + B / m * (C * E) + B / m * (ρ * r ^ 2) * (C * E) := by
        ring
      rw [h7]; linarith
    have h8 : C * (1 + B / m) * ρ * (1 + ρ * r ^ 2) * E = ρ * (C * (1 + B / m) * (1 + ρ * r ^ 2) * E) := by ring
    rw [h8, ← mul_add, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    linarith
  · rw [u2, abs_mul, abs_of_pos (by positivity : 0 < ρ * r ^ 2)]
    have h5 : 0 ≤ √D + CN * (Rc ^ N)⁻¹ := by positivity
    calc ρ * r ^ 2 * |σ| ≤ ρ * r ^ 2 * (C * (√D + CN * (Rc ^ N)⁻¹)) := by gcongr
      _ = C * 1 * ρ * r ^ 2 * (√D + CN * (Rc ^ N)⁻¹) := by ring
      _ ≤ _ := by gcongr; linarith

end GasFollowsEuler
