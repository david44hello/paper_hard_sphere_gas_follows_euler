-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMixed

public import GasFollowsEuler.Steps.TwoNear

public import GasFollowsEuler.Steps.ChangeRef

public import GasFollowsEuler.Steps.TwoMacroAux

public import GasFollowsEuler.Steps.TwoMacroStress

import Mathlib.Tactic

@[expose] public section

/-!
# The macroscopic terms (Section 8.2, Lemma 8.3)

First the bounds (8.6) and (8.7) for the moments of a gas by its entropy relative to a Maxwellian with parameters in a box. They
hold for every state in the box, and other sections can use them too. Then the bound for the macroscopic terms `𝖡` at one point: `y'` is the mass
coordinate of the gas at the point `(t, x)` and `g` its velocity distribution there.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The moments and the entropy -/

/-- The entropy at a point is a true integral: its integrand is integrable for every `g` with a finite norm. -/
theorem integrable_velEnt {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) {g : Vec3 → ℝ} (hg : VelFin g) :
    Integrable (fun v => relDensity (g v) (S.gas v)) ∧ 0 ≤ velEnt g S.gas ∧
      ENNReal.ofReal (velEnt g S.gas) = ∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v)) :=
  velEnt_facts hm hS hg

/-- (8.6): the moments. The constant depends only on the box. -/
theorem moment_le {m B : ℝ} (hm : 0 < m) :
    ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g →
      wInt 2 (fun v => g v - S.gas v) ≤ K * (velEnt g S.gas + Real.sqrt (velEnt g S.gas)) ∧
      (∫ v, ang v ^ 2 * g v) ≤ K * (1 + velEnt g S.gas) ∧
      ∀ R ≥ (0 : ℝ), (∫ v in {v : Vec3 | R ≤ ‖v‖}, ang v ^ 2 * g v) ≤
        K * velEnt g S.gas + K * Real.exp (-(K⁻¹ * R ^ 2)) := by
  obtain ⟨K₁, hK₁, h1⟩ := wInt_le (B := B) hm
  obtain ⟨K₃, hK₃, h3⟩ := tail_le (B := B) hm
  obtain ⟨A, hA, hAb⟩ := SFlow.box_gas_le (m := m) (B := max 1 B) hm (le_max_left _ _) 6 (by norm_num)
  set I := ∫ v : Vec3, ang v ^ (-(4 : ℝ)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _
  have hAI : 0 ≤ A * I := by positivity
  refine ⟨K₃ + 2 * K₁ + A * I, by linarith, fun S hS g hg => ?_⟩
  have hρ := SFlow.inBox_ρ_pos hm hS
  have hθ := SFlow.inBox_θ_pos hm hS
  obtain ⟨-, e0, -⟩ := velEnt_facts hm hS hg
  have hw := h1 S hS g hg
  have ht := h3 S hS g hg
  set e := velEnt g S.gas
  have hq := Real.sqrt_nonneg e
  have hqq := Real.sq_sqrt e0
  refine ⟨hw.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), ?_, fun R hR => (ht R hR).trans ?_⟩
  · have h4 := diff_le_wInt hρ hθ hg (φ := fun v => ang v ^ 2) (ec_ang_meas.pow_const 2) zero_le_one
      (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])
    rw [one_mul] at h4
    have h5 : (∫ v, ang v ^ 2 * S.gas v) ≤ A * I := by
      rw [hI, ← integral_const_mul]
      refine integral_mono (velFin_int (velFin_gas hρ hθ) (ec_ang_meas.pow_const 2) zero_le_one
        (fun v => by rw [one_mul, abs_of_nonneg (sq_nonneg _)])) ((integrable_ang_rpow_neg (by norm_num)).const_mul A) fun v => ?_
      have h6 := hAb S (inBox_max hS) v
      have h7 := Real.rpow_pos_of_pos (ang_pos v) 4
      have h8 : ang v ^ (6 : ℝ) = ang v ^ (4 : ℝ) * ang v ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add (ang_pos v)]; norm_num
      simp only
      rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ h7]
      calc ang v ^ 2 * S.gas v * ang v ^ (4 : ℝ) = ang v ^ (6 : ℝ) * S.gas v := by rw [h8]; ring
        _ ≤ A := h6
    have h9 := (abs_le.mp h4).2
    have h10 : Real.sqrt e ≤ 1 + e := by nlinarith [sq_nonneg (Real.sqrt e - 1)]
    have h11 : K₁ * (e + Real.sqrt e) ≤ 2 * K₁ * (1 + e) := by nlinarith
    nlinarith
  · have hle : K₃ ≤ K₃ + 2 * K₁ + A * I := by linarith
    have hK30 : 0 < K₃ := by linarith
    refine add_le_add (mul_le_mul_of_nonneg_right hle e0) (mul_le_mul hle (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith))
    have := mul_le_mul_of_nonneg_right (inv_anti₀ hK30 hle) (sq_nonneg R)
    linarith

/-- A gas that is near the reference: density, mean velocity, temperature, and the radius and the center of the bulk. -/
theorem near_params {m B : ℝ} (hm : 0 < m) :
    ∃ κ₀ ∈ Ioo (0 : ℝ) 1, ∃ K ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ g : Vec3 → ℝ, VelFin g → velEnt g S.gas < κ₀ →
      (K⁻¹ ≤ dens g ∧ dens g ≤ K) ∧ (K⁻¹ ≤ bulkRadius g ∧ bulkRadius g ≤ K) ∧ ‖bulkCenter g‖ ≤ K ∧
      (K⁻¹ ≤ tempV g ∧ tempV g ≤ K) ∧
      |dens g - S.ρ| + ‖meanV g - S.u • e1‖ + |tempV g - S.θ| ≤ K * Real.sqrt (velEnt g S.gas) := by
  obtain ⟨B', hB'⟩ : ∃ B', B' = max 1 B := ⟨_, rfl⟩
  have hB1 : 1 ≤ B' := by rw [hB']; exact le_max_left _ _
  have hB0 : 0 < B' := by linarith
  obtain ⟨K₁, hK₁, h1⟩ := wInt_le (B := B) hm
  obtain ⟨A, hA, hAb⟩ := SFlow.box_gas_le (m := m) (B := B') hm hB1 0 le_rfl
  have hK0 : 0 < K₁ := by linarith
  set δ := min 1 (m / 16) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδm : δ ≤ m / 16 := min_le_right _ _
  set κ₀ := min (1 / 2) ((δ / (2 * K₁)) ^ 2) with hκ
  have hκ0 : 0 < κ₀ := lt_min (by norm_num) (by positivity)
  -- the constants
  set E₀ := 3 * B' ^ 2 + 2 * (1 + B' ^ 2) with hE₀
  have hE0 : 0 < E₀ := by positivity
  set r₀ := Real.sqrt (8 * E₀ / m) with hr₀
  have hr0 : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr0s : r₀ ^ 2 = 8 * E₀ / m := Real.sq_sqrt (by positivity)
  set V₁ := (volume (Metric.ball (0 : Vec3) 1)).toReal with hV₁
  have hV1 : 0 < V₁ := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set r₁ := min 1 (m / (4 * (A * V₁))) with hr₁
  have hr1 : 0 < r₁ := lt_min one_pos (by positivity)
  set K₂ := 2 * (1 + B') / m with hK₂
  set K₃ := (2 * (1 + B' ^ 2) + 3 * B' + 2 * B' * K₂ ^ 2) / m with hK₃
  have hK20 : 0 ≤ K₂ := by positivity
  have hK30 : 0 ≤ K₃ := by positivity
  set θ₁ := m / 2 with hθ₁
  -- how small the entropy has to be for the temperature
  set κ₁ := min κ₀ ((m / (2 * (K₃ + 1) * (2 * K₁))) ^ 2) with hκ₁
  have hκ1 : 0 < κ₁ := lt_min hκ0 (by positivity)
  set K := 1 + 2 / m + 2 * B' + r₀ + r₁⁻¹ + (2 * r₀ + B') + (B' + m) + (1 + K₂ + K₃) * (2 * K₁) with hK
  have hr1i : 0 < r₁⁻¹ := inv_pos.mpr hr1
  have h2m : 0 < 2 / m := by positivity
  have hKp : 0 < (1 + K₂ + K₃) * (2 * K₁) := by positivity
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have hKpos : 0 < K := by linarith
  have hKi : ∀ a : ℝ, 0 < a → a⁻¹ ≤ K → K⁻¹ ≤ a := fun a ha h => (inv_le_comm₀ ha hKpos).mp h
  refine ⟨κ₁, ⟨hκ1, lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)⟩, K, hK1, fun S hS g hg he => ?_⟩
  have hS' : S.InBox m B' := by rw [hB']; exact inBox_max hS
  have hρS := SFlow.inBox_ρ_pos hm hS
  have hθS := SFlow.inBox_θ_pos hm hS
  obtain ⟨-, e0, -⟩ := velEnt_facts hm hS hg
  have hw := h1 S hS g hg
  have d1 := diff_le_wInt hρS hθS hg (φ := fun _ => 1) measurable_const zero_le_one one_ang
  have d2 := diff_le_wInt hρS hθS hg (φ := fun v => ‖v - S.u • e1‖ ^ 2) (by fun_prop) (by positivity) (centered_ang S.u)
  simp only [one_mul] at d1
  change |dens g - dens S.gas| ≤ _ at d1
  rw [SFlow.dens_gas hθS] at d1
  rw [gas_energy hθS] at d2
  set e := velEnt g S.gas
  set w := wInt 2 (fun v => g v - S.gas v) with hwd
  set E := ∫ v, ‖v - S.u • e1‖ ^ 2 * g v with hE
  have hw0 : 0 ≤ w := integral_nonneg fun v => mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) (abs_nonneg _)
  -- the size of `w`
  set q := Real.sqrt e with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg e
  have he1 : e < κ₀ := he.trans_le (min_le_left _ _)
  have hq1 : q ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by
    have := he1.trans_le (min_le_left _ _ : κ₀ ≤ 1 / 2); linarith⟩
  have hqq : q ^ 2 = e := Real.sq_sqrt e0
  have heq' : e ≤ q := by rw [← hqq]; exact mac_sq_le hq0 hq1
  have hwq : w ≤ 2 * K₁ * q := hw.trans (mac_two hK0.le heq')
  have hqs : ∀ a : ℝ, 0 ≤ a → e < a ^ 2 → q ≤ a := fun a ha h =>
    Real.sqrt_le_iff.mpr ⟨ha, h.le⟩
  have hwδ : w ≤ δ := by
    have h2 := hqs (δ / (2 * K₁)) (by positivity) (he1.trans_le (min_le_right _ _))
    calc w ≤ 2 * K₁ * q := hwq
      _ ≤ 2 * K₁ * (δ / (2 * K₁)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ := by field_simp
  have hwm : w ≤ m / 16 := hwδ.trans hδm
  have hw1 : w ≤ 1 := hwδ.trans hδ1
  obtain ⟨a1, a2⟩ := abs_le.mp d1
  have hρl : m / 2 ≤ dens g := by linarith [hS.1]
  have hρ0 : 0 < dens g := by linarith
  have hρu : dens g ≤ 2 * B' := by linarith [hS'.2.1]
  have hu : S.u ^ 2 ≤ B' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hS'.2.2.1 2
  have hu1 : ‖S.u • e1‖ ≤ B' := by
    rw [norm_smul, EntAux.e1_norm, mul_one, Real.norm_eq_abs]; exact hS'.2.2.1
  have d2' : |E - 3 * S.ρ * S.θ| ≤ 2 * (1 + B' ^ 2) * w := d2.trans (by gcongr)
  obtain ⟨b1, b2⟩ := abs_le.mp d2'
  -- the mean velocity
  have hmv : ‖meanV g - S.u • e1‖ ≤ K₂ * w := by
    obtain ⟨p, hp, W, hW, h⟩ := hg.adm
    obtain ⟨p', hp', W', hW', h'⟩ := (velFin_gas hρS hθS).adm
    have i1 : Integrable g := (ec_moments hp (by linarith) h).1
    have i1' : Integrable S.gas := (ec_moments hp' (by linarith) h').1
    have i2 := EntAux.smul_int hp (by linarith) h
    have i2' := EntAux.smul_int hp' (by linarith) h'
    have h2 : dens g • (meanV g - S.u • e1) = ∫ v, (g v - S.gas v) • (v - S.u • e1) := by
      have e1' : (fun v => (g v - S.gas v) • (v - S.u • e1)) =
          fun v => (g v • v - g v • (S.u • e1)) - (S.gas v • v - S.gas v • (S.u • e1)) := by
        funext v; rw [sub_smul, smul_sub, smul_sub]
      have j1 : Integrable fun v => g v • v - g v • (S.u • e1) := i2.sub (i1.smul_const _)
      have j2 : Integrable fun v => S.gas v • v - S.gas v • (S.u • e1) := i2'.sub (i1'.smul_const _)
      rw [e1', integral_sub j1 j2, integral_sub i2 (i1.smul_const _), integral_sub i2' (i1'.smul_const _),
        integral_smul_const, integral_smul_const]
      have h3 : ∫ v, S.gas v • v = S.ρ • (S.u • e1) := integral_maxwellian_smul hθS _
      have h4 : ∫ v, S.gas v = S.ρ := integral_maxwellian hθS _
      rw [h3, h4, sub_self, sub_zero, smul_sub]
      unfold meanV
      rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
      rfl
    have h5 : ‖∫ v, (g v - S.gas v) • (v - S.u • e1)‖ ≤ (1 + B') * w := by
      rw [hwd, wInt_two, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((ang_sq_diff_int hρS hθS hg).const_mul _) (Eventually.of_forall fun v => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have h6 : ‖v - S.u • e1‖ ≤ (1 + B') * ang v ^ 2 := mac_norm_le hB0.le hS'.2.2.1 v
      calc |g v - S.gas v| * ‖v - S.u • e1‖ ≤ |g v - S.gas v| * ((1 + B') * ang v ^ 2) :=
            mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
        _ = _ := by ring
    rw [← h2, norm_smul, Real.norm_of_nonneg hρ0.le] at h5
    have h6 : m / 2 * ‖meanV g - S.u • e1‖ ≤ (1 + B') * w := (mul_le_mul_of_nonneg_right hρl (norm_nonneg _)).trans h5
    calc ‖meanV g - S.u • e1‖ = 2 / m * (m / 2 * ‖meanV g - S.u • e1‖) := by field_simp
      _ ≤ 2 / m * ((1 + B') * w) := mul_le_mul_of_nonneg_left h6 h2m.le
      _ = _ := by rw [hK₂]; ring
  -- the temperature
  have hsplit := energy_split hg hρ0 (S.u • e1)
  rw [← hE] at hsplit
  set N := ‖meanV g - S.u • e1‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hNsq : dens g * N ^ 2 ≤ 2 * B' * K₂ ^ 2 * w := by
    have h2 : N ^ 2 ≤ (K₂ * w) ^ 2 := pow_le_pow_left₀ hN0 hmv 2
    have h3 : (K₂ * w) ^ 2 ≤ K₂ ^ 2 * w := by
      have : w ^ 2 ≤ w := mac_sq_le hw0 hw1
      calc (K₂ * w) ^ 2 = K₂ ^ 2 * w ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (sq_nonneg _)
    calc dens g * N ^ 2 ≤ 2 * B' * (K₂ ^ 2 * w) := mul_le_mul hρu (h2.trans h3) (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hNsq0 : 0 ≤ dens g * N ^ 2 := by positivity
  have htemp : |tempV g - S.θ| ≤ K₃ * w := by
    have h2 : 3 * dens g * (tempV g - S.θ) = (E - 3 * S.ρ * S.θ) - dens g * N ^ 2 - 3 * S.θ * (dens g - S.ρ) := by
      rw [hsplit]; ring
    have h3 : |3 * dens g * (tempV g - S.θ)| ≤ (2 * (1 + B' ^ 2) + 3 * B' + 2 * B' * K₂ ^ 2) * w := by
      rw [h2]
      have h4 : |3 * S.θ * (dens g - S.ρ)| ≤ 3 * B' * w := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * S.θ)]
        exact mul_le_mul (by linarith [hS'.2.2.2.2]) d1 (abs_nonneg _) (by positivity)
      have h5 : (2 * (1 + B' ^ 2) + 3 * B' + 2 * B' * K₂ ^ 2) * w = 2 * (1 + B' ^ 2) * w + 2 * B' * K₂ ^ 2 * w + 3 * B' * w := by ring
      rw [h5]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add d2' ?_)) h4)
      rw [abs_of_nonneg hNsq0]; exact hNsq
    rw [abs_mul, abs_of_pos (by positivity : 0 < 3 * dens g)] at h3
    have h5 : m * |tempV g - S.θ| ≤ 3 * dens g * |tempV g - S.θ| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    rw [hK₃, div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  have htw : K₃ * w ≤ m / 2 := by
    have h2 := hqs (m / (2 * (K₃ + 1) * (2 * K₁))) (by positivity) (he.trans_le (min_le_right _ _))
    calc K₃ * w ≤ (K₃ + 1) * (2 * K₁ * q) := mul_le_mul (by linarith) hwq hw0 (by linarith)
      _ ≤ (K₃ + 1) * (2 * K₁ * (m / (2 * (K₃ + 1) * (2 * K₁)))) := by gcongr
      _ = m / 2 := by field_simp
  obtain ⟨t1, t2⟩ := abs_le.mp htemp
  -- the radius of the bulk from above
  have hEle : E ≤ E₀ := by
    have h2 : S.ρ * S.θ ≤ B' ^ 2 := by
      rw [sq]; exact mul_le_mul hS'.2.1 hS'.2.2.2.2 hθS.le hB0.le
    have h3 : 2 * (1 + B' ^ 2) * w ≤ 2 * (1 + B' ^ 2) * 1 := mul_le_mul_of_nonneg_left hw1 (by positivity)
    have h4 : 3 * S.ρ * S.θ = 3 * (S.ρ * S.θ) := by ring
    rw [hE₀]; linarith
  obtain ⟨p, hp, W, hW, hadm⟩ := hg.adm
  have ig : Integrable g := (ec_moments hp (by linarith) hadm).1
  have iE : Integrable fun v => ‖v - S.u • e1‖ ^ 2 * g v :=
    velFin_int hg (by fun_prop) (by positivity) (centered_ang S.u)
  have hfull : IsFull g (S.u • e1) r₀ := by
    unfold IsFull
    have hBm : MeasurableSet (Metric.closedBall (S.u • e1) r₀) := Metric.isClosed_closedBall.measurableSet
    have h2 := integral_add_compl hBm ig
    have h3 : r₀ ^ 2 * (∫ v in (Metric.closedBall (S.u • e1) r₀)ᶜ, g v) ≤ E := by
      rw [← integral_const_mul]
      calc (∫ v in (Metric.closedBall (S.u • e1) r₀)ᶜ, r₀ ^ 2 * g v) ≤
            ∫ v in (Metric.closedBall (S.u • e1) r₀)ᶜ, ‖v - S.u • e1‖ ^ 2 * g v := by
              refine setIntegral_mono_on (ig.const_mul _).integrableOn iE.integrableOn hBm.compl fun v hv => ?_
              refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le ?_ 2) (hg.nonneg v)
              rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at hv
              exact hv.le
        _ ≤ E := setIntegral_le_integral iE (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v))
    have h4 : (∫ v in (Metric.closedBall (S.u • e1) r₀)ᶜ, g v) ≤ m / 8 := by
      have h5 : r₀ ^ 2 * (∫ v in (Metric.closedBall (S.u • e1) r₀)ᶜ, g v) ≤ r₀ ^ 2 * (m / 8) := by
        refine h3.trans (hEle.trans (le_of_eq ?_))
        rw [hr0s]; field_simp
      exact le_of_mul_le_mul_left h5 (by positivity)
    have h6 : ∫ v, g v = dens g := rfl
    rw [h6] at h2
    linarith
  have hrb : bulkRadius g ≤ r₀ := bulkRadius_le hr0.le hfull
  have hrb0 : 0 < bulkRadius g := bulkRadius_pos hg.nonneg hρ0
  have hcent := isFull_bulkCenter hg.nonneg hρ0
  -- the radius of the bulk from below
  have hrl : r₁ ≤ bulkRadius g := by
    by_contra hlt
    push Not at hlt
    set r := bulkRadius g with hr
    have hBm : MeasurableSet (Metric.closedBall (bulkCenter g) r) := Metric.isClosed_closedBall.measurableSet
    have hvol : volume (Metric.closedBall (bulkCenter g) r) = ENNReal.ofReal (r ^ 3 * V₁) := by
      rw [Measure.addHaar_closedBall _ _ hrb0.le, hV₁, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      congr 3
      simp [Vec3]
    have iS : Integrable S.gas := by
      obtain ⟨p', hp', W', hW', h'⟩ := (velFin_gas hρS hθS).adm
      exact (ec_moments hp' (by linarith) h').1
    have h2 : (∫ v in Metric.closedBall (bulkCenter g) r, S.gas v) ≤ A * (r ^ 3 * V₁) := by
      calc (∫ v in Metric.closedBall (bulkCenter g) r, S.gas v) ≤ ∫ v in Metric.closedBall (bulkCenter g) r, A := by
            refine setIntegral_mono_on iS.integrableOn (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)) hBm fun v _ => ?_
            have := hAb S hS' v
            rwa [Real.rpow_zero, one_mul] at this
        _ = _ := by
            rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
    have h3 : (∫ v in Metric.closedBall (bulkCenter g) r, g v) ≤ (∫ v in Metric.closedBall (bulkCenter g) r, S.gas v) + w := by
      have h4 : (∫ v in Metric.closedBall (bulkCenter g) r, g v) - (∫ v in Metric.closedBall (bulkCenter g) r, S.gas v) =
          ∫ v in Metric.closedBall (bulkCenter g) r, (g v - S.gas v) := (integral_sub ig.integrableOn iS.integrableOn).symm
      have h5 : (∫ v in Metric.closedBall (bulkCenter g) r, (g v - S.gas v)) ≤ w := by
        rw [hwd, wInt_two]
        calc (∫ v in Metric.closedBall (bulkCenter g) r, (g v - S.gas v)) ≤
              ∫ v in Metric.closedBall (bulkCenter g) r, ang v ^ 2 * |g v - S.gas v| := by
                refine setIntegral_mono_on (ig.sub iS).integrableOn (ang_sq_diff_int hρS hθS hg).integrableOn hBm fun v _ => ?_
                calc g v - S.gas v ≤ |g v - S.gas v| := le_abs_self _
                  _ ≤ _ := le_mul_of_one_le_left (abs_nonneg _) (one_le_ang_sq v)
          _ ≤ _ := setIntegral_le_integral (ang_sq_diff_int hρS hθS hg)
              (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (abs_nonneg _))
      linarith
    have h6 : 3 / 4 * dens g ≤ ∫ v in Metric.closedBall (bulkCenter g) r, g v := hcent
    have h7 : r ^ 3 ≤ r := by
      have hr1' : r ≤ 1 := hlt.le.trans (min_le_left _ _)
      exact pow_le_of_le_one hrb0.le hr1' three_ne_zero
    have h8 : A * (r ^ 3 * V₁) < m / 4 := by
      have h9 : r < m / (4 * (A * V₁)) := hlt.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h9
      have h10 : A * (r ^ 3 * V₁) ≤ A * V₁ * r := by
        calc A * (r ^ 3 * V₁) = A * V₁ * r ^ 3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
      linarith
    linarith
  -- the center of the bulk
  have hcen : ‖bulkCenter g‖ ≤ 2 * r₀ + B' := by
    have hBm : MeasurableSet (Metric.closedBall (bulkCenter g) (bulkRadius g)) := Metric.isClosed_closedBall.measurableSet
    have hBm' : MeasurableSet (Metric.closedBall (S.u • e1) r₀) := Metric.isClosed_closedBall.measurableSet
    by_cases hdis : Disjoint (Metric.closedBall (bulkCenter g) (bulkRadius g)) (Metric.closedBall (S.u • e1) r₀)
    · exfalso
      have h2 := setIntegral_union hdis hBm' ig.integrableOn ig.integrableOn
      have h3 := setIntegral_le_integral (s := Metric.closedBall (bulkCenter g) (bulkRadius g) ∪ Metric.closedBall (S.u • e1) r₀)
        ig (Eventually.of_forall hg.nonneg)
      have h4 : 3 / 4 * dens g ≤ ∫ v in Metric.closedBall (bulkCenter g) (bulkRadius g), g v := hcent
      have h5 : 3 / 4 * dens g ≤ ∫ v in Metric.closedBall (S.u • e1) r₀, g v := hfull
      have h6 : ∫ v, g v = dens g := rfl
      rw [h2, h6] at h3
      linarith
    · rw [Set.not_disjoint_iff] at hdis
      obtain ⟨v, v1, v2⟩ := hdis
      rw [Metric.mem_closedBall, dist_eq_norm] at v1 v2
      have h2 : bulkCenter g = (v - S.u • e1) - (v - bulkCenter g) + S.u • e1 := by abel
      calc ‖bulkCenter g‖ = ‖(v - S.u • e1) - (v - bulkCenter g) + S.u • e1‖ := by rw [← h2]
        _ ≤ ‖v - S.u • e1‖ + ‖v - bulkCenter g‖ + ‖S.u • e1‖ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ _ := by linarith
  refine ⟨⟨hKi _ hρ0 ?_, ?_⟩, ⟨hKi _ hrb0 ?_, ?_⟩, ?_, ⟨hKi _ ?_ ?_, ?_⟩, ?_⟩
  · calc (dens g)⁻¹ ≤ (m / 2)⁻¹ := inv_anti₀ (by positivity) hρl
      _ = 2 / m := inv_div _ _
      _ ≤ K := by rw [hK]; linarith
  · rw [hK]; linarith
  · calc (bulkRadius g)⁻¹ ≤ r₁⁻¹ := inv_anti₀ hr1 hrl
      _ ≤ K := by rw [hK]; linarith
  · rw [hK]; linarith
  · rw [hK]; linarith
  · linarith [hS.2.2.2.1]
  · calc (tempV g)⁻¹ ≤ (m / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith [hS.2.2.2.1])
      _ = 2 / m := inv_div _ _
      _ ≤ K := by rw [hK]; linarith
  · rw [hK]; linarith [hS'.2.2.2.2]
  · calc |dens g - S.ρ| + N + |tempV g - S.θ| ≤ w + K₂ * w + K₃ * w := by linarith
      _ = (1 + K₂ + K₃) * w := by ring
      _ ≤ (1 + K₂ + K₃) * (2 * K₁ * q) := mul_le_mul_of_nonneg_left hwq (by linarith)
      _ = (1 + K₂ + K₃) * (2 * K₁) * q := by ring
      _ ≤ K * q := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hq0

/-! ### The macroscopic terms at one point -/

end GasFollowsEuler
