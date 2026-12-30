-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import BoltzmannRelaxation.Proofs.PartB_L1

import Mathlib.Tactic

@[expose] public section

/-!
# Examples

Concrete objects that satisfy the hypotheses of the main theorems, so that no theorem speaks about an empty class: a constant
gas, a rarefaction wave between two different states, a disturbance with a vacuum, a smooth flow that is not constant, the
datum of an expanding flow, and a datum of two streams that is far from every Maxwellian.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Moments -/

private lemma e1_norm_Examples : ‖e1‖ = 1 := by simp [e1, stdBasis]

private lemma e1_apply_zero : e1 0 = 1 := by simp [e1, stdBasis]

private lemma measurable_maxwellian (ρ θ : ℝ) (u : Vec3) : Measurable (maxwellian ρ u θ) := by
  unfold maxwellian
  fun_prop

/-- `g` has the moments `a = ∫ g dv`, `b = ∫ v g dv` and `c = ∫ |v|² g dv`. -/
private structure Mom (g : Vec3 → ℝ) (a : ℝ) (b : Vec3) (c : ℝ) : Prop where
  i0 : Integrable g volume
  i1 : Integrable (fun v => g v • v) volume
  i2 : Integrable (fun v => ‖v‖ ^ 2 * g v) volume
  m0 : ∫ v, g v = a
  m1 : ∫ v, g v • v = b
  m2 : ∫ v, ‖v‖ ^ 2 * g v = c

private lemma integral_three {A B C : Vec3 → ℝ} (hA : Integrable A volume) (hB : Integrable B volume)
    (hC : Integrable C volume) (k : ℝ) :
    ∫ v, (A v - 2 * B v + k * C v) = (∫ v, A v) - 2 * (∫ v, B v) + k * ∫ v, C v := by
  have h1 : ∫ v, (A v - 2 * B v + k * C v) = (∫ v, (A v - 2 * B v)) + ∫ v, k * C v :=
    integral_add (hA.sub (hB.const_mul 2)) (hC.const_mul k)
  have h2 : ∫ v, (A v - 2 * B v) = (∫ v, A v) - ∫ v, 2 * B v := integral_sub hA (hB.const_mul 2)
  rw [h1, h2, integral_const_mul, integral_const_mul]

private lemma Mom.comb {g g' : Vec3 → ℝ} {a a' c c' : ℝ} {b b' : Vec3} (h : Mom g a b c) (h' : Mom g' a' b' c')
    (s t : ℝ) : Mom (fun v => s * g v + t * g' v) (s * a + t * a') (s • b + t • b') (s * c + t * c') := by
  have e1' : (fun v : Vec3 => (s * g v + t * g' v) • v) = fun v => s • (g v • v) + t • (g' v • v) := by
    funext v; module
  have e2' : (fun v : Vec3 => ‖v‖ ^ 2 * (s * g v + t * g' v)) =
      fun v => s * (‖v‖ ^ 2 * g v) + t * (‖v‖ ^ 2 * g' v) := by
    funext v; ring
  refine ⟨(h.i0.const_mul s).add (h'.i0.const_mul t), ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1']; exact (h.i1.smul s).add (h'.i1.smul t)
  · rw [e2']; exact (h.i2.const_mul s).add (h'.i2.const_mul t)
  · rw [integral_add (h.i0.const_mul s) (h'.i0.const_mul t), integral_const_mul, integral_const_mul, h.m0, h'.m0]
  · have h3 : ∫ v, (s • (g v • v) + t • (g' v • v)) = (∫ v, s • (g v • v)) + ∫ v, t • (g' v • v) :=
      integral_add (h.i1.smul s) (h'.i1.smul t)
    rw [e1', h3, integral_smul, integral_smul, h.m1, h'.m1]
  · rw [e2', integral_add (h.i2.const_mul s) (h'.i2.const_mul t), integral_const_mul, integral_const_mul, h.m2, h'.m2]

private lemma integrable_sq_maxwellian {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u : Vec3) :
    Integrable (fun v => ang v ^ 2 * maxwellian ρ u θ v) volume := by
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound 6 ρ θ u (by norm_num) hρ hθ
  have hm : Measurable (fun v : Vec3 => ang v ^ 2 * maxwellian ρ u θ v) := by
    unfold ang angR maxwellian
    fun_prop
  refine ((integrable_ang_rpow_neg (α := 4) (by norm_num)).const_mul K).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  have ha := ang_pos v
  have hM := maxwellian_pos hρ hθ u v
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 : ang v ^ 2 = ang v ^ (6 : ℝ) * ang v ^ (-4 : ℝ) := by
    rw [← Real.rpow_add ha, show (6 : ℝ) + -4 = 2 by norm_num, Real.rpow_two]
  calc ang v ^ 2 * maxwellian ρ u θ v = (ang v ^ (6 : ℝ) * maxwellian ρ u θ v) * ang v ^ (-4 : ℝ) := by rw [h2]; ring
    _ ≤ K * ang v ^ (-4 : ℝ) := mul_le_mul_of_nonneg_right (hb v) (Real.rpow_pos_of_pos ha _).le

private lemma mom_maxwellian {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (u : Vec3) :
    Mom (maxwellian ρ u θ) ρ (ρ • u) (ρ * (‖u‖ ^ 2 + 3 * θ)) := by
  have hi := integrable_sq_maxwellian hρ hθ u
  have hmeas := measurable_maxwellian ρ θ u
  have h1 : ∀ v : Vec3, 1 ≤ ang v ^ 2 := fun v => one_le_pow₀ (one_le_ang v)
  have i0 : Integrable (maxwellian ρ u θ) volume := by
    refine hi.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have hM := maxwellian_pos hρ hθ u v
    rw [Real.norm_of_nonneg hM.le]
    exact le_mul_of_one_le_left hM.le (h1 v)
  have i1 : Integrable (fun v => maxwellian ρ u θ v • v) volume := by
    refine hi.mono' (hmeas.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have hM := maxwellian_pos hρ hθ u v
    rw [norm_smul, Real.norm_of_nonneg hM.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_le_ang v).trans ?_) hM.le
    exact le_self_pow₀ (one_le_ang v) two_ne_zero
  have i2 : Integrable (fun v => ‖v‖ ^ 2 * maxwellian ρ u θ v) volume := by
    refine hi.mono' ((measurable_norm.pow_const 2).mul hmeas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have hM := maxwellian_pos hρ hθ u v
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg v) (norm_le_ang v) 2) hM.le
  have m0 : ∫ v, maxwellian ρ u θ v = ρ := integral_maxwellian hθ u
  have m1 : ∫ v, maxwellian ρ u θ v • v = ρ • u := integral_maxwellian_smul hθ u
  refine ⟨i0, i1, i2, m0, m1, ?_⟩
  have hin : Integrable (fun v => inner ℝ u (maxwellian ρ u θ v • v)) volume := i1.const_inner u
  have key : (fun v : Vec3 => ‖v - u‖ ^ 2 * maxwellian ρ u θ v) = fun v =>
      ‖v‖ ^ 2 * maxwellian ρ u θ v - 2 * inner ℝ u (maxwellian ρ u θ v • v) + ‖u‖ ^ 2 * maxwellian ρ u θ v := by
    funext v
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]
    ring
  have hc := integral_maxwellian_norm_sub_sq (ρ := ρ) hθ u
  rw [key, integral_three i2 hin i0, integral_inner i1, m0, m1, inner_smul_right, real_inner_self_eq_norm_sq] at hc
  linarith

private lemma Mom.meanV_eq {g : Vec3 → ℝ} {ρ u c : ℝ} (h : Mom g ρ (ρ • (u • e1)) c) (hρ : ρ ≠ 0) :
    meanV g = u • e1 := by
  unfold meanV dens
  rw [h.m0, h.m1, smul_smul, inv_mul_cancel₀ hρ, one_smul]

private lemma Mom.state {g : Vec3 → ℝ} {ρ u θ : ℝ} (h : Mom g ρ (ρ • (u • e1)) (ρ * (u ^ 2 + 3 * θ))) (hρ : ρ ≠ 0) :
    gasState g = ⟨ρ, u, θ⟩ := by
  have hd : dens g = ρ := h.m0
  have hf : massFlux g = ρ * u := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm h.i1
    rw [h.m1] at h1
    unfold massFlux
    simpa [mul_comm, e1_apply_zero] using h1
  have hu : velU g = u := by
    unfold velU
    rw [hd, hf, mul_div_cancel_left₀ _ hρ]
  have hin : Integrable (fun v => inner ℝ (u • e1) (g v • v)) volume := h.i1.const_inner _
  have key : (fun v : Vec3 => ‖v - u • e1‖ ^ 2 * g v) = fun v =>
      ‖v‖ ^ 2 * g v - 2 * inner ℝ (u • e1) (g v • v) + ‖u • e1‖ ^ 2 * g v := by
    funext v
    rw [norm_sub_sq_real, inner_smul_right (𝕜 := ℝ) (u • e1) v, real_inner_comm]
    ring
  have hn : ‖u • e1‖ ^ 2 = u ^ 2 := by rw [norm_smul, e1_norm_Examples, mul_one, Real.norm_eq_abs, sq_abs]
  have ht : tempV g = θ := by
    unfold tempV
    rw [h.meanV_eq hρ, hd, key, integral_three h.i2 hin h.i0, integral_inner h.i1, h.m0, h.m1, h.m2,
      inner_smul_right, real_inner_self_eq_norm_sq, hn]
    field_simp
    ring
  unfold gasState
  rw [hd, hu, ht]

private lemma mom_gas {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) :
    Mom S.gas S.ρ (S.ρ • (S.u • e1)) (S.ρ * (S.u ^ 2 + 3 * S.θ)) := by
  have h := mom_maxwellian hρ hθ (S.u • e1)
  rwa [norm_smul, e1_norm_Examples, mul_one, Real.norm_eq_abs, sq_abs] at h

/-- Density, velocity and temperature of the Maxwellian of a state are the ones of the state. -/
theorem gasState_gas {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) : gasState S.gas = S :=
  (mom_gas hρ hθ).state hρ.ne'

/-- A constant gas in equilibrium is a solution. -/
theorem const_solution {p ε t₀ : ℝ} {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) :
    IsSolution ε p t₀ (Ici t₀) (fun _ z => S.gas z.2) (fun z => S.gas z.2) := by
  refine ⟨?_, ?_, ?_, Eventually.of_forall fun _ => rfl, ?_⟩
  · exact (measurable_maxwellian _ _ _).comp (measurable_snd.comp measurable_snd)
  · exact fun _ _ z => (maxwellian_pos hρ hθ _ z.2).le
  · intro T _
    obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound (max p 0) S.ρ S.θ (S.u • e1) (le_max_right _ _) hρ hθ
    refine ⟨K, fun t _ => essSup_le_of_ae_le _ (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)⟩
    have hM := maxwellian_pos hρ hθ (S.u • e1) z.2
    change ang z.2 ^ p * |maxwellian S.ρ (S.u • e1) S.θ z.2| ≤ K
    rw [abs_of_pos hM]
    refine le_trans ?_ (hb z.2)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang _) (le_max_left _ _)) hM.le
  · refine Eventually.of_forall fun z t _ => ?_
    have hQ : Q (fun w => S.gas w) z.2 = 0 := Q_maxwellian_eq_zero S.ρ S.θ (S.u • e1) z.2
    simp only [hQ, intervalIntegrable_const, intervalIntegral.integral_zero, mul_zero, add_zero, true_and]

/-- The state on the left of the wave in the examples. -/
noncomputable def leftState : State := ⟨1, -1, 1⟩

/-- The state on the right of the wave in the examples. -/
noncomputable def rightState : State := ⟨1, 1, 1⟩

private lemma left_sound : leftState.sound = Real.sqrt (5 / 3) := by simp [State.sound, leftState]

private lemma right_sound : rightState.sound = Real.sqrt (5 / 3) := by simp [State.sound, rightState]

private lemma mid_eq : midSound leftState rightState = Real.sqrt (5 / 3) - 1 / 3 := by
  unfold midSound
  rw [left_sound, right_sound]
  norm_num [leftState, rightState]

private lemma sqrt_lower : (1.29 : ℝ) ≤ Real.sqrt (5 / 3) := Real.le_sqrt_of_sq_le (by norm_num)

private lemma sqrt_upper : Real.sqrt (5 / 3) ≤ (1.3 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)

/-- Two different states with a rarefaction wave between them. -/
theorem example_wave : RarefactionConnected leftState rightState ∧ leftState ≠ rightState := by
  have h := sqrt_lower
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [leftState]
  · norm_num [leftState]
  · norm_num [rightState]
  · norm_num [rightState]
  · rfl
  · rw [mid_eq]; linarith
  · rw [mid_eq, left_sound]; linarith
  · rw [mid_eq, right_sound]; linarith
  · intro he
    have := congrArg State.u he
    norm_num [leftState, rightState] at this

/-- A disturbance of the wave with a vacuum: there is no gas for `-1 ≤ x ≤ 1`. -/
noncomputable def holeGas (t₀ : ℝ) (z : Phase) : ℝ := if |z.1| ≤ 1 then 0 else waveGas leftState rightState t₀ z

/-- The Maxwellians of all states in a box have a common bound. -/
private lemma box_bound {p m B : ℝ} (hp : 0 ≤ p) (hm : 0 < m) (hB : 0 < B) :
    ∃ K > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, ang v ^ p * S.gas v ≤ K := by
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound p 1 (2 * B) 0 hp one_pos (by positivity)
  have hc : 0 < (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2) := by positivity
  set D : ℝ := B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2) / (2 * Real.pi * (2 * B)) ^ (-(3 : ℝ) / 2) with hD
  have hDpos : 0 < D := by positivity
  refine ⟨D * K, by positivity, fun S hS v => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hθ : 0 < S.θ := hm.trans_le h4
  have hρ : 0 < S.ρ := hm.trans_le h1
  have hle : S.gas v ≤ D * maxwellian 1 0 (2 * B) v := by
    have hu : ‖S.u • e1‖ ^ 2 ≤ B ^ 2 := by
      rw [norm_smul, e1_norm_Examples, mul_one, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hv : ‖v‖ ^ 2 / 2 - B ^ 2 ≤ ‖v - S.u • e1‖ ^ 2 := by
      have h6 : ‖v‖ ≤ ‖v - S.u • e1‖ + ‖S.u • e1‖ := by
        simpa using norm_add_le (v - S.u • e1) (S.u • e1)
      have h7 := pow_le_pow_left₀ (norm_nonneg v) h6 2
      nlinarith [sq_nonneg (‖v - S.u • e1‖ - ‖S.u • e1‖)]
    have hexp : -‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ B / 2 + -‖v - 0‖ ^ 2 / (2 * (2 * B)) := by
      have h8 : -‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ -‖v - S.u • e1‖ ^ 2 / (2 * B) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        gcongr
      refine h8.trans ?_
      rw [sub_zero, show B / 2 + -‖v‖ ^ 2 / (2 * (2 * B)) = -(‖v‖ ^ 2 / 2 - B ^ 2) / (2 * B) by field_simp; ring]
      gcongr
    have hpow : (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
    calc S.gas v = S.ρ * (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ)) := rfl
      _ ≤ B * (2 * Real.pi * m) ^ (-(3 : ℝ) / 2) * Real.exp (B / 2 + -‖v - 0‖ ^ 2 / (2 * (2 * B))) := by
        gcongr
      _ = D * maxwellian 1 0 (2 * B) v := by
        rw [Real.exp_add, hD]
        unfold maxwellian
        field_simp
  calc ang v ^ p * S.gas v ≤ ang v ^ p * (D * maxwellian 1 0 (2 * B) v) :=
        mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos (ang_pos v) _).le
    _ = D * (ang v ^ p * maxwellian 1 0 (2 * B) v) := by ring
    _ ≤ D * K := mul_le_mul_of_nonneg_left (hb v) hDpos.le

private lemma wave_box (ξ : ℝ) : (centeredWave leftState rightState ξ).InBox (1 / 10) 20 := by
  have hl := sqrt_lower
  have hr := sqrt_upper
  have a1 : midSound leftState rightState ≤ fanSound₁ leftState rightState ξ := le_max_left _ _
  have a3 : midSound leftState rightState ≤ fanSound₃ leftState rightState ξ := le_max_left _ _
  have b1 : fanSound₁ leftState rightState ξ ≤ Real.sqrt (5 / 3) := by
    refine max_le ?_ ((min_le_left _ _).trans left_sound.le)
    rw [mid_eq]; linarith
  have b3 : fanSound₃ leftState rightState ξ ≤ Real.sqrt (5 / 3) := by
    refine max_le ?_ ((min_le_left _ _).trans right_sound.le)
    rw [mid_eq]; linarith
  unfold centeredWave isentropic State.InBox
  rw [left_sound]
  rw [mid_eq] at a1 a3 ⊢
  generalize fanSound₁ leftState rightState ξ = x at *
  generalize fanSound₃ leftState rightState ξ = y at *
  generalize Real.sqrt (5 / 3) = s at *
  have hs : 0 < s := by linarith
  have hc₁ : (0.9 : ℝ) ≤ x + y - (s - 1 / 3) := by linarith
  have hc₂ : x + y - (s - 1 / 3) ≤ 1.7 := by linarith
  have hq₁ : (1 / 2 : ℝ) ≤ (x + y - (s - 1 / 3)) / s := by rw [le_div_iff₀ hs]; linarith
  have hq₂ : (x + y - (s - 1 / 3)) / s ≤ 2 := by rw [div_le_iff₀ hs]; linarith
  have hL : leftState.ρ = 1 ∧ leftState.u = -1 := ⟨rfl, rfl⟩
  simp only [hL.1, hL.2, one_mul]
  generalize x + y - (s - 1 / 3) = c at *
  generalize c / s = q at *
  have k1 := pow_le_pow_left₀ (by norm_num) hq₁ 3
  have k2 := pow_le_pow_left₀ (by linarith) hq₂ 3
  refine ⟨by linarith, by linarith, ?_, by nlinarith, by nlinarith⟩
  rw [abs_le]
  constructor <;> linarith

private lemma measurable_waveGas (t₀ : ℝ) : Measurable (waveGas leftState rightState t₀) := by
  unfold waveGas State.gas maxwellian centeredWave isentropic fanSound₁ fanSound₃
  fun_prop

private lemma relDensity_self {b : ℝ} (hb : 0 < b) : relDensity b b = 0 := by
  unfold relDensity
  rw [div_self hb.ne', Real.log_one]
  ring

private lemma relDensity_zero_left (b : ℝ) : relDensity 0 b = b := by
  unfold relDensity
  ring

/-- The disturbance with the vacuum satisfies the hypotheses of Theorem 1.4, with numbers `P` and `h` that do not depend on the
age `t₀` of the wave. -/
theorem example_hole {p : ℝ} (hp : 6 < p) :
    ∃ P > (0 : ℝ), ∃ h > (0 : ℝ), ∀ t₀ ≥ (1 : ℝ), Measurable (holeGas t₀) ∧ (∀ z, 0 ≤ holeGas t₀ z) ∧
      phaseNorm p (holeGas t₀) ≤ ENNReal.ofReal P ∧
      relEnt (holeGas t₀) (waveGas leftState rightState t₀) ≤ ENNReal.ofReal h := by
  obtain ⟨K, hK, hb⟩ := box_bound (p := p) (m := 1 / 10) (B := 20) (by linarith) (by norm_num) (by norm_num)
  have hpos : ∀ (t₀ : ℝ) (z : Phase), 0 < waveGas leftState rightState t₀ z := fun t₀ z =>
    maxwellian_pos (lt_of_lt_of_le (by norm_num) (wave_box (z.1 / t₀)).1)
      (lt_of_lt_of_le (by norm_num) (wave_box (z.1 / t₀)).2.2.2.1) _ _
  have hwave : ∀ (t₀ : ℝ) (z : Phase), ang z.2 ^ p * waveGas leftState rightState t₀ z ≤ K := fun t₀ z =>
    hb _ (wave_box (z.1 / t₀)) z.2
  set I : ℝ≥0∞ := ∫⁻ v : Vec3, ENNReal.ofReal (K * ang v ^ (-p)) with hI
  have hIfin : I ≠ ⊤ := by
    have h1 := (integrable_ang_rpow_neg (α := p) (by linarith)).const_mul K
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun v =>
      mul_nonneg hK.le (Real.rpow_pos_of_pos (ang_pos v) _).le)).mp h1.hasFiniteIntegral |>.ne
  refine ⟨K, hK, (2 * I).toReal + 1, by positivity, fun t₀ _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · unfold holeGas
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const (measurable_waveGas t₀)
  · intro z
    unfold holeGas
    split_ifs
    · exact le_rfl
    · exact (hpos t₀ z).le
  · refine essSup_le_of_ae_le _ (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)
    unfold holeGas
    split_ifs
    · simpa using hK.le
    · rw [abs_of_pos (hpos t₀ z)]
      exact hwave t₀ z
  · have hpt : ∀ z : Phase, ENNReal.ofReal (relDensity (holeGas t₀ z) (waveGas leftState rightState t₀ z)) ≤
        (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) z.1 * ENNReal.ofReal (K * ang z.2 ^ (-p)) := by
      intro z
      unfold holeGas
      split_ifs with hz
      · rw [relDensity_zero_left, indicator_of_mem (abs_le.mp hz), one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (ang_pos _) _), mul_comm]
        exact hwave t₀ z
      · rw [relDensity_self (hpos t₀ z), ENNReal.ofReal_zero]
        exact bot_le
    have hmeas : Measurable fun v : Vec3 => ENNReal.ofReal (K * ang v ^ (-p)) := by
      unfold ang angR
      fun_prop
    calc relEnt (holeGas t₀) (waveGas leftState rightState t₀)
        ≤ ∫⁻ z : Phase, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) z.1 * ENNReal.ofReal (K * ang z.2 ^ (-p)) :=
          lintegral_mono hpt
      _ = (∫⁻ x : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞)) x) * I := by
          rw [Measure.volume_eq_prod]
          exact lintegral_prod_mul (measurable_const.indicator measurableSet_Icc).aemeasurable hmeas.aemeasurable
      _ = 2 * I := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, one_mul]
          norm_num
      _ ≤ ENNReal.ofReal ((2 * I).toReal + 1) := by
          rw [← ENNReal.ofReal_toReal (a := 2 * I) (ENNReal.mul_ne_top (by norm_num) hIfin)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          linarith

/-- A gas at rest with constant pressure, whose density goes from `1` to `2`. -/
noncomputable def contactFlow (_t x : ℝ) : State := ⟨1 + Real.smoothTransition x, 0, (1 + Real.smoothTransition x)⁻¹⟩

private lemma contact_pos (x : ℝ) : 0 < 1 + Real.smoothTransition x := by
  have := Real.smoothTransition.nonneg x
  linarith

/-- A smooth flow that is not constant. -/
theorem example_flow : IsSmoothFlow 1 1 contactFlow ∧ contactFlow 0 0 ≠ contactFlow 0 1 := by
  have hs : ContDiff ℝ 2 (fun q : ℝ × ℝ => 1 + Real.smoothTransition q.2) :=
    contDiff_const.add ((Real.smoothTransition.contDiff (n := 2)).comp contDiff_snd)
  have hc : ∀ x : ℝ, (1 + Real.smoothTransition x) * (1 + Real.smoothTransition x)⁻¹ = 1 := fun x =>
    mul_inv_cancel₀ (contact_pos x).ne'
  refine ⟨⟨one_pos, hs.contDiffOn, contDiffOn_const, (hs.inv fun q => (contact_pos q.2).ne').contDiffOn, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ?_⟩
  · exact fun t _ x => ⟨contact_pos x, inv_pos.mpr (contact_pos x)⟩
  · refine ⟨⟨1, 0, 1⟩, fun t _ x hx => ?_⟩
    simp [contactFlow, Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0)]
  · refine ⟨⟨2, 0, 2⁻¹⟩, fun t _ x hx => ?_⟩
    simp only [contactFlow, Real.smoothTransition.one_of_one_le hx]
    norm_num
  · intro t _ x
    simp [contactFlow]
  · intro t _ x
    simp [contactFlow, hc]
  · intro t _ x
    simp [contactFlow]
  · intro he
    have := congrArg State.ρ he
    simp [contactFlow] at this

/-- The datum of an expanding flow that is not constant. -/
theorem example_expanding : IsExpandingDatum 1 (fun x => ⟨1, Real.smoothTransition x, 1⟩) := by
  refine ⟨contDiff_const, Real.smoothTransition.contDiff, contDiff_const, fun _ => ⟨one_pos, one_pos⟩, ?_, ?_, zero_le_one,
    ⟨1, fun x => by simp⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  · intro x hx
    simp only [Real.smoothTransition.one_of_one_le hx, Real.smoothTransition.one]
  · intro x y hxy
    simpa [State.sound] using Real.smoothTransition.monotone hxy
  · intro x y hxy
    simpa [State.sound] using Real.smoothTransition.monotone hxy
  · have h := sqrt_lower
    simp only [State.sound, mul_one, Real.smoothTransition.one,
      Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
    linarith

/-- Two streams of gas with the velocities `e₁` and `-e₁`. Density, mean velocity and temperature are `1`, `0` and `1`. -/
noncomputable def twoStreams (v : Vec3) : ℝ := (maxwellian 1 e1 (2 / 3) v + maxwellian 1 (-e1) (2 / 3) v) / 2

/-- A smooth function that is `1` at `0` and vanishes for `|x| ≥ 1`. -/
noncomputable def bump (x : ℝ) : ℝ := Real.smoothTransition (1 + x) * Real.smoothTransition (1 - x)

/-- A datum that is a Maxwellian for `|x| ≥ 1` and two streams at `x = 0`. -/
noncomputable def streamDatum (x : ℝ) (v : Vec3) : ℝ := (1 - bump x) * maxwellian 1 0 1 v + bump x * twoStreams v

private lemma bump_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump := by
  unfold bump
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma bump_nonneg (x : ℝ) : 0 ≤ bump x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bump_le_one (x : ℝ) : bump x ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)

private lemma bump_left {x : ℝ} (hx : x ≤ -1) : bump x = 0 := by
  unfold bump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma bump_right {x : ℝ} (hx : 1 ≤ x) : bump x = 0 := by
  unfold bump
  rw [Real.smoothTransition.zero_of_nonpos (x := 1 - x) (by linarith), mul_zero]

private lemma bump_zero : bump 0 = 1 := by simp [bump]

private lemma mom_twoStreams : Mom twoStreams 1 ((1 : ℝ) • ((0 : ℝ) • e1)) (1 * ((0 : ℝ) ^ 2 + 3 * 1)) := by
  have h := (mom_maxwellian one_pos (by norm_num : (0 : ℝ) < 2 / 3) e1).comb
    (mom_maxwellian one_pos (by norm_num : (0 : ℝ) < 2 / 3) (-e1)) (1 / 2) (1 / 2)
  rw [norm_neg, e1_norm_Examples] at h
  convert h using 1
  · funext v; unfold twoStreams; ring
  · norm_num
  · module
  · norm_num

private lemma mom_streamDatum (x : ℝ) :
    Mom (streamDatum x) 1 ((1 : ℝ) • ((0 : ℝ) • e1)) (1 * ((0 : ℝ) ^ 2 + 3 * 1)) := by
  have h := (mom_maxwellian one_pos one_pos (0 : Vec3)).comb mom_twoStreams (1 - bump x) (bump x)
  rw [norm_zero] at h
  convert h using 1
  · funext v; rfl
  · ring
  · module
  · ring

/-- The difference of the two streams and the Maxwellian. -/
private noncomputable def streamDiff (v : Vec3) : ℝ := twoStreams v - maxwellian 1 0 1 v

private lemma measurable_twoStreams : Measurable twoStreams :=
  ((measurable_maxwellian _ _ _).add (measurable_maxwellian _ _ _)).div_const 2

private lemma measurable_streamDiff : Measurable streamDiff :=
  measurable_twoStreams.sub (measurable_maxwellian _ _ _)

private lemma measurable_streamDatum : Measurable (Function.uncurry streamDatum) := by
  have hb : Measurable fun q : ℝ × Vec3 => bump q.1 := bump_contDiff.continuous.measurable.comp measurable_fst
  exact ((measurable_const.sub hb).mul ((measurable_maxwellian _ _ _).comp measurable_snd)).add
    (hb.mul (measurable_twoStreams.comp measurable_snd))

private lemma twoStreams_pos (v : Vec3) : 0 < twoStreams v := by
  have h1 := maxwellian_pos one_pos (by norm_num : (0 : ℝ) < 2 / 3) e1 v
  have h2 := maxwellian_pos one_pos (by norm_num : (0 : ℝ) < 2 / 3) (-e1) v
  unfold twoStreams
  linarith

private lemma velNorm_lt_top {p K : ℝ} {g : Vec3 → ℝ} (h : ∀ v, ang v ^ p * |g v| ≤ K) : weightedSupENNVel p g < ⊤ :=
  lt_of_le_of_lt (essSup_le_of_ae_le (ENNReal.ofReal K) (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal (h v)))
    ENNReal.ofReal_lt_top

private lemma stream_bounds {p : ℝ} (hp : 0 ≤ p) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ v, ang v ^ p * maxwellian 1 0 1 v ≤ K) ∧ ∀ v, ang v ^ p * twoStreams v ≤ K := by
  obtain ⟨K₀, h₀, b₀⟩ := maxwellian_weighted_bound p 1 1 0 hp one_pos one_pos
  obtain ⟨K₁, h₁, b₁⟩ := maxwellian_weighted_bound p 1 (2 / 3) e1 hp one_pos (by norm_num)
  obtain ⟨K₂, h₂, b₂⟩ := maxwellian_weighted_bound p 1 (2 / 3) (-e1) hp one_pos (by norm_num)
  refine ⟨K₀ + K₁ + K₂, by positivity, fun v => by linarith [b₀ v], fun v => ?_⟩
  unfold twoStreams
  linarith [b₁ v, b₂ v]

private lemma velNorm_smul (p s : ℝ) (g : Vec3 → ℝ) :
    weightedSupENNVel p (fun v => s * g v) = ENNReal.ofReal |s| * weightedSupENNVel p g := by
  unfold weightedSupENNVel
  rw [← ENNReal.essSup_const_mul]
  congr 1
  funext v
  rw [← ENNReal.ofReal_mul (abs_nonneg s), abs_mul]
  congr 1
  ring

/-- The derivatives of the datum with respect to `x`. -/
private noncomputable def streamDeriv (n : ℕ) (x : ℝ) (v : Vec3) : ℝ :=
  if n = 0 then streamDatum x v else iteratedDeriv n bump x * streamDiff v

private lemma streamDeriv_sub (n : ℕ) (x y : ℝ) (v : Vec3) :
    streamDeriv n y v - streamDeriv n x v = (iteratedDeriv n bump y - iteratedDeriv n bump x) * streamDiff v := by
  unfold streamDeriv
  split_ifs with hn
  · subst hn
    rw [iteratedDeriv_zero]
    unfold streamDatum streamDiff
    ring
  · ring

private lemma streamDiff_finite {p : ℝ} (hp : 0 ≤ p) : weightedSupENNVel p streamDiff < ⊤ := by
  obtain ⟨K, hK, b₁, b₂⟩ := stream_bounds hp
  refine velNorm_lt_top (K := 2 * K) fun v => ?_
  have hM := maxwellian_pos one_pos one_pos (0 : Vec3) v
  have hT := twoStreams_pos v
  have ha := Real.rpow_pos_of_pos (ang_pos v) p
  have h : |streamDiff v| ≤ twoStreams v + maxwellian 1 0 1 v := by
    unfold streamDiff
    rw [abs_le]
    constructor <;> linarith
  have := mul_le_mul_of_nonneg_left h ha.le
  linarith [b₁ v, b₂ v]

private lemma streamDatum_nonneg (x : ℝ) (v : Vec3) : 0 ≤ streamDatum x v :=
  add_nonneg (mul_nonneg (by linarith [bump_le_one x]) (maxwellian_pos one_pos one_pos (0 : Vec3) v).le)
    (mul_nonneg (bump_nonneg x) (twoStreams_pos v).le)

private lemma streamDatum_finite {p : ℝ} (hp : 0 ≤ p) (x : ℝ) : weightedSupENNVel p (streamDatum x) < ⊤ := by
  obtain ⟨K, hK, b₁, b₂⟩ := stream_bounds hp
  refine velNorm_lt_top (K := K) fun v => ?_
  rw [abs_of_nonneg (streamDatum_nonneg x v)]
  have h1 := mul_le_mul_of_nonneg_left (b₁ v) (by linarith [bump_le_one x] : 0 ≤ 1 - bump x)
  have h2 := mul_le_mul_of_nonneg_left (b₂ v) (bump_nonneg x)
  unfold streamDatum
  linarith

private lemma streamDeriv_tendsto {p : ℝ} (hp : 0 ≤ p) (n : ℕ) (x : ℝ) :
    Tendsto (fun r : ℝ => weightedSupENNVel p
      (fun v => (streamDeriv n (x + r) v - streamDeriv n x v) / r - streamDeriv (n + 1) x v)) (𝓝[≠] 0) (𝓝 0) := by
  have hd : HasDerivAt (iteratedDeriv n bump) (iteratedDeriv (n + 1) bump x) x := by
    rw [iteratedDeriv_succ]
    exact ((bump_contDiff.differentiable_iteratedDeriv n (by exact_mod_cast ENat.natCast_lt_top n)) x).hasDerivAt
  have hs := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have heq : ∀ r : ℝ, weightedSupENNVel p
      (fun v => (streamDeriv n (x + r) v - streamDeriv n x v) / r - streamDeriv (n + 1) x v) =
      ENNReal.ofReal |r⁻¹ • (iteratedDeriv n bump (x + r) - iteratedDeriv n bump x) - iteratedDeriv (n + 1) bump x| *
        weightedSupENNVel p streamDiff := by
    intro r
    rw [← velNorm_smul]
    congr 1
    funext v
    rw [streamDeriv_sub]
    simp only [streamDeriv, Nat.succ_ne_zero, ite_false, smul_eq_mul]
    ring
  simp only [heq]
  have h0 := ((hs.sub_const (iteratedDeriv (n + 1) bump x)).abs)
  rw [sub_self, abs_zero] at h0
  have h1 := ENNReal.tendsto_ofReal h0
  rw [ENNReal.ofReal_zero] at h1
  simpa using ENNReal.Tendsto.mul_const h1 (Or.inr (streamDiff_finite hp).ne)

private lemma maxwellian_line (ρ u θ a : ℝ) :
    maxwellian ρ (u • e1) θ (a • e1) = ρ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-(a - u) ^ 2 / (2 * θ)) := by
  unfold maxwellian
  rw [← sub_smul, norm_smul, e1_norm_Examples, mul_one, Real.norm_eq_abs, sq_abs]

/-- For a Maxwellian the logarithm is a quadratic polynomial on each line. -/
private lemma gas_line (S : State) :
    S.gas ((2 : ℝ) • e1) * S.gas ((-2 : ℝ) • e1) * S.gas ((0 : ℝ) • e1) ^ 6 =
      (S.gas ((1 : ℝ) • e1) * S.gas ((-1 : ℝ) • e1)) ^ 4 := by
  unfold State.gas
  simp only [maxwellian_line]
  generalize S.ρ * (2 * Real.pi * S.θ) ^ (-(3 : ℝ) / 2) = c
  simp only [mul_pow, ← Real.exp_natCast_mul]
  have h : Real.exp (-(2 - S.u) ^ 2 / (2 * S.θ)) * Real.exp (-(-2 - S.u) ^ 2 / (2 * S.θ)) *
      Real.exp ((6 : ℕ) * (-(0 - S.u) ^ 2 / (2 * S.θ))) =
      Real.exp ((4 : ℕ) * (-(1 - S.u) ^ 2 / (2 * S.θ))) * Real.exp ((4 : ℕ) * (-(-1 - S.u) ^ 2 / (2 * S.θ))) := by
    simp only [← Real.exp_add]
    congr 1
    push_cast
    ring
  linear_combination c ^ 8 * h

private lemma twoStreams_line (a : ℝ) :
    twoStreams (a • e1) = (2 * Real.pi * (2 / 3)) ^ (-(3 : ℝ) / 2) / 2 *
      (Real.exp (-(a - 1) ^ 2 * (3 / 4)) + Real.exp (-(a + 1) ^ 2 * (3 / 4))) := by
  have h1 := maxwellian_line 1 1 (2 / 3) a
  have h2 := maxwellian_line 1 (-1) (2 / 3) a
  rw [one_smul] at h1
  rw [neg_one_smul] at h2
  unfold twoStreams
  rw [h1, h2, show -(a - 1) ^ 2 / (2 * (2 / 3)) = -(a - 1) ^ 2 * (3 / 4) by ring,
    show -(a - -1) ^ 2 / (2 * (2 / 3)) = -(a + 1) ^ 2 * (3 / 4) by ring]
  ring

private lemma twoStreams_not_gas (S : State) : twoStreams ≠ S.gas := by
  intro he
  have h := gas_line S
  rw [← he] at h
  simp only [twoStreams_line] at h
  have hc : 0 < (2 * Real.pi * (2 / 3)) ^ (-(3 : ℝ) / 2) / 2 := by positivity
  generalize (2 * Real.pi * (2 / 3)) ^ (-(3 : ℝ) / 2) / 2 = c at h hc
  set q : ℝ := Real.exp (-(3 / 4)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; norm_num
  have e1' : Real.exp (-(2 - 1) ^ 2 * (3 / 4)) = q := by rw [hq]; norm_num
  have e2' : Real.exp (-(2 + 1) ^ 2 * (3 / 4)) = q ^ 9 := by rw [hq, ← Real.exp_natCast_mul]; norm_num
  have e3' : Real.exp (-(-2 - 1) ^ 2 * (3 / 4)) = q ^ 9 := by rw [hq, ← Real.exp_natCast_mul]; norm_num
  have e4' : Real.exp (-(-2 + 1) ^ 2 * (3 / 4)) = q := by rw [hq]; norm_num
  have e5' : Real.exp (-(0 - 1) ^ 2 * (3 / 4)) = q := by rw [hq]; norm_num
  have e6' : Real.exp (-(0 + 1) ^ 2 * (3 / 4)) = q := by rw [hq]; norm_num
  have e7' : Real.exp (-(1 - 1) ^ 2 * (3 / 4)) = 1 := by norm_num
  have e8' : Real.exp (-(1 + 1) ^ 2 * (3 / 4)) = q ^ 4 := by rw [hq, ← Real.exp_natCast_mul]; norm_num
  have e9' : Real.exp (-(-1 - 1) ^ 2 * (3 / 4)) = q ^ 4 := by rw [hq, ← Real.exp_natCast_mul]; norm_num
  have e10' : Real.exp (-(-1 + 1) ^ 2 * (3 / 4)) = 1 := by norm_num
  rw [e1', e2', e3', e4', e5', e6', e7', e8', e9', e10'] at h
  have h2 : c ^ 8 * ((8 * (q ^ 4 + q ^ 12)) ^ 2 - ((1 + q ^ 4) ^ 4) ^ 2) = 0 := by linear_combination h
  have h3 : (8 * (q ^ 4 + q ^ 12)) ^ 2 = ((1 + q ^ 4) ^ 4) ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (pow_pos hc 8).ne')
  have h4 : 8 * (q ^ 4 + q ^ 12) = (1 + q ^ 4) ^ 4 :=
    (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h3
  have h5 : (1 - q ^ 4) ^ 4 = 0 := by linear_combination -h4
  have h6 : 1 - q ^ 4 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h5
  have h7 : q ^ 4 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  linarith

/-- The datum of two streams satisfies the hypotheses of Theorem 1.1 with the constant flow, and at `x = 0` it is no
Maxwellian. -/
theorem example_far {p : ℝ} (hp : 6 < p) :
    IsFarDatum p 1 streamDatum ∧ (∀ x, gasState (streamDatum x) = ⟨1, 0, 1⟩) ∧ ∀ S : State, streamDatum 0 ≠ S.gas := by
  have hp0 : 0 ≤ p := by linarith
  have hst : ∀ x, gasState (streamDatum x) = ⟨1, 0, 1⟩ := fun x => (mom_streamDatum x).state one_ne_zero
  have hside : ∀ x, bump x = 0 → streamDatum x = (⟨1, 0, 1⟩ : State).gas := by
    intro x hx
    funext v
    simp [streamDatum, State.gas, hx]
  refine ⟨⟨measurable_streamDatum, streamDatum_nonneg, ⟨streamDeriv, ?_, ?_, ?_, streamDeriv_tendsto hp0⟩, ?_, ?_, ?_, ?_⟩,
    hst, ?_⟩
  · funext x v
    simp [streamDeriv]
  · intro n
    by_cases hn : n = 0
    · subst hn
      simpa [streamDeriv, Function.uncurry_def] using measurable_streamDatum
    · have h1 : Measurable (iteratedDeriv n bump) :=
        (bump_contDiff.continuous_iteratedDeriv n (by exact_mod_cast le_top)).measurable
      have h2 : Function.uncurry (streamDeriv n) = fun q : ℝ × Vec3 => iteratedDeriv n bump q.1 * streamDiff q.2 := by
        funext q
        simp [streamDeriv, hn, Function.uncurry_def]
      rw [h2]
      exact (h1.comp measurable_fst).mul (measurable_streamDiff.comp measurable_snd)
  · intro n x
    by_cases hn : n = 0
    · subst hn
      have h1 : streamDeriv 0 x = streamDatum x := by
        funext v
        simp [streamDeriv]
      rw [h1]
      exact streamDatum_finite hp0 x
    · have h1 : streamDeriv n x = fun v => iteratedDeriv n bump x * streamDiff v := by
        funext v
        simp [streamDeriv, hn]
      rw [h1, velNorm_smul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (streamDiff_finite hp0)
  · intro x
    have h1 : dens (streamDatum x) = 1 := congrArg State.ρ (hst x)
    have h2 : tempV (streamDatum x) = 1 := congrArg State.θ (hst x)
    rw [h1, h2]
    exact ⟨one_pos, one_pos⟩
  · intro x
    have h1 : velU (streamDatum x) = 0 := congrArg State.u (hst x)
    rw [h1]
    exact (mom_streamDatum x).meanV_eq one_ne_zero
  · exact ⟨_, fun x hx => hside x (bump_left hx)⟩
  · exact ⟨_, fun x hx => hside x (bump_right hx)⟩
  · intro S he
    refine twoStreams_not_gas S ?_
    rw [← he]
    funext v
    simp [streamDatum, bump_zero]

end GasFollowsEuler
