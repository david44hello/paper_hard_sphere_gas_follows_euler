-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomNearAux

public import BoltzmannRelaxation.Proofs.PartB_Linear

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_Linear

import Mathlib.Tactic

@[expose] public section

/-! # The linear homogeneous flow decays exponentially for data with a Gaussian weight and with zero moments -/

namespace GasFollowsEuler.HomNear

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `g` is orthogonal to `1`, `v` and `|v|²`. -/
def ZM (g : Vec3 → ℝ) : Prop :=
  (∫ v, g v) = 0 ∧ (∫ v, g v • v) = 0 ∧ (∫ v, ‖v‖ ^ 2 * g v) = 0

private lemma zm_lift {g : Vec3 → ℝ} (hm : Measurable g) (hi0 : Integrable g) (hi1 : Integrable fun v => g v • v)
    (hi2 : Integrable fun v => ‖v‖ ^ 2 * g v) : NearZeroMoments (fun z => g z.2) ↔ ZM g := by
  have h0 := (near_lift_integral g hm hi0).2
  have h1 := (near_lift_integral (fun v => g v • v) (hm.smul measurable_id) hi1).2
  have h2 := (near_lift_integral (fun v => ‖v‖ ^ 2 * g v) ((measurable_norm.pow_const 2).mul hm) hi2).2
  unfold NearZeroMoments mass3D momentum3D energy3D ZM
  rw [h0, h1, h2]

lemma scalar_exp {y D : ℝ → ℝ} {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) (hi : IntervalIntegrable D volume 0 t)
    (hy : ∀ s ∈ Icc 0 t, y s = y 0 + ∫ r in (0 : ℝ)..s, D r)
    (hd : ∀ᵐ s ∂volume.restrict (Icc 0 t), D s + μ * y s ≤ 0) : y t ≤ y 0 * Real.exp (-(μ * t)) := by
  have hyc : ContinuousOn y (uIcc 0 t) := by
    have h1 : ContinuousOn (fun s => y 0 + ∫ r in (0 : ℝ)..s, D r) (uIcc 0 t) :=
      continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)
    refine h1.congr ?_
    rw [uIcc_of_le ht]; exact hy
  have hNy : IntervalIntegrable (fun s => μ * y s) volume 0 t :=
    (continuousOn_const.mul hyc).intervalIntegrable
  have h := duhamel_ineq_ac ht (le_refl (0 : ℝ)) (y := y) (P := fun s => D s + μ * y s) (N := fun _ => μ)
    (h := fun _ => 0) (fun _ _ => hμ) (fun _ _ => le_rfl) (by simp) (hi.add hNy) hNy (by simp)
    (fun s hs => by simp only [add_sub_cancel_right]; exact hy s hs)
    (by filter_upwards [hd] with s hs; simpa using hs)
  simpa [mul_comm] using h

lemma nu_meas' {M : Vec3 → ℝ} (hM : Measurable M) : Measurable (nu M) := by
  unfold nu
  apply core_meas_integral
  unfold Function.uncurry
  fun_prop

set_option maxHeartbeats 1600000 in
/-- The flow of the linearized equation for data in the space with the Gaussian weight that do not depend on `x` and
have zero moments: the moments stay zero and the energy decays. -/
private lemma flow_raw (H : CitedInputs) {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) :
    ∃ μ > (0 : ℝ), ∀ A ≥ (0 : ℝ), ∀ g0 : Vec3 → ℝ, LinXBound (maxwellian m0 u temp) A g0 → ZM g0 →
    ∃ b : ℝ → Vec3 → ℝ, Measurable (Function.uncurry b) ∧ b 0 = g0 ∧
      (∀ t ≥ 0, ∃ B ≥ 0, LinXBound (maxwellian m0 u temp) B (b t)) ∧ (∀ t ≥ 0, ZM (b t)) ∧
      (∀ v, ∀ t ≥ 0, IntervalIntegrable (fun s => linOpL (maxwellian m0 u temp) (b s) v) volume 0 t ∧
        b t v = g0 v + ∫ s in (0 : ℝ)..t, linOpL (maxwellian m0 u temp) (b s) v) ∧
      ∀ t ≥ 0, ∫ v, b t v ^ 2 / maxwellian m0 u temp v ≤
        (∫ v, g0 v ^ 2 / maxwellian m0 u temp v) * Real.exp (-(μ * t)) := by
  have hZ5 := H.carleman
  set M := maxwellian m0 u temp with hMdef
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  obtain ⟨L, S, hL, hS⟩ := lin_semigroup_exists hZ5 (u := u) hm0 htemp
  obtain ⟨ν, hν, hνl⟩ := near_nu_M_ang_lower m0 temp u hm0 htemp
  obtain ⟨_, c, hc, hgap⟩ := lem_grad hZ5 H.maxwellians m0 temp u hm0 htemp
  refine ⟨2 * (c * ν), by positivity, ?_⟩
  intro A hA g0 hg0 hz0
  let G0 : NearPhase → ℝ := fun z => g0 z.2
  obtain ⟨h1, h2, h3, _, h5⟩ := hS G0 A hA (hg0.1.comp measurable_snd) (fun z => hg0.2 z.2)
  have hinv : ∀ t ≥ 0, ∀ (c x : Torus3) (v : Vec3), S G0 t (x + c, v) = S G0 t (x, v) := by
    intro t ht c x v
    have hbd : ∀ s ∈ Icc (0 : ℝ) t, ∀ z, linXWeight M z.2 * |S G0 s z| ≤ 2 * A * Real.exp (L * t) := by
      intro s hs z
      refine (h3 s hs.1 z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
      exact mul_le_mul_of_nonneg_left hs.2 hL.le
    have hsh : ∀ (s : ℝ) (z : NearPhase), shift3D s (z.1 + c, z.2) = ((shift3D s z).1 + c, z.2) := by
      intro s z
      unfold shift3D
      ext i
      · simp only [Pi.add_apply]; abel
      · rfl
    have h := lin_mild_unique hZ5 (u := u) hm0 htemp ht (B := 2 * A * Real.exp (L * t)) (by positivity)
      (f1 := S G0) (f2 := fun s z => S G0 s (z.1 + c, z.2)) h1
      (h1.comp (by fun_prop : Measurable fun q : ℝ × NearPhase => (q.1, (q.2.1 + c, q.2.2))))
      hbd (fun s hs z => hbd s hs (z.1 + c, z.2))
      (by funext z; rw [h2])
      (fun z s hs => by rw [h2]; exact h5 z s hs.1)
      (fun z s hs => by
        have h6 := h5 (z.1 + c, z.2) s hs.1
        simp only [hsh] at h6
        rw [h2]
        exact h6) t ⟨ht, le_rfl⟩
    exact (congrFun h (x, v)).symm
  let b : ℝ → Vec3 → ℝ := fun t v => S G0 t (0, v)
  have hb : ∀ t ≥ 0, ∀ z : NearPhase, S G0 t z = b t z.2 := by
    intro t ht z
    have := hinv t ht z.1 0 z.2
    rw [zero_add] at this
    exact this
  have hbm : Measurable (Function.uncurry b) :=
    h1.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1, ((0 : Torus3), q.2)))
  have hbX : ∀ t ≥ 0, LinXBound M (2 * A * Real.exp (L * t)) (b t) := fun t ht =>
    ⟨hbm.comp (by fun_prop : Measurable fun v : Vec3 => (t, v)), fun v => h3 t ht (0, v)⟩
  have hb0 : b 0 = g0 := by funext v; change S G0 0 (0, v) = g0 v; rw [h2]
  have hbz : ∀ t ≥ 0, ZM (b t) := by
    intro t ht
    obtain ⟨i0, i1, i2, _, _⟩ := lin_xBound_integrable hm0 htemp (by positivity) (hbX t ht)
    refine (zm_lift (hbX t ht).1 i0 i1 i2).mp ?_
    have h6 : NearZeroMoments (S G0 0) := by
      obtain ⟨j0, j1, j2, _, _⟩ := lin_xBound_integrable hm0 htemp hA hg0
      rw [h2]; exact (zm_lift hg0.1 j0 j1 j2).mpr hz0
    have h7 := lin_zero_moments_all hZ5 (u := u) hm0 htemp (A := 2 * A * Real.exp (L * t)) (by positivity) ht
      (g := S G0) h1 (fun s hs z => by
        refine (h3 s hs.1 z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
        exact mul_le_mul_of_nonneg_left hs.2 hL.le)
      (fun z s hs => by rw [h2]; exact h5 z s hs.1) h6 t ⟨ht, le_rfl⟩
    have e : (fun z : NearPhase => b t z.2) = S G0 t := by funext z; exact (hb t ht z).symm
    rw [e]; exact h7
  refine ⟨b, hbm, hb0, fun t ht => ⟨_, by positivity, hbX t ht⟩, hbz, ?_, ?_⟩
  · intro v t ht
    obtain ⟨h6, h7⟩ := h5 (0, v) t ht
    have he : ∀ s, 0 ≤ s → linOpL M (fun w => S G0 s ((shift3D s ((0 : Torus3), v)).1, w)) v =
        linOpL M (b s) v := by
      intro s hs
      congr 1
      funext w
      exact hb s hs _
    constructor
    · refine h6.congr fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      exact he s hs.1.le
    · rw [hb t ht] at h7
      change b t v = _ at h7
      rw [h7]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      exact he s hs.1
  · intro t ht
    let E : ℝ → ℝ := fun s => ∫ v, b s v ^ 2 / M v
    let Ds : ℝ → ℝ := fun s => ∫ z : NearPhase,
        (nu M z.2 * S G0 s z ^ 2 / M z.2 - linOpK M (fun w => S G0 s (z.1, w)) z.2 * S G0 s z / M z.2)
    have hsq : ∀ s ≥ 0, (∫ z : NearPhase, S G0 s z ^ 2 / M z.2) = E s := by
      intro s hs
      obtain ⟨_, _, _, _, hi⟩ := lin_xBound_integrable hm0 htemp (by positivity) (hbX s hs)
      have hm : Measurable fun v => b s v ^ 2 / M v := ((hbX s hs).1.pow_const 2).div hMm
      change _ = ∫ v, b s v ^ 2 / M v
      rw [← (near_lift_integral _ hm hi).2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hb s hs z]
    have hen : ∀ s ∈ Icc 0 t, Integrable (fun p : ℝ × NearPhase => nu M p.2.2 * S G0 p.1 p.2 ^ 2 / M p.2.2)
          ((volume.restrict (Ioc (0 : ℝ) s)).prod volume) ∧
        Integrable (fun p : ℝ × NearPhase =>
          linOpK M (fun w => S G0 p.1 (p.2.1, w)) p.2.2 * S G0 p.1 p.2 / M p.2.2)
          ((volume.restrict (Ioc (0 : ℝ) s)).prod volume) ∧
        E s + 2 * (∫ r in Ioc (0 : ℝ) s, Ds r) = E 0 := by
      intro s hs
      have h := lin_energy_identity hZ5 (u := u) hm0 htemp (A := 2 * A * Real.exp (L * s)) (by positivity) hs.1
        (g := S G0) h1 (fun r hr z => by
          refine (h3 r hr.1 z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith))
          exact mul_le_mul_of_nonneg_left hr.2 hL.le)
        (fun z r hr => by rw [h2]; exact h5 z r hr.1)
      obtain ⟨i1, i2, h⟩ := h
      rw [hsq s hs.1, hsq 0 le_rfl] at h
      exact ⟨i1, i2, h⟩
    obtain ⟨j1, j2, _⟩ := hen t ⟨ht, le_rfl⟩
    have hDi : IntervalIntegrable Ds volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      exact (j1.sub j2).integral_prod_left
    have hgapD : ∀ᵐ s ∂volume.restrict (Ioc 0 t), c * ν * E s ≤ Ds s := by
      filter_upwards [j1.prod_right_ae, j2.prod_right_ae, ae_restrict_mem measurableSet_Ioc] with s hs1 hs2 hst
      have hs0 : 0 ≤ s := hst.1.le
      have e1 : (fun z : NearPhase => nu M z.2 * S G0 s z ^ 2 / M z.2) =
          fun z => nu M z.2 * b s z.2 ^ 2 / M z.2 := by
        funext z; rw [hb s hs0 z]
      have e2 : (fun z : NearPhase => linOpK M (fun w => S G0 s (z.1, w)) z.2 * S G0 s z / M z.2) =
          fun z => linOpK M (b s) z.2 * b s z.2 / M z.2 := by
        funext z
        have : (fun w => S G0 s (z.1, w)) = b s := by funext w; exact hb s hs0 _
        rw [this, hb s hs0 z]
      rw [e1] at hs1
      rw [e2] at hs2
      have hi1 : Integrable fun v => nu M v * b s v ^ 2 / M v := by
        obtain ⟨x, hx⟩ := (Integrable.prod_right_ae (μ := (volume : Measure Torus3)) hs1).exists
        exact hx
      have hi2 : Integrable fun v => linOpK M (b s) v * b s v / M v := by
        obtain ⟨x, hx⟩ := (Integrable.prod_right_ae (μ := (volume : Measure Torus3)) hs2).exists
        exact hx
      obtain ⟨_, _, _, _, hi3⟩ := lin_xBound_integrable hm0 htemp (by positivity) (hbX s hs0)
      have hz := hbz s hs0
      have hg := hgap (b s) (hbX s hs0).1 hi1 hz.1 hz.2.1 hz.2.2
      have e3 : Ds s = ∫ v, (nu M v * b s v ^ 2 / M v - linOpK M (b s) v * b s v / M v) := by
        have hm2 : Measurable fun v => nu M v * b s v ^ 2 / M v - linOpK M (b s) v * b s v / M v := by
          have h8 : Measurable (nu M) := nu_meas' hMm
          have h9 := (hbX s hs0).1
          obtain ⟨Ck, _, hrow⟩ := grad_row_estimate m0 temp u hm0 htemp
          have h10 := (lin_K_xBound hZ5 hm0 htemp (by positivity) hrow (hbX s hs0)).1
          exact ((h8.mul (h9.pow_const 2)).div hMm).sub ((h10.mul h9).div hMm)
        rw [← (near_lift_integral _ hm2 (hi1.sub hi2)).2]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        exact congrArg₂ (· - ·) (congrFun e1 z) (congrFun e2 z)
      have e4 : -(∫ v, linOpL M (b s) v * b s v / M v) =
          ∫ v, (nu M v * b s v ^ 2 / M v - linOpK M (b s) v * b s v / M v) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only [linOpL]; ring
      have h6 : ν * E s ≤ ∫ v, nu M v * b s v ^ 2 / M v := by
        rw [← integral_const_mul]
        refine integral_mono (hi3.const_mul ν) hi1 fun v => ?_
        have h7 : ν ≤ nu M v := (le_mul_of_one_le_right hν.le (one_le_ang v)).trans (hνl v)
        have h8 : 0 ≤ b s v ^ 2 / M v := div_nonneg (sq_nonneg _) (hMp v).le
        have := mul_le_mul_of_nonneg_right h7 h8
        simpa only [mul_div_assoc] using this
      rw [e3, ← e4]
      refine le_trans ?_ hg
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h6 hc.le
    have hfin := scalar_exp (y := E) (D := fun s => -(2 * Ds s)) (μ := 2 * (c * ν)) ht (by positivity)
      (hDi.const_mul 2).neg
      (fun s hs => by
        have h6 := (hen s hs).2.2
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hs.1]
        linarith)
      (by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        filter_upwards [hgapD] with s hs
        linarith)
    change E t ≤ _
    have e0 : E 0 = ∫ v, g0 v ^ 2 / M v := by simp only [E, hb0]
    rw [← e0]; exact hfin

set_option maxHeartbeats 1600000 in
/-- The solution of the linear equation decays exponentially in the norm with the weight `p`. -/
lemma flow_decay (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ lam > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ A > 0, ∀ g0 : Vec3 → ℝ, Measurable g0 →
      (∀ v, ang v ^ 2 / Real.sqrt (stdGas v) * |g0 v| ≤ A) → ZM g0 →
      ∃ b : ℝ → Vec3 → ℝ, Measurable (Function.uncurry b) ∧ b 0 = g0 ∧ (∀ t ≥ 0, ZM (b t)) ∧
        (∀ T ≥ 0, HomLinS 0 T b (fun _ _ => 0)) ∧
        ∀ t ≥ 0, ∀ v, ang v ^ p * |b t v| ≤ C * Real.exp (-(lam * t)) * A := by
  have hZ5 := H.carleman
  have hMp := hom_std_pos
  obtain ⟨ν, hν, hνl⟩ := hom_std_nu
  obtain ⟨Ck, hCk, hrow⟩ := grad_row_estimate 1 1 0 one_pos one_pos
  obtain ⟨K2, hK2, hK2b⟩ := hom_std_bound (2 * p) (by linarith)
  obtain ⟨μ, hμ, hflow⟩ := flow_raw H (u := 0) one_pos one_pos
  let J := ∫ w, nearWeight w
  have hJ : 0 ≤ J := integral_nonneg fun w => by unfold nearWeight; positivity
  let C1 := Real.sqrt K2 * ((Ck + J) / 2)
  have hC1 : 0 ≤ C1 := by positivity
  have hC1ν : 0 ≤ C1 / ν := by positivity
  have hsK : 0 ≤ Real.sqrt K2 := Real.sqrt_nonneg _
  refine ⟨min (ν / 2) (μ / 4), lt_min (by positivity) (by positivity), 1 + Real.sqrt K2 + 2 * (C1 / ν), by linarith, ?_⟩
  intro A hA g0 hg0 hg0b hz0
  have hg0X : LinXBound stdGas A g0 := ⟨hg0, hg0b⟩
  obtain ⟨b, hbm, hb0, hbX, hbz, hbs, hbe⟩ := hflow A hA.le g0 hg0X hz0
  change ∀ t ≥ 0, ∃ B ≥ 0, LinXBound stdGas B (b t) at hbX
  change ∀ v, ∀ t ≥ 0, IntervalIntegrable (fun s => linOpL stdGas (b s) v) volume 0 t ∧
        b t v = g0 v + ∫ s in (0 : ℝ)..t, linOpL stdGas (b s) v at hbs
  change ∀ t ≥ 0, ∫ v, b t v ^ 2 / stdGas v ≤ (∫ v, g0 v ^ 2 / stdGas v) * Real.exp (-(μ * t)) at hbe
  have hen0 : ∫ v, g0 v ^ 2 / stdGas v ≤ A ^ 2 * J := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun v => div_nonneg (sq_nonneg _) (hMp v).le)
      (nearWeight_integrable.const_mul _) (Eventually.of_forall fun v => ?_)
    have h1 := hg0X.2 v
    have h2 : (linXWeight stdGas v * |g0 v|) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (linXWeight_pos (hMp v)).le (abs_nonneg _)) h1 2
    have h3 : (linXWeight stdGas v * |g0 v|) ^ 2 = (ang v ^ 2) ^ 2 * (g0 v ^ 2 / stdGas v) := by
      unfold linXWeight
      rw [mul_pow, div_pow, Real.sq_sqrt (hMp v).le, sq_abs]; ring
    rw [h3] at h2
    have h4 : 0 < (ang v ^ 2) ^ 2 := by have := ang_pos v; positivity
    change g0 v ^ 2 / stdGas v ≤ A ^ 2 * nearWeight v
    unfold nearWeight
    rw [← ang_sq, ← div_eq_mul_inv, le_div_iff₀ h4, mul_comm]
    exact h2
  have hsM : ∀ v, ang v ^ p * Real.sqrt (stdGas v) ≤ Real.sqrt K2 := by
    intro v
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := hom_unweight.mpr (hK2b v)
    rw [mul_pow, Real.sq_sqrt (hMp v).le, ← Real.rpow_natCast (ang v ^ p) 2, ← Real.rpow_mul (ang_pos v).le]
    have e : p * ((2 : ℕ) : ℝ) = 2 * p := by push_cast; ring
    rw [e]; exact h1
  -- the datum
  have hg0p : ∀ v, ang v ^ p * |g0 v| ≤ Real.sqrt K2 * A := by
    intro v
    have h1 := hg0b v
    have hs := Real.sqrt_pos.mpr (hMp v)
    have h2 : |g0 v| ≤ Real.sqrt (stdGas v) * A := by
      have h3 : 1 ≤ ang v ^ 2 := one_le_pow₀ (one_le_ang v)
      rw [div_mul_eq_mul_div, div_le_iff₀ hs] at h1
      calc |g0 v| ≤ ang v ^ 2 * |g0 v| := le_mul_of_one_le_left (abs_nonneg _) h3
        _ ≤ _ := by linarith
    calc _ ≤ ang v ^ p * (Real.sqrt (stdGas v) * A) := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (ang_pos v).le _)
      _ = (ang v ^ p * Real.sqrt (stdGas v)) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsM v) hA.le
  -- the integral operator is bounded by the energy
  have hK : ∀ t ≥ 0, ∀ v, ang v ^ p * |linOpK stdGas (b t) v| ≤ C1 * (Real.exp (-(μ / 2 * t)) * A) := by
    intro t ht v
    obtain ⟨B, hB, hX⟩ := hbX t ht
    let D := Real.exp (-(μ / 2 * t)) * A
    have hD : 0 < D := by positivity
    have hD2 : D ^ 2 = A ^ 2 * Real.exp (-(μ * t)) := by
      simp only [D]
      rw [mul_pow, ← Real.exp_nat_mul, mul_comm]; congr 2; push_cast; ring
    have hrep : linOpK stdGas (b t) v = Real.sqrt (stdGas v) *
        ∫ w : Vec3, gradKernel 1 1 0 v w * (b t w / Real.sqrt (stdGas w)) :=
      lin_K_eq_kernel hZ5 (u := 0) one_pos one_pos hB hX v
    obtain ⟨_, _, _, hsq, hsq'⟩ := lin_xBound_integrable (u := 0) one_pos one_pos hB hX
    change Integrable (fun v => (b t v / Real.sqrt (stdGas v)) ^ 2) at hsq
    have hsqe : ∫ w, (b t w / Real.sqrt (stdGas w)) ^ 2 ≤ D ^ 2 * J := by
      have h1 : ∫ w, (b t w / Real.sqrt (stdGas w)) ^ 2 = ∫ v, b t v ^ 2 / stdGas v := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [div_pow, Real.sq_sqrt (hMp w).le]
      rw [h1, hD2]
      refine (hbe t ht).trans ?_
      have h2 := mul_le_mul_of_nonneg_right hen0 (Real.exp_pos (-(μ * t))).le
      linarith
    have hI : |∫ w : Vec3, gradKernel 1 1 0 v w * (b t w / Real.sqrt (stdGas w))| ≤ (Ck + J) / 2 * D := by
      rw [← Real.norm_eq_abs]
      have hdom : ∀ w, ‖gradKernel 1 1 0 v w * (b t w / Real.sqrt (stdGas w))‖ ≤
          D / 2 * gradRow (gradKernel 1 1 0) v w + 1 / (2 * D) * (b t w / Real.sqrt (stdGas w)) ^ 2 := by
        intro w
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := grad_row_sq_le (gradKernel 1 1 0) v w
        have h2 := sq_abs (b t w / Real.sqrt (stdGas w))
        set x := |gradKernel 1 1 0 v w|
        set y := |b t w / Real.sqrt (stdGas w)|
        have h3 : x * y ≤ D / 2 * x ^ 2 + 1 / (2 * D) * y ^ 2 := by
          have h4 : D / 2 * x ^ 2 + 1 / (2 * D) * y ^ 2 - x * y = (D * x - y) ^ 2 / (2 * D) := by
            field_simp; ring
          have h5 : 0 ≤ (D * x - y) ^ 2 / (2 * D) := by positivity
          linarith
        rw [← h2]
        have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ D / 2)
        linarith
      refine (norm_integral_le_of_norm_le (((hrow v).1.const_mul _).add (hsq.const_mul _))
        (Eventually.of_forall hdom)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add ((hrow v).1.const_mul _) (hsq.const_mul _), integral_const_mul, integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left (hrow v).2 (by positivity : 0 ≤ D / 2)
      have h2 := mul_le_mul_of_nonneg_left hsqe (by positivity : 0 ≤ 1 / (2 * D))
      have h3 : 1 / (2 * D) * (D ^ 2 * J) = J / 2 * D := by field_simp
      linarith
    rw [hrep, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
    calc _ ≤ Real.sqrt K2 * ((Ck + J) / 2 * D) :=
          mul_le_mul (hsM v) hI (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by simp only [C1, D]; ring
  -- the decay along a path
  have hpath : ∀ v, ∀ a t κ : ℝ, 0 ≤ a → a ≤ t → 0 ≤ κ →
      (∀ s ∈ Icc a t, ang v ^ p * |linOpK stdGas (b s) v| ≤ C1 * κ) →
      ang v ^ p * |b t v| ≤ Real.exp (-(ν * (t - a))) * (ang v ^ p * |b a v|) + C1 / ν * κ := by
    intro v a t κ ha hat hκ hKs
    have hq := Real.rpow_pos_of_pos (ang_pos v) p
    have hNν : ν ≤ nu stdGas v := (le_mul_of_one_le_right hν.le (one_le_ang v)).trans (hνl v)
    let A' := (ang v ^ p)⁻¹ * (C1 / ν * κ)
    have hA' : 0 ≤ A' := by positivity
    have hsub : uIcc a t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc_left ha
    obtain ⟨h2, _⟩ := hom_scalar (y := fun s => b s v) (D := fun s => linOpL stdGas (b s) v)
      (N := fun _ => nu stdGas v) (A := A') (B := nu stdGas v) (ν := ν) hat hA' hν.le measurable_const
      (Eventually.of_forall fun s => ⟨hNν, le_rfl⟩) ((hbs v t (ha.trans hat)).1.mono_set hsub)
      (fun s hs => by
        have h3 := (hbs v s (ha.trans hs.1)).2
        have h4 := (hbs v a ha).2
        have h5 := (hbs v a ha).1
        have h6 : IntervalIntegrable (fun s => linOpL stdGas (b s) v) volume a s :=
          (hbs v s (ha.trans hs.1)).1.mono_set (by
            rw [uIcc_of_le hs.1, uIcc_of_le (ha.trans hs.1)]; exact Icc_subset_Icc_left ha)
        rw [h3, h4, add_assoc, intervalIntegral.integral_add_adjacent_intervals h5 h6])
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have e : linOpL stdGas (b s) v + nu stdGas v * b s v = linOpK stdGas (b s) v := by
          unfold linOpL; ring
        rw [e]
        have h3 : |linOpK stdGas (b s) v| ≤ (ang v ^ p)⁻¹ * (C1 * κ) := by
          rw [← div_eq_inv_mul, le_div_iff₀ hq, mul_comm]; exact hKs s hs
        refine h3.trans ?_
        have h4 : (ang v ^ p)⁻¹ * (C1 * κ) = A' * ν := by simp only [A']; field_simp
        rw [h4]
        exact mul_le_mul_of_nonneg_left hNν hA')
    calc _ ≤ ang v ^ p * (Real.exp (-(ν * (t - a))) * |b a v| + A') := mul_le_mul_of_nonneg_left h2 hq.le
      _ = Real.exp (-(ν * (t - a))) * (ang v ^ p * |b a v|) + ang v ^ p * A' := by ring
      _ = _ := by
        have h5 : ang v ^ p * A' = C1 / ν * κ := by simp only [A']; field_simp
        rw [h5]
  refine ⟨b, hbm, hb0, hbz, ?_, ?_⟩
  · intro T hT
    refine Eventually.of_forall fun v => ?_
    simp only [lin_two_Qbilin_eq_L, add_zero]
    refine ⟨(hbs v T hT).1, fun s hs => ?_⟩
    rw [hb0]; exact (hbs v s hs.1).2
  · intro t ht v
    set lam := min (ν / 2) (μ / 4) with hlam
    have hlam1 : lam ≤ ν / 2 := min_le_left _ _
    have hlam2 : lam ≤ μ / 4 := min_le_right _ _
    have ht2 : 0 ≤ t / 2 := by linarith
    have hhalf : ang v ^ p * |b (t / 2) v| ≤ Real.sqrt K2 * A + C1 / ν * A := by
      refine (hpath v 0 (t / 2) A le_rfl ht2 hA.le fun s hs => ?_).trans ?_
      · refine (hK s hs.1 v).trans (mul_le_mul_of_nonneg_left ?_ hC1)
        refine mul_le_of_le_one_left hA.le (Real.exp_le_one_iff.mpr ?_)
        have := mul_nonneg hμ.le hs.1; linarith
      · rw [hb0]
        have h1 : Real.exp (-(ν * (t / 2 - 0))) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have := mul_nonneg hν.le ht2; linarith)
        have h2 : 0 ≤ ang v ^ p * |g0 v| := mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) (abs_nonneg _)
        have h3 := mul_le_of_le_one_left h2 h1
        linarith [hg0p v]
    have hfull := hpath v (t / 2) t (Real.exp (-(lam * t)) * A) ht2 (by linarith) (by positivity) (fun s hs => by
      refine (hK s (ht2.trans hs.1) v).trans (mul_le_mul_of_nonneg_left ?_ hC1)
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hA.le
      have h1 := mul_le_mul_of_nonneg_right hlam2 ht
      have h2 := mul_le_mul_of_nonneg_left hs.1 hμ.le
      linarith)
    have he : Real.exp (-(ν * (t - t / 2))) ≤ Real.exp (-(lam * t)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_right hlam1 ht
      linarith
    have h0 : 0 ≤ ang v ^ p * |b (t / 2) v| := mul_nonneg (Real.rpow_nonneg (ang_pos v).le _) (abs_nonneg _)
    have h1 := mul_le_mul he hhalf h0 (Real.exp_pos _).le
    have h2 : 0 ≤ Real.exp (-(lam * t)) * A := by positivity
    calc _ ≤ Real.exp (-(lam * t)) * (Real.sqrt K2 * A + C1 / ν * A) + C1 / ν * (Real.exp (-(lam * t)) * A) := by
          linarith
      _ ≤ _ := by linarith

end GasFollowsEuler.HomNear
