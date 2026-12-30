-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomNearAuxC

public import GasFollowsEuler.Steps.ProfileAux

import all BoltzmannRelaxation.Proofs.PartB_Core

import all BoltzmannRelaxation.Proofs.PartB_NearBase

import Mathlib.Tactic

@[expose] public section

/-! # The nonlinear homogeneous equation near the Maxwellian

The bound on a bounded time interval and the conservation of the moments come from the solution on the torus
that `near_bounded_window` constructs; it agrees with the given solution. -/

namespace GasFollowsEuler.HomNear

open MeasureTheory Set Filter BoltzmannRelaxation

open GasFollowsEuler.Profile (VelSol)

open scoped ENNReal Topology

private lemma ae_phase {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3, P v) : ∀ᵐ z : NearPhase, P z.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

private lemma ae_vel {P : Vec3 → Prop} (h : ∀ᵐ z : NearPhase, P z.2) : ∀ᵐ v : Vec3, P v := by
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod (μ := (volume : Measure Torus3)) h).exists
  exact hx

private lemma vel_shift {p c : ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : VelSol p φ g₀) (hc : 0 ≤ c) :
    VelSol p (fun t => φ (t + c)) (φ c) := by
  refine ⟨h.meas.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1 + c, q.2)),
    fun t ht v => h.nonneg _ (by linarith) v, fun T hT => ?_, ?_, ?_⟩
  · obtain ⟨W, hW0, hW⟩ := h.bounded (T + c) (by linarith)
    exact ⟨W, hW0, fun t ht => hW _ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · simp only [zero_add]; exact EventuallyEq.rfl
  · filter_upwards [h.mild] with v hv t ht
    have h1 := hv c hc
    have h2 := hv (t + c) (by linarith)
    have hi : IntervalIntegrable (fun s => Q (φ s) v) volume c (t + c) :=
      h2.1.mono_set (by
        rw [uIcc_of_le (by linarith : c ≤ t + c), uIcc_of_le (by linarith : 0 ≤ t + c)]
        exact Icc_subset_Icc_left hc)
    constructor
    · have := hi.comp_add_right c
      simpa using this
    · have h3 : (∫ s in (0 : ℝ)..t, Q (φ (s + c)) v) = ∫ s in c..(t + c), Q (φ s) v := by
        have := intervalIntegral.integral_comp_add_right (a := 0) (b := t) (fun s => Q (φ s) v) c
        rwa [zero_add] at this
      rw [zero_add, h3, h2.2, h1.2, add_assoc, intervalIntegral.integral_add_adjacent_intervals h1.1 hi]

private lemma std_moments : Integrable stdGas ∧ Integrable (fun v => stdGas v • v) ∧
    Integrable (fun v => ‖v‖ ^ 2 * stdGas v) ∧ (∫ v, stdGas v) = 1 ∧ (∫ v, stdGas v • v) = 0 ∧
    (∫ v, ‖v‖ ^ 2 * stdGas v) = 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := near_maxwellian_moments one_pos one_pos (0 : Vec3)
  have hm0 : (∫ v, stdGas v) = 1 := integral_maxwellian one_pos (0 : Vec3)
  have hm1 : (∫ v, stdGas v • v) = (1 : ℝ) • (0 : Vec3) := integral_maxwellian_smul one_pos (0 : Vec3)
  refine ⟨h0, h1, h2, hm0, by rw [hm1, smul_zero], ?_⟩
  have h3' : (∫ v, ‖v‖ ^ 2 * stdGas v) = 1 * (‖(0 : Vec3)‖ ^ 2 + 3 * 1) := h3
  rw [h3']; norm_num

lemma zm_iff {g : Vec3 → ℝ}
    (hg : Integrable g ∧ Integrable (fun v => g v • v) ∧ Integrable (fun v => ‖v‖ ^ 2 * g v)) :
    ZM (fun v => g v - stdGas v) ↔ (∫ v, g v) = 1 ∧ (∫ v, g v • v) = 0 ∧ (∫ v, ‖v‖ ^ 2 * g v) = 3 := by
  obtain ⟨i0, i1, i2, m0, m1, m2⟩ := std_moments
  have e0 : ∫ v, (g v - stdGas v) = (∫ v, g v) - 1 := by rw [integral_sub hg.1 i0, m0]
  have e1 : ∫ v, (g v - stdGas v) • v = ∫ v, g v • v := by
    simp only [sub_smul]
    rw [integral_sub hg.2.1 i1, m1, sub_zero]
  have e2 : ∫ v, ‖v‖ ^ 2 * (g v - stdGas v) = (∫ v, ‖v‖ ^ 2 * g v) - 3 := by
    simp only [mul_sub]
    rw [integral_sub hg.2.2 i2, m2]
  unfold ZM
  rw [e0, e1, e2, sub_eq_zero, sub_eq_zero]

/-! ### The bound on a bounded time interval -/

set_option maxHeartbeats 1000000 in
/-- Two solutions on the torus with the same datum agree on a bounded time interval. -/
private lemma torus_unique (H : CitedInputs) {p T P : ℝ} (hp : 6 < p) (hT : 0 ≤ T) (hP : 0 ≤ P)
    {F k : ℝ → NearPhase → ℝ} (hFm : Measurable (Function.uncurry F)) (hkm : Measurable (Function.uncurry k))
    (hFn : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ F s z) (hkn : ∀ s ∈ Icc 0 T, ∀ z, 0 ≤ k s z)
    (hFb : ∀ s ∈ Icc 0 T, ∀ᵐ z : NearPhase, ang z.2 ^ p * |F s z| ≤ P)
    (hkb : ∀ s ∈ Icc 0 T, ∀ᵐ z : NearPhase, ang z.2 ^ p * |k s z| ≤ P)
    (hFc : ∀ᵐ z : NearPhase, ∀ s ∈ Icc 0 T, NearChar F z s) (hkc : ∀ᵐ z : NearPhase, ∀ s ∈ Icc 0 T, NearChar k z s)
    (h0 : F 0 =ᵐ[volume] k 0) : ∀ t ∈ Icc 0 T, F t =ᵐ[volume] k t := by
  obtain ⟨Cq, hCq, hstab⟩ := lem_L1stab H.gainLoss p hp
  have hchar : ∀ {f : ℝ → NearPhase → ℝ} {z : NearPhase} {s : ℝ}, NearChar f z s →
      f s (shift3D s z) = f 0 z + ∫ r in (0 : ℝ)..s, Q (fun u => f r ((shift3D r z).1, u)) z.2 := by
    intro f z s h
    exact h.2
  have hle := hstab T P hT hP F k hFm hkm (fun s hs z => ⟨hFn s hs z, hkn s hs z⟩)
    (fun s hs => ⟨near_sup_of_ae_bound (hFb s hs), near_sup_of_ae_bound (hkb s hs)⟩)
    (by
      filter_upwards [hFc, hkc] with z h1 h2 s hs
      exact ⟨hchar (h1 s hs), hchar (h2 s hs)⟩)
  have h00 : (∫ z : NearPhase, ang z.2 ^ 2 * |F 0 z - k 0 z|) = 0 := by
    have e : (fun z : NearPhase => ang z.2 ^ 2 * |F 0 z - k 0 z|) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [h0] with z hz
      rw [hz]; simp
    rw [integral_congr_ae e]; simp
  intro t ht
  have h1 := hle t ht
  rw [h00, mul_zero] at h1
  let D : NearPhase → ℝ := fun z => ang z.2 ^ 2 * |F t z - k t z|
  have hD0 (z : NearPhase) : 0 ≤ D z := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hFtm : Measurable (F t) := hFm.comp (measurable_const.prodMk measurable_id)
  have hktm : Measurable (k t) := hkm.comp (measurable_const.prodMk measurable_id)
  have hDm : Measurable D :=
    ((measurable_ang.comp measurable_snd).pow_const (2 : ℕ)).mul
      (continuous_abs.measurable.comp (hFtm.sub hktm))
  obtain ⟨hWi, _⟩ := near_lift_integral nearWeight (by unfold nearWeight; fun_prop) nearWeight_integrable
  have hDi : Integrable D := by
    apply (hWi.const_mul (P + P)).mono' hDm.aestronglyMeasurable
    filter_upwards [hFb t ht, hkb t ht] with z hz hz'
    have hdiff : ang z.2 ^ p * |F t z - k t z| ≤ P + P := by
      have h2 := mul_le_mul_of_nonneg_left (abs_sub (F t z) (k t z)) (Real.rpow_nonneg (ang_pos z.2).le p)
      rw [mul_add] at h2
      exact h2.trans (add_le_add hz hz')
    change ‖D z‖ ≤ (P + P) * nearWeight z.2
    rw [Real.norm_of_nonneg (hD0 z)]
    unfold D
    rw [mul_comm]
    exact near_perturbation_weight hp (add_nonneg hP hP) z.2 _ hdiff
  have hzero : (∫ z, D z) = 0 := le_antisymm h1 (integral_nonneg hD0)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hD0 hDi).mp hzero] with z hz
  change ang z.2 ^ 2 * |F t z - k t z| = 0 at hz
  have hw : ang z.2 ^ 2 ≠ 0 := (sq_pos_of_pos (ang_pos z.2)).ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hw))

set_option maxHeartbeats 800000 in
private lemma apriori (H : CitedInputs) {p : ℝ} (hp : 6 < p) {T : ℝ} (hT : 0 < T) :
    ∃ B ≥ (1 : ℝ), ∃ r > (0 : ℝ), ∀ (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ), VelSol p φ g₀ →
      ZM (fun v => φ 0 v - stdGas v) → ∀ d ∈ Ioc 0 r, (∀ᵐ v : Vec3, ang v ^ p * |φ 0 v - stdGas v| ≤ d) →
      ∀ t ∈ Icc 0 T, (∀ᵐ v : Vec3, ang v ^ p * |φ t v - stdGas v| ≤ B * d) ∧ ZM (fun v => φ t v - stdGas v) := by
  have hZ4 := H.gainLoss
  obtain ⟨B, r, hB, hr, hsolve⟩ := near_bounded_window hZ4 H.carleman p 1 1 0 hp one_pos one_pos T hT
  obtain ⟨W, hW, hWb⟩ := hom_std_bound p (by linarith)
  refine ⟨B, hB, r, hr, ?_⟩
  intro φ g₀ hφ hz0 d hd h0
  have hB0 : 0 ≤ B := by linarith
  have hd0 := hd.1
  have hφm : ∀ s, Measurable (φ s) := fun s => hφ.meas.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))
  obtain ⟨Wt, hWt0, hWt⟩ := hφ.bounded T hT.le
  have hφb : ∀ s ∈ Icc 0 T, ∀ᵐ v : Vec3, ang v ^ p * |φ s v| ≤ Wt := fun s hs =>
    (hom_velNorm_iff hWt0 (φ s)).mp (hWt s hs)
  have hφi : ∀ s ∈ Icc 0 T, Integrable (φ s) ∧ Integrable (fun v => φ s v • v) ∧
      Integrable (fun v => ‖v‖ ^ 2 * φ s v) := fun s hs => int_moments (by linarith) (hφm s) (hφb s hs)
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let F : ℝ → NearPhase → ℝ := fun s z => φ s z.2
  have hFm : Measurable (Function.uncurry F) :=
    hφ.meas.comp (by fun_prop : Measurable fun q : ℝ × NearPhase => (q.1, q.2.2))
  -- moments of the datum
  have hz := (zm_iff (hφi 0 h0T)).mp hz0
  have hmom : HasMoments3D (F 0) 1 0 1 := by
    refine ⟨one_pos, one_pos, ?_, ?_, ?_⟩
    · exact (near_lift_integral (φ 0) (hφm 0) (hφi 0 h0T).1).2.trans hz.1
    · rw [smul_zero]
      exact (near_lift_integral (fun v => φ 0 v • v) ((hφm 0).smul measurable_id) (hφi 0 h0T).2.1).2.trans hz.2.1
    · refine (near_lift_integral (fun v => ‖v‖ ^ 2 * φ 0 v) ((measurable_norm.pow_const 2).mul (hφm 0))
        (hφi 0 h0T).2.2).2.trans (hz.2.2.trans ?_)
      norm_num
  have herr : nearError p (maxwellian 1 0 1) (F 0) ≤ ENNReal.ofReal d :=
    near_sup_of_ae_bound (f := fun z => F 0 z - maxwellian 1 0 1 z.2) (ae_phase h0)
  obtain ⟨a, ha, haz, hab, han, hae, _⟩ := near_normalize_data hp hd0.le (F 0)
    ((hφm 0).comp measurable_snd) (fun z => hφ.nonneg 0 le_rfl z.2) hmom herr
  obtain ⟨h, hprof⟩ := hsolve 1 0 1 one_pos one_pos (fun v => by
    simp only [sub_self, abs_zero, mul_zero]; exact hr.le) d hd a ha haz hab han
  obtain ⟨hhm, hh0, _, hhb, hhn, hhc⟩ := hprof
  let k : ℝ → NearPhase → ℝ := fun s => nearState (maxwellian 1 0 1) d (h s)
  have hkm : Measurable (Function.uncurry k) :=
    (hom_std_cont.measurable.comp measurable_snd.snd).add (measurable_const.mul hhm)
  have hkb : ∀ s ∈ Icc 0 T, ∀ z, ang z.2 ^ p * |k s z| ≤ W + d * B := by
    intro s hs z
    have h1 : |k s z| ≤ |stdGas z.2| + d * |h s z| := by
      have := abs_add_le (stdGas z.2) (d * h s z)
      rwa [abs_mul, abs_of_pos hd0] at this
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (ang_pos z.2).le p)
    have h3 : ang z.2 ^ p * |stdGas z.2| ≤ W := by
      rw [abs_of_pos (hom_std_pos _)]; exact hom_unweight.mpr (hWb _)
    have h4 := mul_le_mul_of_nonneg_left (hhb s hs z) hd0.le
    rw [mul_add] at h2
    linarith
  have hk0 : 0 ≤ W + d * B := by positivity
  have hFc : ∀ᵐ z : NearPhase, ∀ s ∈ Icc 0 T, NearChar F z s := by
    filter_upwards [ae_phase hφ.mild] with z hz s hs
    have h1 := hz s hs.1
    exact ⟨h1.1, h1.2⟩
  have h00 : F 0 =ᵐ[volume] k 0 := by
    filter_upwards [hae] with z hz
    have : k 0 z = F 0 z := by
      change nearState (maxwellian 1 0 1) d (h 0) z = _
      rw [hh0]; exact hz.symm
    exact this.symm
  have heq : ∀ t ∈ Icc 0 T, F t =ᵐ[volume] k t :=
    torus_unique H hp hT.le (le_max_of_le_left hWt0 : 0 ≤ max Wt (W + d * B)) hFm hkm
      (fun s hs z => hφ.nonneg s hs.1 z.2) hhn
      (fun s hs => ae_phase ((hφb s hs).mono fun v hv => hv.trans (le_max_left _ _)))
      (fun s hs => Eventually.of_forall fun z => (hkb s hs z).trans (le_max_right _ _)) hFc
      (Eventually.of_forall hhc) h00
  intro t ht
  refine ⟨?_, ?_⟩
  · refine ae_vel ?_
    filter_upwards [heq t ht] with z hz
    have e : φ t z.2 - stdGas z.2 = d * h t z := by
      have : φ t z.2 = stdGas z.2 + d * h t z := hz
      rw [this]; ring
    rw [e, abs_mul, abs_of_pos hd0]
    have := mul_le_mul_of_nonneg_left (hhb t ht z) hd0.le
    linarith
  · -- conservation
    have hcons : ∀ ψ : Vec3 → ℝ, Measurable ψ → (∀ v, |ψ v| ≤ ang v ^ 2) →
        (∀ v w : Vec3, ∀ σ : Sphere2, ψ v + ψ w = ψ (vPost v w σ.1) + ψ (wPost v w σ.1)) →
        ∫ v, ψ v * φ t v = ∫ v, ψ v * φ 0 v := by
      intro ψ hψm hψb hψi
      have hlift : ∀ s ∈ Icc 0 T, ∫ v, ψ v * φ s v = ∫ z : NearPhase, ψ z.2 * k s z := by
        intro s hs
        have hi : Integrable fun v => ψ v * φ s v := by
          refine (int_sq (by linarith) (hφm s) (hφb s hs)).1.mono' (hψm.mul (hφm s)).aestronglyMeasurable
            (Eventually.of_forall fun v => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hψb v) (abs_nonneg _)
        rw [← (near_lift_integral (fun v => ψ v * φ s v) (hψm.mul (hφm s)) hi).2]
        refine integral_congr_ae ?_
        filter_upwards [heq s hs] with z hz
        change ψ z.2 * F s z = _
        rw [hz]
      rw [hlift t ht, hlift 0 h0T]
      rcases ht.1.eq_or_lt with h1 | h1
      · rw [← h1]
      · have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
        exact near_moment_conserved hp h1 hk0 hZ4 hkm (fun s hs z => hhn s (hsub s hs) z)
          (fun s hs z => hkb s (hsub s hs) z) (fun z s hs => hhc z s (hsub s hs)) ψ hψm hψb hψi
    refine (zm_iff (hφi t ht)).mpr ⟨?_, ?_, ?_⟩
    · have h1 := hcons (fun _ => 1) measurable_const
        (fun v => by rw [abs_one, ang_sq]; linarith [sq_nonneg ‖v‖]) (fun _ _ _ => rfl)
      simp only [one_mul] at h1
      rw [h1]; exact hz.1
    · ext j
      have h1 := hcons (fun v => v j) (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable
        (fun v => by
          have h1 : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
          have h2 : ‖v‖ ≤ ang v := norm_le_ang v
          have h3 : ang v ≤ ang v ^ 2 := by nlinarith [one_le_ang v]
          linarith)
        (fun v w σ => by
          have hv : (vPost v w σ.1 + wPost v w σ.1) j = (v + w) j := by
            unfold vPost wPost
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          simpa only [PiLp.add_apply] using hv.symm)
      have h2 : ∀ s ∈ Icc 0 T, ∫ v, v j * φ s v = (∫ v, φ s v • v) j := by
        intro s hs
        rw [← (coord_int (hφi s hs).2.1 j).2]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        ring
      rw [← h2 t ht, h1, h2 0 h0T, hz.2.1]
    · have h1 := hcons (fun v => ‖v‖ ^ 2) (continuous_norm.pow 2).measurable
        (fun v => by rw [abs_of_nonneg (sq_nonneg _), ang_sq]; linarith)
        (fun v w σ => (norm_sq_vPost_add_wPost v w σ).symm)
      rw [h1]; exact hz.2.2

/-! ### The contraction and its iteration -/

/-- `Q(M + h) = 2 Q(M, h) + Q(h)`. -/
private lemma Q_expand (H : CitedInputs) {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {f : Vec3 → ℝ} (hf : Measurable f)
    (hfb : ∀ᵐ w : Vec3, |f w - stdGas w| ≤ A * ang w ^ (-p)) (v : Vec3) :
    Q f v = 2 * Qbilin stdGas (fun w => f w - stdGas w) v + Q (fun w => f w - stdGas w) v := by
  obtain ⟨W, hW, hWb⟩ := hom_std_bound p (by linarith)
  have hMm : Measurable stdGas := hom_std_cont.measurable
  set h : Vec3 → ℝ := fun w => f w - stdGas w with hh
  have hhm : Measurable h := hf.sub hMm
  have hAW : 0 ≤ A + W := by linarith
  have hMb : ∀ᵐ w : Vec3, |stdGas w| ≤ (A + W) * ang w ^ (-p) := Eventually.of_forall fun w => by
    rw [abs_of_pos (hom_std_pos w)]
    exact (hWb w).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (ang_pos w).le _))
  have hhb : ∀ᵐ w : Vec3, |h w| ≤ (A + W) * ang w ^ (-p) := by
    filter_upwards [hfb] with w hw
    exact hw.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (ang_pos w).le _))
  have hfe : f = fun w => 1 * stdGas w + 1 * h w := by funext w; simp only [hh]; ring
  have hfb' : ∀ᵐ w : Vec3, |f w| ≤ (2 * (A + W)) * ang w ^ (-p) := by
    filter_upwards [hMb, hhb] with w h1 h2
    have : f w = stdGas w + h w := by simp only [hh]; ring
    rw [this]
    linarith [abs_add_le (stdGas w) (h w)]
  have hup : ∀ {u : Vec3 → ℝ}, (∀ᵐ w : Vec3, |u w| ≤ (A + W) * ang w ^ (-p)) →
      ∀ᵐ w : Vec3, |u w| ≤ (2 * (A + W)) * ang w ^ (-p) := by
    intro u hu
    filter_upwards [hu] with w hw
    exact hw.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (ang_pos w).le _))
  have h2 : 0 ≤ 2 * (A + W) := by linarith
  have e1 : Qbilin f f v = 1 * Qbilin f stdGas v + 1 * Qbilin f h v := by
    conv_lhs => rw [show Qbilin f f = Qbilin f (fun w => 1 * stdGas w + 1 * h w) from congrArg _ hfe]
    exact hom_Qbilin_lin H hp h2 hf hMm hhm hfb' (hup hMb) (hup hhb) 1 1 v
  have e2 : ∀ u : Vec3 → ℝ, Measurable u → (∀ᵐ w : Vec3, |u w| ≤ (A + W) * ang w ^ (-p)) →
      Qbilin f u v = 1 * Qbilin u stdGas v + 1 * Qbilin u h v := by
    intro u hum hub
    rw [hom_Qbilin_symm]
    conv_lhs => rw [show Qbilin u f = Qbilin u (fun w => 1 * stdGas w + 1 * h w) from congrArg _ hfe]
    exact hom_Qbilin_lin H hp h2 hum hMm hhm (hup hub) (hup hMb) (hup hhb) 1 1 v
  have hz : Q stdGas v = 0 := Q_maxwellian_eq_zero 1 1 0 v
  rw [hom_Q_eq] at hz
  rw [hom_Q_eq, hom_Q_eq, e1, e2 stdGas hMm hMb, e2 h hhm hhb, hz, hom_Qbilin_symm h stdGas]
  ring

set_option maxHeartbeats 1600000 in
private lemma nl_step (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ T > (0 : ℝ), ∃ B ≥ (1 : ℝ), ∃ r > (0 : ℝ), ∀ (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ), VelSol p φ g₀ →
      ZM (fun v => φ 0 v - stdGas v) → ∀ d ∈ Ioc 0 r, (∀ᵐ v : Vec3, ang v ^ p * |φ 0 v - stdGas v| ≤ d) →
      (∀ t ∈ Icc 0 T, ∀ᵐ v : Vec3, ang v ^ p * |φ t v - stdGas v| ≤ B * d) ∧
        (∀ᵐ v : Vec3, ang v ^ p * |φ T v - stdGas v| ≤ d / 2) ∧ ZM (fun v => φ T v - stdGas v) := by
  obtain ⟨T, hT, c, hc, hlin⟩ := linear_window H hp
  obtain ⟨B, hB, r, hr, hap⟩ := apriori H hp hT
  obtain ⟨C, hC, hquad⟩ := hom_Q_quad H hp
  have hB0 : 0 < B := by linarith
  have hC0 : 0 < C := by linarith
  let L := c * (C * B ^ 2)
  have hL : 0 ≤ L := by positivity
  refine ⟨T, hT, B, hB, min r (1 / (4 * (1 + L))), lt_min hr (by positivity), ?_⟩
  intro φ g₀ hφ hz0 d hd h0
  have hd0 := hd.1
  have hdr : d ≤ r := hd.2.trans (min_le_left _ _)
  have hdL : L * d ≤ 1 / 4 := by
    have h1 : d ≤ 1 / (4 * (1 + L)) := hd.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hall := hap φ g₀ hφ hz0 d ⟨hd0, hdr⟩ h0
  refine ⟨fun t ht => (hall t ht).1, ?_, (hall T ⟨hT.le, le_rfl⟩).2⟩
  have hφm : ∀ s, Measurable (φ s) := fun s => hφ.meas.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))
  have hMm : Measurable stdGas := hom_std_cont.measurable
  let u : ℝ → Vec3 → ℝ := fun t v => φ t v - stdGas v
  let q : ℝ → Vec3 → ℝ := fun t v => Q (u t) v
  have hum : Measurable (Function.uncurry u) := hφ.meas.sub (hMm.comp measurable_snd)
  have hBd : 0 < B * d := by positivity
  have hub : ∀ t ∈ Icc 0 T, ∀ᵐ w : Vec3, |u t w| ≤ B * d * ang w ^ (-p) := fun t ht => by
    filter_upwards [(hall t ht).1] with w hw
    exact hom_unweight.mp hw
  have hcl : SrcCl p T (C * (B * d) ^ 2) u q := by
    refine ⟨hum, hom_Q_meas (F := fun x : ℝ × Vec3 => u x.1 x.2) hum, ⟨B * d, fun t ht => (hall t ht).1⟩,
      fun t ht => (hall t ht).2, fun t ht => ?_, ?_⟩
    · exact hquad (u t) ((hφm t).sub hMm) (B * d) hBd (hub t ht)
    · filter_upwards [hφ.mild] with v hv
      have he : ∀ s ∈ Icc 0 T, Q (φ s) v = 2 * Qbilin stdGas (u s) v + q s v := fun s hs =>
        Q_expand H hp hBd.le (hφm s) (hub s hs) v
      constructor
      · refine (hv T hT.le).1.congr fun s hs => ?_
        rw [uIoc_of_le hT.le] at hs
        exact he s ⟨hs.1.le, hs.2⟩
      · intro s hs
        have h1 : (∫ r in (0 : ℝ)..s, (2 * Qbilin stdGas (u r) v + q r v)) = ∫ r in (0 : ℝ)..s, Q (φ r) v := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [uIcc_of_le hs.1] at hr
          exact (he r ⟨hr.1, hr.2.trans hs.2⟩).symm
        rw [h1]
        change φ s v - stdGas v = φ 0 v - stdGas v + _
        rw [(hv s hs.1).2]; ring
  have hfin := hlin (C * (B * d) ^ 2) (by positivity) u q hcl d hd0 h0
  filter_upwards [hfin] with v hv
  refine hv.trans ?_
  have h1 : c * (C * (B * d) ^ 2) = L * d * d := by simp only [L]; ring
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_right hdL hd0.le
  linarith

/-- Near the Maxwellian a solution with the same moments converges to it exponentially fast. -/
lemma vel_near (H : CitedInputs) {p : ℝ} (hp : 6 < p) :
    ∃ lam > (0 : ℝ), ∃ r > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ), VelSol p φ g₀ →
      ZM (fun v => φ 0 v - stdGas v) → ∀ d ∈ Ioc 0 r, (∀ᵐ v : Vec3, ang v ^ p * |φ 0 v - stdGas v| ≤ d) →
      ∀ t ≥ 0, ∀ᵐ v : Vec3, ang v ^ p * |φ t v - stdGas v| ≤ C * Real.exp (-lam * t) * d := by
  obtain ⟨T, hT, B, hB, r, hr, hstep⟩ := nl_step H hp
  have hB0 : 0 < B := by linarith
  refine ⟨Real.log 2 / T, div_pos (Real.log_pos (by norm_num)) hT, r, hr, 2 * B, by linarith, ?_⟩
  intro φ g₀ hφ hz0 d hd h0 t ht
  have hd0 := hd.1
  let dn : ℕ → ℝ := fun n => d / 2 ^ n
  have hdn0 : ∀ n, 0 < dn n := fun n => by positivity
  have hdnr : ∀ n, dn n ≤ r := fun n =>
    (div_le_self hd0.le (one_le_pow₀ (by norm_num))).trans hd.2
  have hdns : ∀ n, dn (n + 1) = dn n / 2 := fun n => by simp only [dn]; rw [pow_succ]; field_simp
  have hind : ∀ n : ℕ, ZM (fun v => φ (n * T) v - stdGas v) ∧
      ∀ᵐ v : Vec3, ang v ^ p * |φ (n * T) v - stdGas v| ≤ dn n := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, dn, pow_zero, div_one]
      exact ⟨hz0, h0⟩
    | succ n ih =>
      have hnT : 0 ≤ (n : ℝ) * T := by positivity
      have h1 := hstep (fun s => φ (s + n * T)) _ (vel_shift hφ hnT)
        (by simpa only [zero_add] using ih.1) (dn n) ⟨hdn0 n, hdnr n⟩ (by simpa only [zero_add] using ih.2)
      have e : ((n + 1 : ℕ) : ℝ) * T = T + n * T := by push_cast; ring
      rw [e, hdns]
      exact ⟨h1.2.2, h1.2.1⟩
  obtain ⟨n, s, hs, he⟩ := near_time_decompose hT t ht
  have hnT : 0 ≤ (n : ℝ) * T := by positivity
  have h1 := (hstep (fun s => φ (s + n * T)) _ (vel_shift hφ hnT)
    (by simpa only [zero_add] using (hind n).1) (dn n) ⟨hdn0 n, hdnr n⟩
    (by simpa only [zero_add] using (hind n).2)).1 s hs
  have h2 := near_step_decay hT dn (fun n => (hdn0 n).le) (fun n => (hdns n).le) n s hs
  have h3 : dn 0 = d := by simp [dn]
  rw [h3] at h2
  have e : s + n * T = t := by rw [he]; ring
  simp only [e] at h1
  filter_upwards [h1] with v hv
  refine hv.trans ?_
  rw [he]
  have := mul_le_mul_of_nonneg_left h2 hB0.le
  linarith

end GasFollowsEuler.HomNear
