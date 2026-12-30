-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomogeneousAuxScale

public import GasFollowsEuler.Steps.LocalExistence

public import GasFollowsEuler.Steps.Uniqueness

public import GasFollowsEuler.Steps.Restart

import all GasFollowsEuler.Steps.LinStability

import all BoltzmannRelaxation.Proofs.PartB_Core

import Mathlib.Tactic

@[expose] public section

/-! # Existence of homogeneous solutions for all times -/

namespace GasFollowsEuler.HomAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### `Q` depends only on the class of a function -/

lemma hom_Q_congr (H : CitedInputs) {p A : ℝ} (hp : 6 < p) (hA : 0 < A) {f g : Vec3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfn : ∀ w, 0 ≤ f w) (hgn : ∀ w, 0 ≤ g w)
    (hfb : ∀ᵐ w : Vec3, |f w| ≤ A * ang w ^ (-p)) (hfg : ∀ᵐ w : Vec3, f w = g w) (v : Vec3) (hv : f v = g v) :
    Q f v = Q g v := by
  have hgb : ∀ᵐ w : Vec3, |g w| ≤ A * ang w ^ (-p) := by
    filter_upwards [hfb, hfg] with w h1 h2; rwa [← h2]
  have h1 := hom_Q_sub H hp hA.le hf hg hfb hgb v
  let G : Vec3 → ℝ := fun w => (1 / 2) * f w + (1 / 2) * g w
  let d : Vec3 → ℝ := fun w => 1 * f w + (-1) * g w
  have hGm : Measurable G := (hf.const_mul _).add (hg.const_mul _)
  have hdm : Measurable d := (hf.const_mul _).add (hg.const_mul _)
  have hGn : ∀ w, 0 ≤ G w := fun w => by
    have := hfn w; have := hgn w; simp only [G]; linarith
  have hGb : ∀ᵐ w : Vec3, G w ≤ A * ang w ^ (-p) := by
    filter_upwards [hfb, hgb] with w h2 h3
    have := le_abs_self (f w); have := le_abs_self (g w); simp only [G]; linarith
  have hd0 : ∀ᵐ w : Vec3, |d w| = 0 := by
    filter_upwards [hfg] with w hw
    simp only [d, hw]; simp
  have hdb : ∀ᵐ w : Vec3, |d w| ≤ A * ang w ^ (-p) := by
    filter_upwards [hd0] with w hw
    rw [hw]; exact mul_nonneg hA.le (Real.rpow_nonneg (ang_pos w).le _)
  have h2 := linS_Qbilin_abs H hp hA.le hGm hdm hGn hGb hdb v
  have h3 : Qplus G (fun w => |d w|) v = 0 := by
    have h4 := core_planar_gain_potential H.carleman hp hA.le hGm hdm.norm hGn (fun w => norm_nonneg _) hGb v
    have h5 : (∫⁻ w : Vec3, ENNReal.ofReal ‖d w‖ / ENNReal.ofReal ‖v - w‖) = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) (by
        filter_upwards [hd0] with w hw
        rw [Real.norm_eq_abs, hw]; simp)]
      simp
    rw [h5, mul_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h4
    refine le_antisymm h4 ?_
    exact integral_nonneg fun w => integral_nonneg fun σ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (hGn _) (abs_nonneg _))
  have h6 : nu (fun w => |d w|) v = 0 := by
    unfold nu
    rw [integral_congr_ae (g := fun _ => 0) (by
      filter_upwards [hd0] with w hw
      simp only [hw, mul_zero])]
    simp
  rw [hom_Qplus_symm G, h3, h6] at h2
  have hdv : d v = 0 := by simp only [d, hv]; ring
  rw [hdv] at h2
  have h7 : 2 * Qbilin G d v = 0 := by
    have := abs_nonpos_iff.mp (h2.trans (by simp))
    linarith
  have h8 : Q f v - Q g v = 0 := h1.trans h7
  linarith

/-! ### Local solutions -/

private lemma trans_mp (c : ℝ) : MeasurePreserving (fun z : Phase => (z.1 + c, z.2)) volume volume :=
  (measurePreserving_add_right (volume : Measure ℝ) c).prod (MeasurePreserving.id (volume : Measure Vec3))

private lemma sol_translate {p t₀ T : ℝ} {f : ℝ → Phase → ℝ} {g₀ : Vec3 → ℝ}
    (h : IsSolution 1 p t₀ (Icc t₀ T) f fun z => g₀ z.2) (c : ℝ) :
    IsSolution 1 p t₀ (Icc t₀ T) (fun t z => f t (z.1 + c, z.2)) fun z => g₀ z.2 := by
  have hq := (trans_mp c).quasiMeasurePreserving
  refine ⟨h.meas.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, (q.2.1 + c, q.2.2))),
    fun t ht z => h.nonneg t ht _, fun T' hT' => ?_, ?_, ?_⟩
  · obtain ⟨W, hW⟩ := h.bounded T' hT'
    refine ⟨W, fun t ht => ?_⟩
    refine le_trans ?_ (hW t ht)
    unfold phaseNorm
    refine essSup_le_of_ae_le _ ?_
    exact hq.ae (ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f t z|)))
  · exact hq.ae h.init
  · filter_upwards [hq.ae h.mild] with z hz t ht
    have e : ∀ s, z.1 + c + (s - t₀) * z.2 0 = z.1 + (s - t₀) * z.2 0 + c := fun s => by ring
    have h1 := hz t ht
    simp only [e] at h1
    exact h1

/-- The mean over the unit interval. -/
private noncomputable def meanX (f : ℝ → Phase → ℝ) (t : ℝ) (v : Vec3) : ℝ := ∫ y in Icc (0 : ℝ) 1, f t (y, v)

private lemma meanX_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (meanX f)) := by
  have h1 : Measurable (Function.uncurry fun (q : ℝ × Vec3) (y : ℝ) => f q.1 (y, q.2)) :=
    hf.comp (by fun_prop : Measurable fun u : (ℝ × Vec3) × ℝ => (u.1.1, (u.2, u.1.2)))
  exact core_meas_integral (μ := volume.restrict (Icc (0 : ℝ) 1)) _ h1

private lemma sol_mean {p t₀ T : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {g₀ : Vec3 → ℝ}
    (h : IsSolution 1 p t₀ (Icc t₀ T) f fun z => g₀ z.2) :
    ∀ t ∈ Icc t₀ T, ∀ᵐ z : Phase, f t z = meanX f t z.2 := by
  intro t ht
  have h1 : ∀ c : ℝ, ∀ᵐ z : Phase, f t (z.1 + c, z.2) = f t z := fun c =>
    solution_unique hp hT (sol_translate h c) h t ht
  have hft : Measurable (f t) := h.meas.comp (by fun_prop : Measurable fun z : Phase => (t, z))
  have hS : MeasurableSet {q : ℝ × Phase | f t (q.2.1 + q.1, q.2.2) = f t q.2} :=
    measurableSet_eq_fun (hft.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.2.1 + q.1, q.2.2)))
      (hft.comp measurable_snd)
  have h2 : ∀ᵐ z : Phase, ∀ᵐ c : ℝ, f t (z.1 + c, z.2) = f t z :=
    (Measure.ae_ae_comm (p := fun (c : ℝ) (z : Phase) => f t (z.1 + c, z.2) = f t z) hS).mp
      (Eventually.of_forall h1)
  filter_upwards [h2] with z hz
  have h3 : ∀ᵐ y : ℝ, f t (y, z.2) = f t z := by
    have := (measurePreserving_add_left (volume : Measure ℝ) (-z.1)).quasiMeasurePreserving.ae hz
    filter_upwards [this] with y hy
    rwa [add_neg_cancel_left] at hy
  unfold meanX
  rw [integral_congr_ae (ae_restrict_of_ae h3)]
  simp

private lemma param_int_meas {F : ℝ × Vec3 → ℝ} (hF : Measurable F) (t₀ : ℝ) :
    Measurable fun q : ℝ × Vec3 => ∫ s in t₀..q.1, F (s, q.2) := by
  have h1 : ∀ (A : Set ((ℝ × Vec3) × ℝ)), MeasurableSet A →
      Measurable fun q : ℝ × Vec3 => ∫ s, A.indicator (fun u => F (u.2, u.1.2)) (q, s) := fun A hA =>
    core_meas_integral (μ := (volume : Measure ℝ)) (fun q s => A.indicator (fun u => F (u.2, u.1.2)) (q, s))
      ((hF.comp (by fun_prop : Measurable fun u : (ℝ × Vec3) × ℝ => (u.2, u.1.2))).indicator hA)
  let A1 : Set ((ℝ × Vec3) × ℝ) := {u | t₀ < u.2 ∧ u.2 ≤ u.1.1}
  let A2 : Set ((ℝ × Vec3) × ℝ) := {u | u.1.1 < u.2 ∧ u.2 ≤ t₀}
  have hA1 : MeasurableSet A1 := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.fst)
  have hA2 : MeasurableSet A2 := (measurableSet_lt measurable_fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have h2 := (h1 A1 hA1).sub (h1 A2 hA2)
  convert h2 using 1
  funext q
  simp only [Pi.sub_apply]
  rw [intervalIntegral, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1

lemma HomSol.mono {p t₀ : ℝ} {I J : Set ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomSol p t₀ J φ g₀)
    (hIJ : I ⊆ J) : HomSol p t₀ I φ g₀ :=
  ⟨h.meas, fun t ht => h.nonneg t (hIJ ht), fun T hT => h.bounded T (hIJ hT), h.init,
    h.mild.mono fun _ hv t ht => hv t (hIJ ht)⟩

set_option maxHeartbeats 1000000 in
/-- Local solutions of the homogeneous equation. -/
lemma hom_local (H : CitedInputs) {p : ℝ} (hp : 6 < p) {P : ℝ} (hP : 1 ≤ P) :
    ∃ δ > (0 : ℝ), ∀ (t₀ : ℝ) (g₀ : Vec3 → ℝ), VelAdm p P g₀ →
      ∃ φ : ℝ → Vec3 → ℝ, HomSol p t₀ (Icc t₀ (t₀ + δ)) φ g₀ := by
  -- `local_existence` stands in two forms, with and without the cited theorems as a hypothesis
  have hloc₀ : ∃ C₄ ≥ (1 : ℝ), ∀ P ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ (t₀ : ℝ) (f₀ : Phase → ℝ), Measurable f₀ →
      (∀ z, 0 ≤ f₀ z) → phaseNorm p f₀ ≤ ENNReal.ofReal P →
        ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Icc t₀ (t₀ + δ)) f f₀ ∧
          ∀ t ∈ Icc t₀ (t₀ + δ), phaseNorm p (f t) ≤ ENNReal.ofReal (C₄ * P) := by
    first
      | exact local_existence H hp
      | exact local_existence hp
  obtain ⟨C₄, hC₄, hloc⟩ := hloc₀
  obtain ⟨δ, hδ, hloc⟩ := hloc P hP
  refine ⟨δ, hδ, fun t₀ g₀ hg => ?_⟩
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨f, hf, hfb⟩ := hloc t₀ (fun z => g₀ z.2) (hg.meas.comp measurable_snd) (fun z => hg.nonneg z.2)
    ((hom_phaseNorm_iff hP0 g₀).mpr ((hom_velNorm_iff hP0 g₀).mp hg.bound))
  have hT : t₀ ≤ t₀ + δ := by linarith
  set T := t₀ + δ with hTdef
  let W := C₄ * P
  have hW : 0 < W := by positivity
  let ψ := meanX f
  have hψm : Measurable (Function.uncurry ψ) := meanX_meas hf.meas
  have hψs : ∀ t, Measurable (ψ t) := fun t => hψm.comp (by fun_prop : Measurable fun w : Vec3 => (t, w))
  have hψn : ∀ t ∈ Icc t₀ T, ∀ v, 0 ≤ ψ t v := fun t ht v => integral_nonneg fun y => hf.nonneg t ht _
  have hfψ := sol_mean hp hT hf
  have hfW : ∀ t ∈ Icc t₀ T, ∀ᵐ z : Phase, ang z.2 ^ p * |f t z| ≤ W := fun t ht =>
    (phaseNorm_iff hW.le _).mp (hfb t ht)
  have hψW : ∀ t ∈ Icc t₀ T, ∀ᵐ v : Vec3, |ψ t v| ≤ W * ang v ^ (-p) := by
    intro t ht
    refine hom_ae_vel.mp ?_
    filter_upwards [hfψ t ht, hfW t ht] with z h1 h2
    rw [h1] at h2
    exact hom_unweight.mp h2
  have hQψm : Measurable fun q : ℝ × Vec3 => Q (ψ q.1) q.2 := hom_Q_meas hψm
  -- the collision terms agree
  have hQf : ∀ s ∈ Icc t₀ T, ∀ᵐ z : Phase, Q (fun w => f s (z.1, w)) z.2 = Q (ψ s) z.2 := by
    intro s hs
    have h1 : ∀ᵐ x : ℝ, ∀ v, f s (x, v) = ψ s v → Q (fun w => f s (x, w)) v = Q (ψ s) v := by
      filter_upwards [ae_slices (hfψ s hs), ae_slices (hfW s hs)] with x h2 h3 v hv
      have hm : Measurable fun w => f s (x, w) :=
        hf.meas.comp (by fun_prop : Measurable fun w : Vec3 => (s, (x, w)))
      refine hom_Q_congr H hp hW hm (hψs s) (fun w => hf.nonneg s hs _) (hψn s hs) ?_ h2 v hv
      filter_upwards [h3] with w hw
      exact hom_unweight.mp hw
    filter_upwards [ae_of_slices h1, hfψ s hs] with z h2 h3
    exact h2 z.2 h3
  have hQpath : ∀ᵐ z : Phase, ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2 = Q (ψ s) z.2 := by
    have h1 : Measurable fun q : ℝ × Phase => Q (fun w => f q.1 (q.2.1, w)) q.2.2 :=
      core_Q_meas (fun x : (ℝ × Phase) × Vec3 => f x.1.1 (x.1.2.1, x.2)) (fun q => q.2.2)
        (hf.meas.comp (by fun_prop : Measurable fun x : (ℝ × Phase) × Vec3 => (x.1.1, (x.1.2.1, x.2))))
        measurable_snd.snd
    have h2 : Measurable fun q : ℝ × Phase => Q (ψ q.1) q.2.2 :=
      core_Q_meas (fun x : (ℝ × Phase) × Vec3 => ψ x.1.1 x.2) (fun q => q.2.2)
        (hψm.comp (by fun_prop : Measurable fun x : (ℝ × Phase) × Vec3 => (x.1.1, x.2)))
        measurable_snd.snd
    exact ae_path (a := t₀) (P := fun q => Q (fun w => f q.1 (q.2.1, w)) q.2.2 = Q (ψ q.1) q.2.2)
      (measurableSet_eq_fun h1 h2) hQf
  let φ₀ : ℝ → Vec3 → ℝ := fun t v => g₀ v + ∫ s in t₀..t, Q (ψ s) v
  have hkey : ∀ᵐ z : Phase, ∀ t ∈ Icc t₀ T,
      IntervalIntegrable (fun s => Q (ψ s) z.2) volume t₀ t ∧
      f t (z.1 + (t - t₀) * z.2 0, z.2) = φ₀ t z.2 := by
    filter_upwards [hf.mild, hQpath, hf.init] with z h1 h2 h3 t ht
    obtain ⟨h4, h5⟩ := h1 t ht
    have h6 : ∀ᵐ s ∂volume.restrict (uIoc t₀ t),
        Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2 = Q (ψ s) z.2 := by
      rw [uIoc_of_le ht.1]
      exact ae_mono (Measure.restrict_mono
        (show Ioc t₀ t ⊆ Icc t₀ T from fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩) le_rfl) h2
    refine ⟨h4.congr_ae h6, ?_⟩
    rw [h5, h3]
    simp only [φ₀, inv_one, one_mul]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_uIoc] at h6
    exact h6
  have hkeyv : ∀ᵐ v : Vec3, ∀ t ∈ Icc t₀ T,
      IntervalIntegrable (fun s => Q (ψ s) v) volume t₀ t ∧ 0 ≤ φ₀ t v := by
    refine hom_ae_vel.mp ?_
    filter_upwards [hkey] with z hz t ht
    obtain ⟨h1, h2⟩ := hz t ht
    exact ⟨h1, by rw [← h2]; exact hf.nonneg t ht _⟩
  have hφψ : ∀ t ∈ Icc t₀ T, ∀ᵐ v : Vec3, φ₀ t v = ψ t v := by
    intro t ht
    refine hom_ae_vel.mp ?_
    have h1 : ∀ᵐ z : Phase, f t z = φ₀ t z.2 := by
      refine ae_unshift (r := t - t₀) ?_
      filter_upwards [hkey] with z hz
      exact (hz t ht).2
    filter_upwards [h1, hfψ t ht] with z h2 h3
    rw [← h2, h3]
  let φ : ℝ → Vec3 → ℝ := fun t v => max (φ₀ t v) 0
  have hφm : Measurable (Function.uncurry φ) := by
    have h1 : Measurable fun q : ℝ × Vec3 => g₀ q.2 + ∫ s in t₀..q.1, Q (ψ s) q.2 :=
      (hg.meas.comp measurable_snd).add (param_int_meas hQψm t₀)
    exact h1.max measurable_const
  have hφ0 : ∀ᵐ v : Vec3, ∀ t ∈ Icc t₀ T, φ t v = φ₀ t v := by
    filter_upwards [hkeyv] with v hv t ht
    exact max_eq_left (hv t ht).2
  have hφψ' : ∀ t ∈ Icc t₀ T, ∀ᵐ v : Vec3, ψ t v = φ t v := by
    intro t ht
    filter_upwards [hφψ t ht, hφ0] with v h1 h2
    rw [h2 t ht, h1]
  have hφs : ∀ t, Measurable (φ t) := fun t => hφm.comp (by fun_prop : Measurable fun w : Vec3 => (t, w))
  have hQφ : ∀ᵐ v : Vec3, ∀ᵐ s ∂volume.restrict (Icc t₀ T), Q (ψ s) v = Q (φ s) v := by
    refine hom_ae_swap (P := fun q => Q (ψ q.1) q.2 = Q (φ q.1) q.2)
      (measurableSet_eq_fun hQψm (hom_Q_meas hφm)) ?_
    intro s hs
    filter_upwards [hφψ' s hs] with v hv
    exact hom_Q_congr H hp hW (hψs s) (hφs s) (hψn s hs) (fun w => le_max_right _ _) (hψW s hs)
      (hφψ' s hs) v hv
  refine ⟨φ, hφm, fun t _ v => le_max_right _ _, fun T' hT' => ⟨W, hW.le, fun t ht => ?_⟩, ?_, ?_⟩
  · have ht' : t ∈ Icc t₀ T := ⟨ht.1, ht.2.trans hT'.2⟩
    filter_upwards [hψW t ht', hφψ' t ht'] with v h1 h2
    rw [← h2]; exact hom_unweight.mpr h1
  · refine Eventually.of_forall fun v => ?_
    simp only [φ, φ₀, intervalIntegral.integral_same, add_zero]
    exact max_eq_left (hg.nonneg v)
  · filter_upwards [hkeyv, hφ0, hQφ] with v h1 h2 h3 t ht
    have h4 : ∀ᵐ s ∂volume.restrict (uIoc t₀ t), Q (ψ s) v = Q (φ s) v := by
      rw [uIoc_of_le ht.1]
      exact ae_mono (Measure.restrict_mono
        (show Ioc t₀ t ⊆ Icc t₀ T from fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩) le_rfl) h3
    refine ⟨(h1 t ht).1.congr_ae h4, ?_⟩
    rw [h2 t ht, h2 t₀ ⟨le_rfl, hT⟩]
    simp only [φ₀, intervalIntegral.integral_same, add_zero]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_uIoc] at h4
    exact h4

end GasFollowsEuler.HomAux
