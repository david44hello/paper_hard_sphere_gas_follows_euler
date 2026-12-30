-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ScaledFlowAux1

public import GasFollowsEuler.Steps.ScaledFlowAuxMax

public import GasFollowsEuler.Steps.ScaledFlowAuxSpace

public import GasFollowsEuler.Steps.ScaledFlowAuxCore

public import GasFollowsEuler.Steps.TwoStartAux

public import GasFollowsEuler.Steps.SpaceAux

import Mathlib.Tactic

@[expose] public section

/-!
# From the mass coordinate of the gas to the coordinate `x`, for all times

The bounds of ScaledFlowAuxSpace.lean for a reference that is given for all times `t ≥ a`, with constants that depend only on the box.
-/

namespace GasFollowsEuler.Disp

open MeasureTheory Set Filter BoltzmannRelaxation SFlow

open scoped ENNReal Topology

/-- A reference for the times `t ≥ a` with values in a box, and the points `X(t, y)` with `∂_y X = τ` and `∂_t X = u`. -/
structure DispRef (m B a : ℝ) (F : Ref) (X : ℝ → ℝ → ℝ) : Prop where
  cτ : ∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry F.τ) (t, y)
  cu : ∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry F.u) (t, y)
  cθ : ∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry F.θ) (t, y)
  bτ : ∀ t ≥ a, ∀ y, m ≤ F.τ t y ∧ F.τ t y ≤ B
  bu : ∀ t ≥ a, ∀ y, |F.u t y| ≤ B
  bθ : ∀ t ≥ a, ∀ y, m ≤ F.θ t y ∧ F.θ t y ≤ B
  Xy : ∀ t ≥ a, ∀ y, HasDerivAt (X t) (F.τ t y) y
  Xt : ∀ t ≥ a, ∀ y, HasDerivWithinAt (fun s => X s y) (F.u t y) (Ici a) t

/-- The reference with the time `max t a`. -/
def lateRef (a : ℝ) (F : Ref) : Ref := ⟨fun t y => F.τ (max t a) y, fun t y => F.u (max t a) y, fun t y => F.θ (max t a) y⟩

theorem lateRef_state {a t : ℝ} (ht : a ≤ t) (F : Ref) (y : ℝ) : (lateRef a F).state t y = F.state t y := by
  unfold lateRef Ref.state
  simp only [max_eq_left ht]

theorem late_continuous {a : ℝ} {k : ℝ → ℝ → ℝ} (h : ∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry k) (t, y)) :
    Continuous (Function.uncurry fun t y => k (max t a) y) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, y⟩
  exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (max q.1 a, q.2)) (g := Function.uncurry k) (x := (t, y))
    (h (max t a) (le_max_right _ _) y) (by fun_prop)

namespace DispRef

variable {m B a : ℝ} {F : Ref} {X : ℝ → ℝ → ℝ}

theorem late (h : DispRef m B a F X) : DispRef m B a (lateRef a F) X where
  cτ := fun _ _ _ => (late_continuous h.cτ).continuousAt
  cu := fun _ _ _ => (late_continuous h.cu).continuousAt
  cθ := fun _ _ _ => (late_continuous h.cθ).continuousAt
  bτ := fun t _ y => h.bτ (max t a) (le_max_right _ _) y
  bu := fun t _ y => h.bu (max t a) (le_max_right _ _) y
  bθ := fun t _ y => h.bθ (max t a) (le_max_right _ _) y
  Xy := fun t ht y => by
    have := h.Xy t ht y
    change HasDerivAt (X t) (F.τ (max t a) y) y
    rwa [max_eq_left ht]
  Xt := fun t ht y => by
    have := h.Xt t ht y
    change HasDerivWithinAt (fun s => X s y) (F.u (max t a) y) (Ici a) t
    rwa [max_eq_left ht]

theorem box (h : DispRef m B a F X) (hm : 0 < m) {t : ℝ} (ht : a ≤ t) (y : ℝ) :
    (F.state t y).InBox (min m B⁻¹) (max B m⁻¹) := by
  obtain ⟨h1, h2⟩ := h.bτ t ht y
  obtain ⟨h3, h4⟩ := h.bθ t ht y
  exact ⟨(min_le_right _ _).trans (inv_anti₀ (hm.trans_le h1) h2), (inv_anti₀ hm h1).trans (le_max_right _ _),
    (h.bu t ht y).trans (le_max_left _ _), (min_le_left _ _).trans h3, h4.trans (le_max_left _ _)⟩

theorem slice (h : DispRef m B a F X) {t : ℝ} (ht : a ≤ t) :
    Continuous (F.τ t) ∧ Continuous (F.u t) ∧ Continuous (F.θ t) := by
  have key : ∀ {k : ℝ → ℝ → ℝ}, (∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry k) (t, y)) → Continuous (k t) := fun {k} hk =>
    continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (f := fun y : ℝ => (t, y)) (g := Function.uncurry k) (x := y) (hk t ht y) (by fun_prop)
  exact ⟨key h.cτ, key h.cu, key h.cθ⟩

theorem stateMeas (h : DispRef m B a F X) {t : ℝ} (ht : a ≤ t) {Y : ℝ → ℝ} (hY : Measurable Y) :
    StateMeas fun x => F.state t (Y x) := by
  obtain ⟨h1, h2, h3⟩ := h.slice ht
  exact ⟨(h1.measurable.comp hY).inv, h2.measurable.comp hY, h3.measurable.comp hY⟩

theorem X_continuous (h : DispRef m B a F X) {t : ℝ} (ht : a ≤ t) : Continuous (X t) :=
  continuous_iff_continuousAt.2 fun y => (h.Xy t ht y).continuousAt

end DispRef

theorem box_pos {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) : 0 < min m B⁻¹ := lt_min hm (inv_pos.2 (by linarith))

theorem box_one {m B : ℝ} (hB : 1 ≤ B) : 1 ≤ max B m⁻¹ := hB.trans (le_max_left _ _)

/-- The displacement at one time: the difference between two points. -/
theorem disp_space {m B a C p W e : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hYB : YoungBound (min m B⁻¹) (max B m⁻¹) C) (hp : 6 < p) (hW : 0 ≤ W) {F : Ref} {X : ℝ → ℝ → ℝ}
    (hF : DispRef m B a F X) {t : ℝ} (ht : a ≤ t) {g : Phase → ℝ} {Y : ℝ → ℝ}
    (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hgW : phaseNorm p g ≤ ENNReal.ofReal W) (hYm : Measurable Y)
    (hY : ∀ x x', Y x' - Y x = ∫ s in x..x', dens (fun v => g (s, v))) (he : 0 < e)
    (hent : relEnt g (fun z => (F.state t (Y z.1)).gas z.2) ≤ ENNReal.ofReal e) {c d : ℝ} (hcd : c ≤ d) :
    |(X t (Y d) - d) - (X t (Y c) - c)| ≤ B * (C * (e + Real.sqrt (e * (d - c)))) := by
  have hv := velConst_nonneg
  have hS := hF.stateMeas ht hYm
  have hdm : Measurable fun x : ℝ => dens (fun v => g (x, v)) := by
    have h : StronglyMeasurable (fun q : ℝ × Vec3 => g q) := hg.stronglyMeasurable
    exact h.integral_prod_right.measurable
  have h1 := sf_comp (a := c) (b := d) (M := B + W * velConst) hcd (by positivity)
    (G := fun s y => X t y - s) (Gs := fun _ _ => -1) (Gy := fun _ y => F.τ t y) (Y := Y)
    (k := fun x => dens (fun v => g (x, v)))
    (fun s _ y => (hF.Xy t ht y).sub_const s)
    (fun s _ y => ((hasDerivAt_id s).const_sub (X t y)).hasDerivWithinAt)
    (((hF.slice ht).1.comp continuous_snd).continuousOn)
    (fun s _ y => by
      obtain ⟨g1, g2⟩ := hF.bτ t ht y
      rw [abs_of_nonneg (hm.le.trans g1)]
      nlinarith [mul_nonneg hW hv])
    (fun s _ y => by rw [abs_neg, abs_one]; nlinarith [mul_nonneg hW hv])
    hdm.aestronglyMeasurable
    (by
      refine ae_restrict_of_ae ?_
      filter_upwards [slice_moments hp hW hg hgW] with x hx
      linarith [hx.2.2.1])
    (fun s _ => hY c s)
  have h2 : (∫⁻ s in Icc c d, ENNReal.ofReal |(-1 : ℝ) + F.τ t (Y s) * dens (fun v => g (s, v))|) ≤
      ENNReal.ofReal B * ∫⁻ s in Icc c d, ENNReal.ofReal |dens (fun v => g (s, v)) - (F.state t (Y s)).ρ| := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => ?_
    obtain ⟨g1, g2⟩ := hF.bτ t ht (Y s)
    have g3 : 0 < F.τ t (Y s) := hm.trans_le g1
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have g4 : (-1 : ℝ) + F.τ t (Y s) * dens (fun v => g (s, v)) =
        F.τ t (Y s) * (dens (fun v => g (s, v)) - (F.state t (Y s)).ρ) := by
      change _ = F.τ t (Y s) * (dens (fun v => g (s, v)) - (F.τ t (Y s))⁻¹)
      rw [mul_sub, mul_inv_cancel₀ g3.ne']
      ring
    rw [g4, abs_mul, abs_of_pos g3]
    exact mul_le_mul_of_nonneg_right g2 (abs_nonneg _)
  have h3 := dens_diff_integral (box_pos hm hB) (box_one hB) hYB hp hW hS (fun x => hF.box hm ht _) hg hg0 hgW he hent hcd
  have h4 := (h1.trans h2).trans (mul_le_mul_right h3 (ENNReal.ofReal B))
  rw [← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  exact h4

/-- The displacement changes little in time, at some point of an interval. -/
theorem disp_time {m B a C p e : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hYB : YoungBound (min m B⁻¹) (max B m⁻¹) C) (hp : 6 < p) {F : Ref} {X : ℝ → ℝ → ℝ} (hF : DispRef m B a F X)
    (hFm : Measurable (Function.uncurry F.τ) ∧ Measurable (Function.uncurry F.u) ∧ Measurable (Function.uncurry F.θ))
    {T' x₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hf : IsSolution 1 p a (Icc a T') f f₀) (hy : IsMassCoord a x₀ (Icc a T') f y) (hym : Measurable (Function.uncurry y))
    (he : 0 < e) (hent : ∀ t ∈ Icc a T', relEnt (f t) (refGas F y t) ≤ ENNReal.ofReal e) {t : ℝ} (ht : t ∈ Icc a T')
    (c : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ x' ∈ Icc c (c + l), |X t (y t x') - X a (y a x')| ≤ B * C * (e + Real.sqrt (e * l)) * ((t - a) / l) := by
  have hm' := box_pos hm hB
  have hB' := box_one (m := m) hB
  have hv := velConst_nonneg
  have hIcc : ∀ s ∈ Icc a t, a ≤ s := fun s hs => hs.1
  have hIcc' : ∀ s ∈ Icc a t, s ∈ Icc a T' := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨W₀, hW₀⟩ := hf.bounded T' ⟨ht.1.trans ht.2, le_rfl⟩
  set W := max W₀ 0 with hW
  have hW0 : 0 ≤ W := le_max_right _ _
  have hfW : ∀ s ∈ Icc a t, phaseNorm p (f s) ≤ ENNReal.ofReal W := fun s hs =>
    (hW₀ s (hIcc' s hs)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hfm : ∀ s, Measurable (f s) := fun s => hf.meas.comp measurable_prodMk_left
  have hym' : ∀ s, Measurable (y s) := fun s => hym.comp measurable_prodMk_left
  have hmf := measurable_massFlux hf.meas
  let D : ℝ → ℝ → ℝ≥0∞ := fun s x => ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f s (x, v) - (F.state s (y s x)).gas v|)
  have hyp : Measurable fun q : ℝ × ℝ => (q.1, y q.1 q.2) := measurable_fst.prodMk hym
  have hgasm : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).gas q.2 := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).ρ :=
      ((hFm.1.comp hyp).inv).comp measurable_fst
    have h2 : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).u :=
      (hFm.2.1.comp hyp).comp measurable_fst
    have h3 : Measurable fun q : (ℝ × ℝ) × Vec3 => (F.state q.1.1 (y q.1.1 q.1.2)).θ :=
      (hFm.2.2.comp hyp).comp measurable_fst
    have h5 : Measurable fun q : (ℝ × ℝ) × Vec3 => ‖q.2 - (F.state q.1.1 (y q.1.1 q.1.2)).u • e1‖ ^ 2 :=
      ((measurable_snd.sub (h2.smul_const e1)).norm).pow_const 2
    unfold State.gas maxwellian
    exact (h1.mul ((h3.const_mul (2 * Real.pi)).pow_const (-(3 : ℝ) / 2))).mul
      (Real.measurable_exp.comp (h5.neg.div (h3.const_mul 2)))
  have hDm : Measurable (Function.uncurry D) := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 =>
        ENNReal.ofReal (ang q.2 ^ 2 * |f q.1.1 (q.1.2, q.2) - (F.state q.1.1 (y q.1.1 q.1.2)).gas q.2|) := by
      refine Measurable.ennreal_ofReal ?_
      refine ((measurable_ang.comp measurable_snd).pow_const 2).mul (continuous_abs.measurable.comp ?_)
      exact (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))).sub hgasm
    exact h1.lintegral_prod_right'
  have hDs : ∀ s ∈ Icc a t, (∫⁻ x in Icc c (c + l), D s x) ≤ ENNReal.ofReal (C * (e + Real.sqrt (e * l))) := by
    intro s hs
    have h1 := hYB (fun x => F.state s (y s x)) (f s) (hF.stateMeas hs.1 (hym' s)) (fun x => hF.box hm hs.1 _) (hfm s)
      (hf.nonneg s (hIcc' s hs)) e he (hent s (hIcc' s hs)) c (c + l) (by linarith)
    rwa [add_sub_cancel_left] at h1
  have hbd : ∀ᵐ x : ℝ, ∀ᵐ s ∂(volume.restrict (Icc a t)), Integrable (fun v => f s (x, v)) ∧
      Integrable (fun v : Vec3 => v 0 * f s (x, v)) ∧ |massFlux (fun v => f s (x, v))| ≤ W * velConst := by
    have hset : MeasurableSet {q : ℝ × ℝ | Integrable (fun v => f q.1 (q.2, v)) ∧
        Integrable (fun v : Vec3 => v 0 * f q.1 (q.2, v)) ∧ |massFlux (fun v => f q.1 (q.2, v))| ≤ W * velConst} := by
      have a1 : StronglyMeasurable (fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2)) :=
        (hf.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))).stronglyMeasurable
      have a2 : StronglyMeasurable (fun q : (ℝ × ℝ) × Vec3 => q.2 0 * f q.1.1 (q.1.2, q.2)) :=
        ((by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => q.2 0).mul a1.measurable).stronglyMeasurable
      exact (measurableSet_integrable a1).inter ((measurableSet_integrable a2).inter
        (measurableSet_le (continuous_abs.measurable.comp hmf) measurable_const))
    refine (Measure.ae_ae_comm (μ := volume.restrict (Icc a t)) (ν := (volume : Measure ℝ)) (p := fun s x =>
      Integrable (fun v => f s (x, v)) ∧ Integrable (fun v : Vec3 => v 0 * f s (x, v)) ∧
        |massFlux (fun v => f s (x, v))| ≤ W * velConst) hset).1 ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun s hs => ?_
    filter_upwards [slice_moments hp hW0 (hfm s) (hfW s hs)] with x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.2⟩
  have hae : ∀ᵐ x : ℝ, ENNReal.ofReal |X t (y t x) - X a (y a x)| ≤ ENNReal.ofReal B * ∫⁻ s in Icc a t, D s x := by
    filter_upwards [hbd, hy.time] with x hx hxt
    have h1 := sf_comp (a := a) (b := t) (M := B + W * velConst) ht.1 (by positivity)
      (G := X) (Gs := F.u) (Gy := F.τ) (Y := fun s => y s x) (k := fun s => -massFlux (fun v => f s (x, v)))
      (fun s hs => hF.Xy s hs.1)
      (fun s hs y' => (hF.Xt s hs.1 y').mono hIcc)
      (fun q hq => (hF.cτ q.1 hq.1.1 q.2).continuousWithinAt)
      (fun s hs y' => by
        obtain ⟨g1, g2⟩ := hF.bτ s hs.1 y'
        rw [abs_of_nonneg (hm.le.trans g1)]
        nlinarith [mul_nonneg hW0 hv])
      (fun s hs y' => by
        have := hF.bu s hs.1 y'
        nlinarith [mul_nonneg hW0 hv])
      ((hmf.comp (measurable_id.prodMk measurable_const)).neg.aestronglyMeasurable)
      (by
        filter_upwards [hx] with s hs
        rw [abs_neg]
        linarith [hs.2.2])
      (fun s hs => by
        rw [hxt s (hIcc' s hs), intervalIntegral.integral_neg])
    refine h1.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hx, ae_restrict_mem measurableSet_Icc] with s hs hsI
    obtain ⟨g1, g2⟩ := hF.bτ s hsI.1 (y s x)
    have g3 : 0 < F.τ s (y s x) := hm.trans_le g1
    have g4 : F.u s (y s x) + F.τ s (y s x) * -massFlux (fun v => f s (x, v)) =
        -(F.τ s (y s x) * (massFlux (fun v => f s (x, v)) - (F.state s (y s x)).ρ * (F.state s (y s x)).u)) := by
      change _ = -(F.τ s (y s x) * (massFlux (fun v => f s (x, v)) - (F.τ s (y s x))⁻¹ * F.u s (y s x)))
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ g3.ne']
      ring
    rw [g4, abs_neg, abs_mul, abs_of_pos g3, ENNReal.ofReal_mul g3.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal g2)
      (moment_diff hm' hB' (hF.box hm hsI.1 _) hs.1 hs.2.1).2
  set N := C * (e + Real.sqrt (e * l)) with hN
  have hN0 : 0 ≤ N := by positivity
  have hta : 0 ≤ t - a := by linarith [ht.1]
  have hint : (∫⁻ x in Icc c (c + l), ENNReal.ofReal |X t (y t x) - X a (y a x)|) ≤ ENNReal.ofReal (B * N * (t - a)) := by
    calc _ ≤ ∫⁻ x in Icc c (c + l), ENNReal.ofReal B * ∫⁻ s in Icc a t, D s x := lintegral_mono_ae (ae_restrict_of_ae hae)
      _ = ENNReal.ofReal B * ∫⁻ x in Icc c (c + l), ∫⁻ s in Icc a t, D s x :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal B * ∫⁻ s in Icc a t, ∫⁻ x in Icc c (c + l), D s x := by
          congr 1
          have hsw : Measurable (Function.uncurry fun x s => D s x) := hDm.comp measurable_swap
          exact lintegral_lintegral_swap (f := fun x s => D s x) hsw.aemeasurable
      _ ≤ ENNReal.ofReal B * ∫⁻ _s in Icc a t, ENNReal.ofReal N := by
          gcongr ENNReal.ofReal B * ?_
          exact setLIntegral_mono' measurableSet_Icc hDs
      _ = ENNReal.ofReal (B * N * (t - a)) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring
  have hcont : Measurable fun x => ENNReal.ofReal |X t (y t x) - X a (y a x)| := by
    refine Measurable.ennreal_ofReal (continuous_abs.measurable.comp ?_)
    exact ((hF.X_continuous ht.1).measurable.comp (hym' t)).sub ((hF.X_continuous le_rfl).measurable.comp (hym' a))
  obtain ⟨x', hx', hle⟩ := exists_le_setLAverage (μ := volume) (s := Icc c (c + l)) (by simp [hl]) (by simp)
    hcont.aemeasurable
  refine ⟨x', hx', ?_⟩
  rw [setLAverage_eq, Real.volume_Icc, add_sub_cancel_left] at hle
  have h1 : ENNReal.ofReal |X t (y t x') - X a (y a x')| ≤ ENNReal.ofReal (B * N * ((t - a) / l)) := by
    refine hle.trans ?_
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine hint.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact h1.trans (le_of_eq (by rw [hN]; ring))

/-- A mass coordinate that is continuous for all times, with the same values for the times in the interval. -/
theorem massCoord_clamp {a b x₀ : ℝ} (hab : a ≤ b) {f : ℝ → Phase → ℝ} {y : ℝ → ℝ → ℝ} (hy : IsMassCoord a x₀ (Icc a b) f y) :
    ∃ y' : ℝ → ℝ → ℝ, Continuous (Function.uncurry y') ∧ (∀ t ∈ Icc a b, y' t = y t) ∧ IsMassCoord a x₀ (Icc a b) f y' := by
  let y' : ℝ → ℝ → ℝ := fun t x => y (max a (min b t)) x
  have hc : Continuous (Function.uncurry y') := by
    have h1 : Continuous fun q : ℝ × ℝ => (max a (min b q.1), q.2) := by fun_prop
    refine hy.cont.comp_continuous h1 fun q => ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, mem_univ _⟩
  have he : ∀ t ∈ Icc a b, y' t = y t := fun t ht => by
    funext x
    simp only [y', min_eq_right ht.2, max_eq_right ht.1]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  refine ⟨y', hc, he, ⟨by rw [he a ha]; exact hy.base, fun t ht => by rw [he t ht]; exact hy.space t ht, ?_, hc.continuousOn⟩⟩
  filter_upwards [hy.time] with x hx t ht
  rw [he t ht, he a ha]
  exact hx t ht

private lemma sqrt_split {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d) : Real.sqrt (e * (d + e)) ≤ e + Real.sqrt (e * d) := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt (mul_nonneg he hd)
  nlinarith [Real.sqrt_nonneg (e * d)]

/-- **The displacement for all times.** If the entropy relative to the reference is at most `e` up to the time `t`, then the point of the
reference with the mass coordinate `y(t, x)` of the gas has at most the distance `C (e + (e (t - a + |x - x₀|))^{1/2})` from `x`. The
constant depends only on the box. -/
theorem disp_main {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ (a b p x₀ e : ℝ) (F : Ref) (X : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      DispRef m B a F X → 6 < p → X a 0 = x₀ → 0 < e → IsSolution 1 p a (Icc a b) f f₀ → IsMassCoord a x₀ (Icc a b) f y →
      (∀ t ∈ Icc a b, relEnt (f t) (refGas F y t) ≤ ENNReal.ofReal e) →
        ∀ t ∈ Icc a b, ∀ x, |X t (y t x) - x| ≤ C * (e + Real.sqrt (e * (t - a + |x - x₀|))) := by
  obtain ⟨Cy, hCy, hYB⟩ : ∃ C ≥ (1 : ℝ), YoungBound (min m B⁻¹) (max B m⁻¹) C := young_interval (box_pos hm hB) (box_one hB)
  refine ⟨6 * (B * Cy), by nlinarith [one_le_mul_of_one_le_of_one_le hB hCy], ?_⟩
  intro a b p x₀ e F X f f₀ y hF hp hX he hf hy hent t ht x
  have hab : a ≤ b := ht.1.trans ht.2
  obtain ⟨y', hyc, hye, hy'⟩ := massCoord_clamp hab hy
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  rw [← hye t ht]
  have hF' := hF.late
  have hFm : Measurable (Function.uncurry (lateRef a F).τ) ∧ Measurable (Function.uncurry (lateRef a F).u) ∧
      Measurable (Function.uncurry (lateRef a F).θ) :=
    ⟨(late_continuous hF.cτ).measurable, (late_continuous hF.cu).measurable, (late_continuous hF.cθ).measurable⟩
  have hent' : ∀ s ∈ Icc a b, relEnt (f s) (refGas (lateRef a F) y' s) ≤ ENNReal.ofReal e := by
    intro s hs
    have h1 : refGas (lateRef a F) y' s = refGas F y s := by
      funext z
      change ((lateRef a F).state s (y' s z.1)).gas z.2 = (F.state s (y s z.1)).gas z.2
      rw [lateRef_state hs.1, hye s hs]
    rw [h1]
    exact hent s hs
  have hta : 0 ≤ t - a := by linarith [ht.1]
  set l := t - a + e with hl
  have hl0 : 0 < l := by linarith
  have hBC : 0 ≤ B * Cy := by positivity
  obtain ⟨x', hx', hstep⟩ := disp_time hm hB (by linarith) hYB hp hF' hFm hf hy' hyc.measurable he hent' ht x₀ hl0
  obtain ⟨W, hW⟩ := hf.bounded b ⟨hab, le_rfl⟩
  have hym : ∀ s, Measurable (y' s) := fun s => hyc.measurable.comp measurable_prodMk_left
  have hsp : ∀ s ∈ Icc a b, ∀ c d : ℝ, |(X s (y' s d) - d) - (X s (y' s c) - c)| ≤
      B * (Cy * (e + Real.sqrt (e * |d - c|))) := by
    intro s hs c d
    have hW' : phaseNorm p (f s) ≤ ENNReal.ofReal (max W 0) := (hW s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have key : ∀ c d : ℝ, c ≤ d → |(X s (y' s d) - d) - (X s (y' s c) - c)| ≤ B * (Cy * (e + Real.sqrt (e * (d - c)))) :=
      fun c d hcd => disp_space hm hB (by linarith) hYB hp (le_max_right _ _) hF' hs.1 (hf.meas.comp measurable_prodMk_left)
        (hf.nonneg s hs) hW' (hym s) (hy'.space s hs) he (hent' s hs) hcd
    rcases le_total c d with h | h
    · rw [abs_of_nonneg (by linarith : 0 ≤ d - c)]
      exact key c d h
    · rw [abs_sub_comm, abs_of_nonpos (by linarith : d - c ≤ 0), neg_sub]
      exact key d c h
  set Q := e + Real.sqrt (e * (t - a + |x - x₀|)) with hQ
  have hs0 : Real.sqrt (e * (t - a)) ≤ Real.sqrt (e * (t - a + |x - x₀|)) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (x - x₀)]) he.le
  have hle : ∀ d : ℝ, d ≤ t - a + |x - x₀| + e → e + Real.sqrt (e * d) ≤ 2 * Q := by
    intro d hd
    have h1 : Real.sqrt (e * d) ≤ Real.sqrt (e * (t - a + |x - x₀| + e)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd he.le)
    have h2 := sqrt_split he.le (by positivity : 0 ≤ t - a + |x - x₀|)
    have h3 := Real.sqrt_nonneg (e * (t - a + |x - x₀|))
    linarith
  have hx1 : |x' - x₀| ≤ l := by
    rw [abs_of_nonneg (by linarith [hx'.1])]
    linarith [hx'.2]
  have h1 : |(X t (y' t x) - x) - (X t (y' t x') - x')| ≤ B * Cy * (2 * Q) := by
    refine (hsp t ht x' x).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left (hle _ ?_) hBC
    have : x - x' = (x - x₀) - (x' - x₀) := by ring
    rw [this]
    have := abs_sub (x - x₀) (x' - x₀)
    linarith
  have h2 : |(X a (y' a x') - x') - (X a (y' a x₀) - x₀)| ≤ B * Cy * (2 * Q) := by
    refine (hsp a haI x₀ x').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle _ (by linarith [abs_nonneg (x - x₀)])) hBC
  have h3 : |X t (y' t x') - X a (y' a x')| ≤ B * Cy * (2 * Q) := by
    refine hstep.trans ?_
    have h4 : (t - a) / l ≤ 1 := by rw [div_le_one hl0]; linarith
    have h5 : 0 ≤ B * Cy * (e + Real.sqrt (e * l)) := by positivity
    refine (mul_le_of_le_one_right h5 h4).trans ?_
    exact mul_le_mul_of_nonneg_left (hle _ (by linarith [abs_nonneg (x - x₀)])) hBC
  have h0 : X a (y' a x₀) - x₀ = 0 := by rw [hy'.base, hX, sub_self]
  rw [h0, sub_zero] at h2
  have h9 : X t (y' t x) - x = ((X t (y' t x) - x) - (X t (y' t x') - x')) + (X t (y' t x') - X a (y' a x')) +
      (X a (y' a x') - x') := by ring
  rw [h9]
  refine (abs_add_three _ _ _).trans ?_
  calc _ ≤ B * Cy * (2 * Q) + B * Cy * (2 * Q) + B * Cy * (2 * Q) := add_le_add (add_le_add h1 h3) h2
    _ = _ := by ring

/-! ### Functions of the mass coordinate -/

open AgeStart in
/-- The density of a gas that has a finite entropy relative to Maxwellians in a box, and its mass coordinate. -/
theorem exists_dat {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C r₀ : ℝ, 1 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ (h x₀ : ℝ) (S : ℝ → State) (g : Phase → ℝ) (y : ℝ → ℝ), 0 ≤ h →
      StateMeas S → (∀ x, (S x).InBox m B) → Measurable g → (∀ z, 0 ≤ g z) → y x₀ = 0 →
      (∀ x x', y x' - y x = ∫ r in x..x', dens (fun v => g (r, v))) →
      relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal h →
        ∃ E : ℝ → ℝ≥0∞, AgeDat C r₀ h x₀ (fun x => dens fun v => g (x, v)) (fun x => (S x).ρ) E y := by
  obtain ⟨C, hC, hchange⟩ := change_reference hm hB
  refine ⟨C, min m 1, hC, lt_min hm one_pos, min_le_right _ _, ?_⟩
  intro h x₀ S g y h0 hS hb hgm hg0 hy0 hysp hent
  have hwm : Measurable (fun z : Phase => (S z.1).gas z.2) := gas_field_meas hS
  have hrelm : Measurable (fun z : Phase => ENNReal.ofReal (relDensity (g z) ((S z.1).gas z.2))) :=
    (relDensity_meas hgm hwm).ennreal_ofReal
  exact ⟨fun x => ∫⁻ v, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v)),
    { C1 := hC
      r0 := lt_min hm one_pos
      r1 := min_le_right _ _
      h0 := h0
      ρm := (hgm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
      ρ0 := fun x => integral_nonneg fun v => hg0 _
      mR := hS.1
      iR := fun a b => by
        refine (intervalIntegrable_const (c := B) (μ := volume)).mono_fun hS.1.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        change |(S x).ρ| ≤ |B|
        rw [abs_of_nonneg (hm.le.trans (hb x).1), abs_of_nonneg (by linarith)]
        exact (hb x).2.1
      Rge := fun x => (min_le_left _ _).trans (hb x).1
      Em := Measurable.lintegral_prod_right' (f := fun z : Phase => ENNReal.ofReal (relDensity (g z) ((S z.1).gas z.2))) hrelm
      Eint := by rw [← relEnt_eq hS hgm]; exact hent
      young := fun x s hs => by
        have hbx := hb x
        have hgx : Measurable fun v => g (x, v) := hgm.comp measurable_prodMk_left
        exact young_dens hC (hm.trans_le hbx.1) (hm.trans_le hbx.2.2.2.1) hgx (hchange _ _ _ hbx hbx hgx fun v => hg0 _).2 hs
      y0 := hy0
      ysp := hysp }⟩

/-- The square of a bounded function of the mass coordinate, integrated over `x`: where the density is not small `dx ≤ C dy`, and the
other set has at most the measure `C h`. -/
theorem pull_sq {m B K : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hK : 1 ≤ K) :
    ∃ C ≥ (1 : ℝ), ∀ (h x₀ q : ℝ) (S : ℝ → State) (g : Phase → ℝ) (y D : ℝ → ℝ), 0 ≤ h → 0 ≤ q →
      StateMeas S → (∀ x, (S x).InBox m B) → Measurable g → (∀ z, 0 ≤ g z) → y x₀ = 0 →
      (∀ x x', y x' - y x = ∫ r in x..x', dens (fun v => g (r, v))) →
      relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal h → (∀ r, 0 ≤ D r) → (∀ r, D r ≤ K) →
      (∫⁻ r, ENNReal.ofReal (D r ^ 2)) ≤ ENNReal.ofReal q →
        (∫⁻ x, ENNReal.ofReal (D (y x) ^ 2)) ≤ ENNReal.ofReal (C * (q + h)) := by
  obtain ⟨C, r₀, hC, hr0, hr1, hdat⟩ := exists_dat hm hB
  have hK0 : 0 < K := by linarith
  refine ⟨max 1 (max (2 / r₀) (16 * C * K ^ 2 / r₀ ^ 2)), le_max_left _ _, ?_⟩
  intro h x₀ q S g y D h0 hq hS hb hgm hg0 hy0 hysp hent hD0 hDK hDi
  obtain ⟨E, H⟩ := hdat h x₀ S g y h0 hS hb hgm hg0 hy0 hysp hent
  refine (H.ref_part hK hq hD0 hDK hDi).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 2 / r₀ ≤ max 1 (max (2 / r₀) (16 * C * K ^ 2 / r₀ ^ 2)) := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 16 * C * K ^ 2 / r₀ ^ 2 ≤ max 1 (max (2 / r₀) (16 * C * K ^ 2 / r₀ ^ 2)) := (le_max_right _ _).trans (le_max_right _ _)
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hq) (mul_le_mul_of_nonneg_right h2 h0)

/-! ### The points `X(t, y)` of a smooth reference -/

/-- The derivatives of `X(t, y)`, also at the first time. -/
theorem dispRef_of_smooth {F : Ref} {m B a x₀ E : ℝ} (hpt : ∀ t ≥ a, ∀ y, ConvergeAux.RefPoint F t y)
    (hmass : ∀ t ≥ a, ∀ y, deriv (fun s => F.τ s y) t = F.a t y) (hE : ∀ t ≥ a, ∀ y, |F.a t y| ≤ E)
    (bτ : ∀ t ≥ a, ∀ y, m ≤ F.τ t y ∧ F.τ t y ≤ B) (bu : ∀ t ≥ a, ∀ y, |F.u t y| ≤ B)
    (bθ : ∀ t ≥ a, ∀ y, m ≤ F.θ t y ∧ F.θ t y ≤ B) :
    DispRef m B a F (SpaceAux.refPos F a x₀) := by
  obtain ⟨h1, h2⟩ := SpaceAux.refPos_deriv (x₀ := x₀) hpt hmass hE
  have cτ : ∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry F.τ) (t, y) := fun t ht y => (hpt t ht y).sτ.continuousAt
  have cu : ∀ t ≥ a, ∀ y, ContinuousAt (Function.uncurry F.u) (t, y) := fun t ht y => (hpt t ht y).su.continuousAt
  refine ⟨cτ, cu, fun t ht y => (hpt t ht y).sθ.continuousAt, bτ, bu, bθ, h2, fun t ht y => ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hlt
  · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi a) (fun s hs => (h1 s hs y).differentiableAt.differentiableWithinAt)
      ?_ self_mem_nhdsWithin ?_
    · have hu0 : Continuous fun s : ℝ => F.u (max s a) 0 :=
        (late_continuous cu).comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop)
      have c1 : Continuous fun s : ℝ => ∫ r in a..s, F.u (max r a) 0 :=
        intervalIntegral.continuous_primitive (fun _ _ => hu0.intervalIntegrable _ _) a
      have c2 : Continuous fun s : ℝ => ∫ η in (0 : ℝ)..y, F.τ (max s a) η :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s η => F.τ (max s a) η) (late_continuous cτ) 0 y
      have c3 : ContinuousWithinAt (fun s => x₀ + (∫ r in a..s, F.u (max r a) 0) + ∫ η in (0 : ℝ)..y, F.τ (max s a) η) (Ioi a) a :=
        ((continuous_const.add c1).add c2).continuousWithinAt
      refine c3.congr (fun s hs => ?_) ?_
      · unfold SpaceAux.refPos
        rw [max_eq_left (le_of_lt hs)]
      · unfold SpaceAux.refPos
        rw [max_self]
    · have h3 : Tendsto (fun s : ℝ => F.u s y) (𝓝[>] a) (𝓝 (F.u a y)) := by
        have h4 : ContinuousAt (fun s : ℝ => F.u s y) a :=
          ContinuousAt.comp (f := fun s : ℝ => (s, y)) (g := Function.uncurry F.u) (x := a) (cu a le_rfl y) (by fun_prop)
        exact h4.tendsto.mono_left nhdsWithin_le_nhds
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (h1 s hs y).deriv.symm
  · exact (h1 t hlt y).hasDerivWithinAt

theorem refPos_start (F : Ref) (a x₀ : ℝ) : SpaceAux.refPos F a x₀ a 0 = x₀ := by
  unfold SpaceAux.refPos
  simp

/-! ### The inverse function of `X(a, ·)` -/

namespace DispRef

variable {m B a : ℝ} {F : Ref} {X : ℝ → ℝ → ℝ}

theorem X_dist (h : DispRef m B a F X) (hm : 0 < m) {t : ℝ} (ht : a ≤ t) (y y' : ℝ) :
    m * |y - y'| ≤ |X t y - X t y'| ∧ |X t y - X t y'| ≤ B * |y - y'| := by
  have key : ∀ c d : ℝ, c ≤ d → m * (d - c) ≤ X t d - X t c ∧ X t d - X t c ≤ B * (d - c) := by
    intro c d hcd
    have hd : Differentiable ℝ (X t) := fun y => (h.Xy t ht y).differentiableAt
    constructor
    · exact mul_sub_le_image_sub_of_le_deriv hd (fun y => by rw [(h.Xy t ht y).deriv]; exact (h.bτ t ht y).1) hcd
    · exact image_sub_le_mul_sub_of_deriv_le hd (fun y => by rw [(h.Xy t ht y).deriv]; exact (h.bτ t ht y).2) hcd
  rcases le_total y y' with hy | hy
  · obtain ⟨h1, h2⟩ := key y y' hy
    have h3 : 0 ≤ m * (y' - y) := mul_nonneg hm.le (by linarith)
    rw [abs_sub_comm y, abs_sub_comm (X t y), abs_of_nonneg (by linarith : 0 ≤ y' - y),
      abs_of_nonneg (by linarith : 0 ≤ X t y' - X t y)]
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := key y' y hy
    have h3 : 0 ≤ m * (y - y') := mul_nonneg hm.le (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ y - y'), abs_of_nonneg (by linarith : 0 ≤ X t y - X t y')]
    exact ⟨h1, h2⟩

theorem X_mono (h : DispRef m B a F X) (hm : 0 < m) {t : ℝ} (ht : a ≤ t) : StrictMono (X t) :=
  strictMono_of_deriv_pos fun y => by rw [(h.Xy t ht y).deriv]; exact hm.trans_le (h.bτ t ht y).1

theorem X_surjective (h : DispRef m B a F X) (hm : 0 < m) {t : ℝ} (ht : a ≤ t) : Function.Surjective (X t) := by
  have hd : Differentiable ℝ (X t) := fun y => (h.Xy t ht y).differentiableAt
  have key : ∀ c d : ℝ, c ≤ d → m * (d - c) ≤ X t d - X t c := fun c d hcd =>
    mul_sub_le_image_sub_of_le_deriv hd (fun y => by rw [(h.Xy t ht y).deriv]; exact (h.bτ t ht y).1) hcd
  intro x
  have h1 : ∃ c, X t c ≤ x := ⟨-(|X t 0 - x| / m), by
    have h2 := key (-(|X t 0 - x| / m)) 0 (by have : 0 ≤ |X t 0 - x| / m := by positivity
                                              linarith)
    have h3 : m * (0 - -(|X t 0 - x| / m)) = |X t 0 - x| := by field_simp; ring
    rw [h3] at h2
    linarith [le_abs_self (X t 0 - x)]⟩
  have h1' : ∃ b, x ≤ X t b := ⟨|X t 0 - x| / m, by
    have h2 := key 0 (|X t 0 - x| / m) (by positivity)
    have h3 : m * (|X t 0 - x| / m - 0) = |X t 0 - x| := by field_simp; ring
    rw [h3] at h2
    linarith [neg_abs_le (X t 0 - x)]⟩
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd'⟩ := h1'
  exact mem_range_of_exists_le_of_exists_ge (h.X_continuous ht) ⟨c, hc⟩ ⟨d, hd'⟩

theorem exists_inverse (h : DispRef m B a F X) (hm : 0 < m) {t : ℝ} (ht : a ≤ t) :
    ∃ Y : ℝ → ℝ, (∀ x, X t (Y x) = x) ∧ (∀ y, Y (X t y) = y) ∧ Continuous Y ∧ ∀ x, HasDerivAt Y (F.τ t (Y x))⁻¹ x := by
  choose Y hY using h.X_surjective hm ht
  have hinj : ∀ y, Y (X t y) = y := fun y => (h.X_mono hm ht).injective (hY _)
  have hlip : ∀ x x', |Y x - Y x'| ≤ m⁻¹ * |x - x'| := fun x x' => by
    have h1 := (h.X_dist hm ht (Y x) (Y x')).1
    rw [hY, hY] at h1
    rw [← div_eq_inv_mul, le_div_iff₀ hm]; linarith
  have hcont : Continuous Y := by
    have : LipschitzWith (Real.toNNReal m⁻¹) Y := LipschitzWith.of_dist_le_mul fun x x' => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact hlip x x'
    exact this.continuous
  refine ⟨Y, hY, hinj, hcont, fun x => ?_⟩
  exact HasDerivAt.of_local_left_inverse hcont.continuousAt (h.Xy t ht (Y x))
    (hm.trans_le (h.bτ t ht _).1).ne' (Eventually.of_forall hY)

end DispRef

/-- The entropy relative to a flow at the first time bounds the displacement. -/
theorem disp_start {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ (a p W e x₀ : ℝ) (F : Ref) (X : ℝ → ℝ → ℝ) (S : ℝ → State) (g : Phase → ℝ) (Y : ℝ → ℝ),
      DispRef m B a F X → 6 < p → 0 ≤ W → X a 0 = x₀ → 0 < e → (∀ y, F.state a y = S (X a y)) → Measurable g →
      (∀ z, 0 ≤ g z) → phaseNorm p g ≤ ENNReal.ofReal W → Y x₀ = 0 →
      (∀ x x', Y x' - Y x = ∫ s in x..x', dens (fun v => g (s, v))) →
      relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal e → ∀ x, |X a (Y x) - x| ≤ C * (e + Real.sqrt (e * |x - x₀|)) := by
  obtain ⟨Cy, hCy, hYB⟩ : ∃ C ≥ (1 : ℝ), YoungBound (min m B⁻¹) (max B m⁻¹) C := young_interval (box_pos hm hB) (box_one hB)
  refine ⟨B * Cy, one_le_mul_of_one_le_of_one_le hB hCy, ?_⟩
  intro a p W e x₀ F X S g Y hF hp hW hX he hS hg hg0 hgW hY0 hY hent x
  obtain ⟨Yi, hYi1, hYi2, hYic, hYid⟩ := hF.exists_inverse hm le_rfl
  have hSe : ∀ x, S x = F.state a (Yi x) := fun x => by rw [hS, hYi1]
  have hSm : StateMeas S := by
    have h1 := hF.stateMeas le_rfl hYic.measurable
    simpa only [← hSe] using h1
  have hSb : ∀ x, (S x).InBox (min m B⁻¹) (max B m⁻¹) := fun x => by rw [hSe]; exact hF.box hm le_rfl _
  have hYi0 : Yi x₀ = 0 := by rw [← hX]; exact hYi2 0
  have hτi : Continuous fun x => (F.τ a (Yi x))⁻¹ :=
    ((hF.slice le_rfl).1.comp hYic).inv₀ fun x => (hm.trans_le (hF.bτ a le_rfl _).1).ne'
  have h1 : Yi x - Yi x₀ = ∫ s in x₀..x, (F.τ a (Yi s))⁻¹ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hYid s) (hτi.intervalIntegrable _ _)).symm
  have h2 := hY x₀ x
  rw [hY0, sub_zero] at h2
  rw [hYi0, sub_zero] at h1
  have h3 : Y x - Yi x = ∫ s in x₀..x, (dens (fun v => g (s, v)) - (S s).ρ) := by
    rw [h1, h2, ← intervalIntegral.integral_sub (dens_intervalIntegrable hp hW hg hgW _ _) (hτi.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hSe s]
    rfl
  have h4 := (ofReal_abs_integral_le (fun s => dens (fun v => g (s, v)) - (S s).ρ) x₀ x).trans
    (dens_diff_integral (box_pos hm hB) (box_one hB) hYB hp hW hSm hSb hg hg0 hgW he hent min_le_max)
  rw [← h3, max_sub_min_eq_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  have h5 := (hF.X_dist hm le_rfl (Y x) (Yi x)).2
  rw [hYi1] at h5
  calc _ ≤ _ := h5
    _ ≤ B * (Cy * (e + Real.sqrt (e * |x - x₀|))) := mul_le_mul_of_nonneg_left h4 (by linarith)
    _ = _ := by ring

/-! ### The integral of the square of a distance -/

private lemma dist_local {E t K C M x z d : ℝ}
    (hE : 0 < E) (ht : 0 < t) (hK : 1 ≤ K) (hC : 1 ≤ C) (hM : 1 ≤ M)
    (hx : |x| ≤ M * (t + E))
    (hz : |z - x| ≤ C * Real.sqrt (E * (t + E + |x|)))
    (hd0 : 0 ≤ d) (hd : d ≤ K) (hdl : d ≤ K * |z / t - x / t|) :
    d ^ 2 ≤ (4 * K ^ 2 * C ^ 2 * (1 + M)) * E / (t + E) := by
  have hq : 0 < t + E := by linarith
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := by linarith
  have hM0 : 0 < M := by linarith
  have hsq : d ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hd0 hd 2
  apply (le_div_iff₀ hq).2
  by_cases hte : t ≤ E
  · have h1 : t + E ≤ 2 * E := by linarith
    have h2 : 2 ≤ 4 * C ^ 2 * (1 + M) := by
      have hc2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
      nlinarith [mul_nonneg (sub_nonneg.mpr hc2) (show 0 ≤ M by linarith)]
    calc
      d ^ 2 * (t + E) ≤ K ^ 2 * (2 * E) :=
        mul_le_mul hsq h1 hq.le (sq_nonneg _)
      _ ≤ K ^ 2 * ((4 * C ^ 2 * (1 + M)) * E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hE.le) (sq_nonneg _)
      _ = _ := by ring
  · have het : E ≤ t := le_of_not_ge hte
    have hdiff : |z / t - x / t| = |z - x| / t := by
      rw [← sub_div, abs_div, abs_of_pos ht]
    rw [hdiff] at hdl
    have hdt : d * t ≤ K * |z - x| := by
      rw [← mul_div_assoc] at hdl
      exact (le_div_iff₀ ht).1 hdl
    have hdt' : d * t ≤ K * (C * Real.sqrt (E * (t + E + |x|))) :=
      hdt.trans (mul_le_mul_of_nonneg_left hz hK0.le)
    have hsq' := pow_le_pow_left₀ (mul_nonneg hd0 ht.le) hdt' 2
    have hrad : 0 ≤ E * (t + E + |x|) := by positivity
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hrad] at hsq'
    have hx' : t + E + |x| ≤ (1 + M) * (t + E) := by linarith
    have hq' : (t + E) ^ 2 ≤ 4 * t ^ 2 := by
      have hqt : t + E ≤ 2 * t := by linarith
      nlinarith [pow_le_pow_left₀ hq.le hqt 2]
    apply (mul_le_mul_iff_left₀ (show 0 < t ^ 2 by positivity)).1
    calc
      d ^ 2 * (t + E) * t ^ 2 = d ^ 2 * t ^ 2 * (t + E) := by ring
      _ ≤ K ^ 2 * (C ^ 2 * (E * (t + E + |x|))) * (t + E) :=
        mul_le_mul_of_nonneg_right hsq' hq.le
      _ ≤ K ^ 2 * (C ^ 2 * (E * ((1 + M) * (t + E)))) * (t + E) := by
        gcongr
      _ = K ^ 2 * C ^ 2 * E * (1 + M) * (t + E) ^ 2 := by ring
      _ ≤ K ^ 2 * C ^ 2 * E * (1 + M) * (4 * t ^ 2) :=
        mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = _ := by ring

private lemma dist_far {E t K C M x z : ℝ}
    (hE : 0 < E) (ht : 0 < t) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hM : 1 ≤ M) (hMK : 2 * K ≤ M) (hMC : 8 * C ^ 2 ≤ M)
    (hx : M * (t + E) ≤ |x|)
    (hz : |z - x| ≤ C * Real.sqrt (E * (t + E + |x|))) :
    2 * K ≤ |x / t| ∧ 2 * |z / t - x / t| ≤ |x / t| := by
  have hq : 0 < t + E := by linarith
  have hM0 : 0 < M := by linarith
  have hC0 : 0 < C := by linarith
  have hqx : t + E ≤ |x| := (le_mul_of_one_le_left hq.le hM).trans hx
  have hEx : 8 * C ^ 2 * E ≤ |x| := by
    calc
      _ ≤ M * E := mul_le_mul_of_nonneg_right hMC hE.le
      _ ≤ M * (t + E) := mul_le_mul_of_nonneg_left (by linarith) hM0.le
      _ ≤ _ := hx
  have h2x : t + E + |x| ≤ 2 * |x| := by linarith
  have hrad : 0 ≤ E * (t + E + |x|) := by positivity
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [mul_pow, Real.sq_sqrt hrad] at hsq
  have hsq' : (2 * |z - x|) ^ 2 ≤ |x| ^ 2 := by
    calc
      _ = 4 * |z - x| ^ 2 := by ring
      _ ≤ 4 * (C ^ 2 * (E * (t + E + |x|))) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ 4 * (C ^ 2 * (E * (2 * |x|))) := by gcongr
      _ = (8 * C ^ 2 * E) * |x| := by ring
      _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hEx (abs_nonneg _)
      _ = _ := (sq _).symm
  have hzx : 2 * |z - x| ≤ |x| := by
    nlinarith [abs_nonneg x, abs_nonneg (z - x)]
  rw [abs_div, abs_of_pos ht, ← sub_div, abs_div, abs_of_pos ht]
  constructor
  · apply (le_div_iff₀ ht).2
    calc
      2 * K * t ≤ M * t := mul_le_mul_of_nonneg_right hMK ht.le
      _ ≤ M * (t + E) := mul_le_mul_of_nonneg_left (by linarith) hM0.le
      _ ≤ _ := hx
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hzx ht.le

set_option maxHeartbeats 1000000 in
/-- If the points `z(x)` are near `x`, and a distance `d(x)` is at most `K |z / t - x / t|` and vanishes for large `|x / t|`, then the
integral of `d²` is at most `D E`, for every `t > 0`. -/
theorem dist_int {K C : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) :
    ∃ D ≥ (1 : ℝ), ∀ (E t : ℝ) (z d : ℝ → ℝ), 0 < E → 0 < t → (∀ x, |z x - x| ≤ C * Real.sqrt (E * (t + E + |x|))) →
      (∀ x, 0 ≤ d x) → (∀ x, d x ≤ K) → (∀ x, d x ≤ K * |z x / t - x / t|) →
      (∀ x, 2 * K ≤ |x / t| → 2 * |z x / t - x / t| ≤ |x / t| → d x = 0) →
        (∫⁻ x, ENNReal.ofReal (d x ^ 2)) ≤ ENNReal.ofReal (D * E) := by
  let M := max (max 1 (2 * K)) (8 * C ^ 2)
  have hM : 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMK : 2 * K ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMC : 8 * C ^ 2 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < K := by linarith
  have hC0 : 0 < C := by linarith
  let A := 4 * K ^ 2 * C ^ 2 * (1 + M)
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨max 1 (2 * M * A), le_max_left _ _, ?_⟩
  intro E t z d hE ht hz hd0 hdK hdl hfar
  have hq : 0 < t + E := by linarith
  let U := M * (t + E)
  let V := A * E / (t + E)
  have hU : 0 < U := by dsimp only [U]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  calc
    _ ≤ ∫⁻ x, (Icc (-U) U).indicator (fun _ => ENNReal.ofReal V) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Icc (-U) U
      · change ENNReal.ofReal (d x ^ 2) ≤ _
        rw [Set.indicator_of_mem hx]
        apply ENNReal.ofReal_le_ofReal
        exact dist_local hE ht hK hC hM (abs_le.mpr hx) (hz x) (hd0 x) (hdK x) (hdl x)
      · change ENNReal.ofReal (d x ^ 2) ≤ _
        rw [Set.indicator_of_notMem hx]
        have hx' : U ≤ |x| := le_of_not_ge fun hle => hx (abs_le.mp hle)
        obtain ⟨h1, h2⟩ := dist_far hE ht hK hC hM hMK hMC hx' (hz x)
        rw [hfar x h1 h2]
        simp
    _ = ENNReal.ofReal (2 * M * A * E) := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hV.le]
      congr 1
      dsimp only [U, V]
      field_simp
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hE.le)

/-- The two forms of the bound for the displacement. -/
theorem disp_form {e T x : ℝ} (he : 0 ≤ e) (hT : 0 ≤ T) :
    e + Real.sqrt (e * (T + |x|)) ≤ 2 * Real.sqrt (e * (T + e + |x|)) := by
  have hx := abs_nonneg x
  have h1 : e ≤ Real.sqrt (e * (T + e + |x|)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg he (add_nonneg hT hx)]
  have h2 : Real.sqrt (e * (T + |x|)) ≤ Real.sqrt (e * (T + e + |x|)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) he)
  linarith

end GasFollowsEuler.Disp
