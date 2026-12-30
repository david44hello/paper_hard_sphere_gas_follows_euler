-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.LinStabilityAux

import all BoltzmannRelaxation.Proofs.PartB_Core

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `g` satisfies `(∂_t + v₁ ∂_x) g = 2 Q(G, g) + q` along almost every free path for `a ≤ t ≤ b`. -/
def SolvesLinear (a b : ℝ) (G g q : ℝ → Phase → ℝ) : Prop :=
  ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc a b,
    let path := fun s => z.1 + (s - a) * z.2 0
    let rhs := fun s => 2 * Qbilin (fun w => G s (path s, w)) (fun w => g s (path s, w)) z.2 + q s (path s, z.2)
    IntervalIntegrable rhs volume a t ∧ g t (path t, z.2) = g a z + ∫ s in a..t, rhs s

/-! ### Free paths -/

/-- The free transport `(x, v) ↦ (x + r v₁, v)`. -/
private def shiftP (r : ℝ) (z : Phase) : Phase := (z.1 + r * z.2 0, z.2)

private lemma shiftP_meas : Measurable fun p : ℝ × Phase => shiftP p.1 p.2 := by
  unfold shiftP; fun_prop

private lemma shiftP_mp (r : ℝ) : MeasurePreserving (shiftP r) volume volume := by
  have hm : Measurable (shiftP r) := shiftP_meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change ((volume : Measure ℝ).prod (volume : Measure Vec3)) (shiftP r ⁻¹' S) =
    ((volume : Measure ℝ).prod (volume : Measure Vec3)) S
  rw [Measure.prod_apply_symm (hm hS), Measure.prod_apply_symm hS]
  refine lintegral_congr fun v => ?_
  have hslice : MeasurableSet ((fun x : ℝ => (x, v)) ⁻¹' S) :=
    (measurable_id.prodMk measurable_const) hS
  exact (measurePreserving_add_right (volume : Measure ℝ) (r * v 0)).measure_preimage
    hslice.nullMeasurableSet

private lemma shiftP_back (r : ℝ) (z : Phase) : shiftP r (shiftP (-r) z) = z := by
  unfold shiftP
  ext <;> simp

private lemma ae_shift {P : Phase → Prop} (h : ∀ᵐ z : Phase, P z) (r : ℝ) :
    ∀ᵐ z : Phase, P (shiftP r z) :=
  (shiftP_mp r).quasiMeasurePreserving.ae h

private lemma ae_unshift {P : Phase → Prop} {r : ℝ} (h : ∀ᵐ z : Phase, P (shiftP r z)) :
    ∀ᵐ z : Phase, P z := by
  filter_upwards [ae_shift h (-r)] with z hz
  rwa [shiftP_back] at hz

private lemma ae_path {a s₀ e : ℝ} {P : ℝ × Phase → Prop} (hP : MeasurableSet {p | P p})
    (h : ∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase, P (s, z)) :
    ∀ᵐ z : Phase, ∀ᵐ s ∂volume.restrict (Icc s₀ e), P (s, shiftP (s - a) z) := by
  have hm : Measurable fun p : ℝ × Phase => (p.1, shiftP (p.1 - a) p.2) := by
    unfold shiftP; fun_prop
  have hS : MeasurableSet {p : ℝ × Phase | P (p.1, shiftP (p.1 - a) p.2)} := hm hP
  refine (Measure.ae_ae_comm (p := fun s z => P (s, shiftP (s - a) z)) hS).mp ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ae_shift (h s hs) (s - a)

private lemma ae_slices {P : Phase → Prop} (h : ∀ᵐ z : Phase, P z) :
    ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, P (x, v) :=
  Measure.ae_ae_of_ae_prod h

private lemma ae_of_slices {P : ℝ → Prop} (h : ∀ᵐ x : ℝ, P x) : ∀ᵐ z : Phase, P z.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

private lemma phaseNorm_iff {p A : ℝ} (hA : 0 ≤ A) (f : Phase → ℝ) :
    phaseNorm p f ≤ ENNReal.ofReal A ↔ ∀ᵐ z : Phase, ang z.2 ^ p * |f z| ≤ A := by
  unfold phaseNorm
  constructor
  · intro h
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f z|))] with z hz
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp (hz.trans h)
  · intro h
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h] with z hz
    exact ENNReal.ofReal_le_ofReal hz

private lemma unweight {p A x : ℝ} {v : Vec3} (h : ang v ^ p * x ≤ A) : x ≤ A * ang v ^ (-p) := by
  have hv := ang_pos v
  calc x = (ang v ^ p * x) * ang v ^ (-p) := by
        rw [mul_right_comm, ← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hv.le _)

/-! ### The equation along a path -/

private noncomputable def pathN (G : ℝ → Phase → ℝ) (p : ℝ × Phase) : ℝ :=
  nu (fun w => G p.1 (p.2.1, w)) p.2.2

private noncomputable def pathR (G g q : ℝ → Phase → ℝ) (p : ℝ × Phase) : ℝ :=
  2 * Qbilin (fun w => G p.1 (p.2.1, w)) (fun w => g p.1 (p.2.1, w)) p.2.2 + q p.1 p.2

private lemma pathN_meas {G : ℝ → Phase → ℝ} (hG : Measurable (Function.uncurry G)) :
    Measurable (pathN G) := by
  unfold pathN nu
  apply core_meas_integral
  unfold Function.uncurry
  have h1 : Measurable fun p : (ℝ × Phase) × Vec3 => G p.1.1 (p.1.2.1, p.2) :=
    hG.comp (by fun_prop : Measurable fun p : (ℝ × Phase) × Vec3 => (p.1.1, (p.1.2.1, p.2)))
  exact (by fun_prop : Measurable fun p : (ℝ × Phase) × Vec3 => ‖p.1.2.2 - p.2‖).mul h1

private lemma pathQ_meas {G g : ℝ → Phase → ℝ} (hG : Measurable (Function.uncurry G))
    (hg : Measurable (Function.uncurry g)) :
    Measurable fun p : ℝ × Phase => Qplus (fun w => G p.1 (p.2.1, w)) (fun w => g p.1 (p.2.1, w)) p.2.2 := by
  unfold Qplus
  apply core_meas_integral
  unfold Function.uncurry
  apply core_meas_integral
  unfold Function.uncurry vPost wPost
  have h1 : Measurable fun q : ((ℝ × Phase) × Vec3) × Sphere2 => (q.1.1.1, (q.1.1.2.1,
      (1 / 2 : ℝ) • (q.1.1.2.2 + q.1.2) + (‖q.1.1.2.2 - q.1.2‖ / 2) • q.2.1)) := by fun_prop
  have h2 : Measurable fun q : ((ℝ × Phase) × Vec3) × Sphere2 => (q.1.1.1, (q.1.1.2.1,
      (1 / 2 : ℝ) • (q.1.1.2.2 + q.1.2) - (‖q.1.1.2.2 - q.1.2‖ / 2) • q.2.1)) := by fun_prop
  have h3 : Measurable fun q : ((ℝ × Phase) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖ := by fun_prop
  exact h3.mul ((hG.comp h1).mul (hg.comp h2))

private lemma pathR_meas {G g q : ℝ → Phase → ℝ} (hG : Measurable (Function.uncurry G))
    (hg : Measurable (Function.uncurry g)) (hq : Measurable (Function.uncurry q)) :
    Measurable (pathR G g q) := by
  unfold pathR Qbilin
  have h1 := pathQ_meas hG hg
  have h2 := pathQ_meas hg hG
  have h3 := pathN_meas hG
  have h4 := pathN_meas hg
  have h5 : Measurable fun p : ℝ × Phase => G p.1 (p.2.1, p.2.2) := hG
  have h6 : Measurable fun p : ℝ × Phase => g p.1 (p.2.1, p.2.2) := hg
  have h7 : Measurable fun p : ℝ × Phase => q p.1 p.2 := hq
  exact ((((h1.add h2).sub (h5.mul h4)).sub (h6.mul h3)).const_mul (1 / 2)).const_mul 2 |>.add h7

/-- The estimate along one path, with a weight that changes slowly. -/
private lemma path_scalar {y D N o : ℝ → ℝ} {s₀ s₁ κ P η Y E h : ℝ} (hs : s₀ ≤ s₁) (hκ : 0 ≤ κ)
    (hP : 0 ≤ P) (hη : 0 < η) (hη' : η < 1 / 4) (hY : 0 ≤ Y) (hE : 0 ≤ E) (hh : 0 ≤ h)
    (hi : IntervalIntegrable D volume s₀ s₁)
    (hy : ∀ s ∈ Icc s₀ s₁, y s = y s₀ + ∫ r in s₀..s, D r)
    (ho : ∀ s, 0 < o s) (hoo : ∀ r ≤ s₁, o s₁ ≤ o r * Real.exp (κ * (s₁ - r)))
    (hd : ∀ᵐ r ∂volume.restrict (Ioc s₀ s₁), κ ≤ η * N r ∧
      o r * (P * |D r + N r * y r|) ≤ (1 - 2 * η) * N r * Y + N r * E + h) :
    o s₁ * (P * |y s₁|) ≤ max (o s₀ * (P * |y s₀|)) ((1 - η) * Y + 2 * E) + h * (s₁ - s₀) := by
  let w : ℝ → ℝ := fun r => (o s₁ * P) * Real.exp (κ * (r - s₁))
  let w' : ℝ → ℝ := fun r => (o s₁ * P) * (κ * Real.exp (κ * (r - s₁)))
  have hw0 : ∀ r, 0 ≤ w r := fun r => mul_nonneg (mul_nonneg (ho _).le hP) (Real.exp_pos _).le
  have hwd : ∀ r, HasDerivAt w (w' r) r := by
    intro r
    have h1 := ((((hasDerivAt_id' r).sub_const s₁).const_mul κ).exp).const_mul (o s₁ * P)
    convert h1 using 1
    simp only [w']; ring
  have hw'c : Continuous w' := by unfold w'; fun_prop
  have hwc : Continuous w := by unfold w; fun_prop
  have hwi : ∀ s ∈ Icc s₀ s₁, w s = w s₀ + ∫ r in s₀..s, w' r := by
    intro s _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hwd r) (hw'c.intervalIntegrable _ _)]
    ring
  have hwo : ∀ r ≤ s₁, w r ≤ o r * P := by
    intro r hr
    have h1 := hoo r hr
    have h2 : Real.exp (κ * (s₁ - r)) * Real.exp (κ * (r - s₁)) = 1 := by
      rw [← Real.exp_add]; simp; ring
    calc w r = (o s₁ * Real.exp (κ * (r - s₁))) * P := by simp only [w]; ring
      _ ≤ ((o r * Real.exp (κ * (s₁ - r))) * Real.exp (κ * (r - s₁))) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hP
      _ = o r * P := by rw [mul_assoc (o r), h2, mul_one]
  have hyc : ContinuousOn y (Icc s₀ s₁) := by
    have h1 : ContinuousOn (fun s => y s₀ + ∫ r in s₀..s, D r) (Icc s₀ s₁) := by
      have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
      rw [uIcc_of_le hs] at this
      exact continuousOn_const.add this
    exact h1.congr hy
  let z : ℝ → ℝ := fun r => y r * w r
  let D' : ℝ → ℝ := fun r => D r * w r + y r * w' r
  have hD'i : IntervalIntegrable D' volume s₀ s₁ := by
    refine (hi.mul_continuousOn hwc.continuousOn).add ?_
    have : ContinuousOn (fun r => y r * w' r) (uIcc s₀ s₁) := by
      rw [uIcc_of_le hs]; exact hyc.mul hw'c.continuousOn
    exact this.intervalIntegrable
  have hz : ∀ s ∈ Icc s₀ s₁, z s = z s₀ + ∫ r in s₀..s, D' r := by
    intro s hs'
    have h1 := ac_prod_sub_eq_integral hs'.1
      (hi.mono_set (by rw [uIcc_of_le hs, uIcc_of_le hs'.1]; exact Icc_subset_Icc_right hs'.2))
      (hw'c.intervalIntegrable _ _)
      (fun r hr => hy r ⟨hr.1, hr.2.trans hs'.2⟩) (fun r hr => hwi r ⟨hr.1, hr.2.trans hs'.2⟩)
    simp only [z, D']; linarith
  have hmain := linS_scalar_abs (y := z) (D := D') (k := fun r => N r - κ) (L := (1 - η) * Y + 2 * E)
    hs hh hD'i hz (by
      filter_upwards [hd, ae_restrict_mem measurableSet_Ioc] with r hr hr'
      have hN : 0 ≤ N r := by
        by_contra! hc
        nlinarith [hr.1]
      have hκN : κ ≤ N r := by nlinarith [hr.1]
      refine ⟨by linarith, ?_⟩
      have e1 : D' r + (N r - κ) * z r = w r * (D r + N r * y r) := by
        simp only [D', z, w', w]; ring
      rw [e1, abs_mul, abs_of_nonneg (hw0 r)]
      have h1 : w r * |D r + N r * y r| ≤ o r * (P * |D r + N r * y r|) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hwo r hr'.2) (abs_nonneg _)
      refine h1.trans (hr.2.trans ?_)
      have h2 : (1 - η) * N r ≤ N r - κ := by linarith [hr.1]
      have h3 : 0 ≤ (1 - η) * Y + 2 * E := by
        have : 0 ≤ (1 - η) * Y := mul_nonneg (by linarith) hY
        linarith
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      have h5 : 0 ≤ N r * Y := mul_nonneg hN hY
      have h6 : 0 ≤ N r * E := mul_nonneg hN hE
      nlinarith [mul_nonneg (sq_nonneg η) h5])
  have e2 : |z s₁| = o s₁ * (P * |y s₁|) := by
    simp only [z, w, sub_self, mul_zero, Real.exp_zero, mul_one]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (ho s₁).le hP)]; ring
  have e3 : |z s₀| ≤ o s₀ * (P * |y s₀|) := by
    simp only [z]
    rw [abs_mul, abs_of_nonneg (hw0 s₀), mul_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hwo s₀ hs) (abs_nonneg _)
  rw [← e2]
  exact hmain.trans (add_le_add (max_le_max e3 le_rfl) le_rfl)

/-- The hypotheses of the lemma, in the form for almost every point. -/
private structure LinHyp (p W ν ℓ₀ a b : ℝ) (G g q : ℝ → Phase → ℝ) (ω : ℝ → ℝ) : Prop where
  mG : Measurable (Function.uncurry G)
  mg : Measurable (Function.uncurry g)
  mq : Measurable (Function.uncurry q)
  nG : ∀ t z, 0 ≤ G t z
  bG : ∀ t ∈ Icc a b, ∀ᵐ z : Phase, G t z ≤ W * ang z.2 ^ (-p)
  lG : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => G t (x, w)) v
  pω : ∀ x, 0 < ω x ∧ ω x ≤ 1
  lω : ∀ x x', ω x ≤ ω x' * Real.exp (|x - x'| / ℓ₀)
  sol : SolvesLinear a b G g q

private lemma omega_meas {ℓ₀ : ℝ} {ω : ℝ → ℝ} (h1 : ∀ x, 0 < ω x ∧ ω x ≤ 1)
    (h2 : ∀ x x', ω x ≤ ω x' * Real.exp (|x - x'| / ℓ₀)) : Measurable ω := by
  have hle : ∀ x x', ω x - ω x' ≤ Real.exp (|x - x'| / ℓ₀) - 1 := by
    intro x x'
    have := h2 x x'
    rcases le_total 1 (Real.exp (|x - x'| / ℓ₀)) with h | h
    · nlinarith [h1 x', h1 x]
    · have h3 : ω x ≤ ω x' := this.trans (mul_le_of_le_one_right (h1 x').1.le h)
      have h4 := h2 x' x
      rw [abs_sub_comm] at h4
      have h5 : ω x' ≤ ω x := h4.trans (mul_le_of_le_one_right (h1 x).1.le h)
      have h6 : ω x = ω x' := le_antisymm h3 h5
      rw [h6] at this ⊢
      have h7 : 1 ≤ Real.exp (|x - x'| / ℓ₀) := by
        by_contra! hc
        nlinarith [h1 x']
      linarith
  refine Continuous.measurable (continuous_iff_continuousAt.mpr fun x₀ => ?_)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Tendsto (fun x => Real.exp (|x - x₀| / ℓ₀) - 1) (𝓝 x₀) (𝓝 0) := by
    have : Continuous fun x : ℝ => Real.exp (|x - x₀| / ℓ₀) - 1 := by fun_prop
    simpa using this.tendsto x₀
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) hc
  rw [Real.dist_eq, abs_le]
  constructor
  · have := hle x₀ x
    rw [abs_sub_comm] at this; linarith
  · exact hle x x₀

/-- The integral of `ang · |g|` at almost every point, with the weight `ω`. -/
private def MomBound (ω : ℝ → ℝ) (g : ℝ → Phase → ℝ) (s n : ℝ) : Prop :=
  ∀ᵐ x : ℝ, ω x * (∫ w, ang w * |g s (x, w)|) ≤ n

private lemma mom_of_bound {p A : ℝ} (hp : 6 < p) {ω : ℝ → ℝ} (hω : ∀ x, 0 < ω x ∧ ω x ≤ 1)
    {g : ℝ → Phase → ℝ} (hg : Measurable (Function.uncurry g)) {s : ℝ}
    (hA : ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s z|) ≤ A * ang z.2) :
    MomBound ω g s (A * ∫ w : Vec3, ang w ^ (-(p - 2))) := by
  filter_upwards [ae_slices hA] with x hx
  have hgm : Measurable fun w => g s (x, w) := hg.comp (by fun_prop : Measurable fun w : Vec3 => (s, (x, w)))
  have ham := linS_measurable_ang
  have hb : ∀ᵐ w : Vec3, ω x * (ang w * |g s (x, w)|) ≤ A * ang w ^ (-(p - 2)) := by
    filter_upwards [hx] with w hw
    have hw' := ang_pos w
    have h1 : ang w * ang w ^ (-p) * ang w = ang w ^ (-(p - 2)) := by
      rw [show -(p - 2) = 1 + -p + 1 by ring, Real.rpow_add hw', Real.rpow_add hw', Real.rpow_one]
    have h2 : |g s (x, w)| = ang w ^ (-p) * (ang w ^ p * |g s (x, w)|) := by
      rw [← mul_assoc, ← Real.rpow_add hw', neg_add_cancel, Real.rpow_zero, one_mul]
    calc ω x * (ang w * |g s (x, w)|)
        = (ang w * ang w ^ (-p)) * (ω x * (ang w ^ p * |g s (x, w)|)) := by
          conv_lhs => rw [h2]
          ring
      _ ≤ (ang w * ang w ^ (-p)) * (A * ang w) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg hw'.le (Real.rpow_nonneg hw'.le _))
      _ = A * (ang w * ang w ^ (-p) * ang w) := by ring
      _ = _ := by rw [h1]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun w => mul_nonneg (hω x).1.le (mul_nonneg (ang_pos w).le (abs_nonneg _)))
    ((integrable_ang_rpow_neg (show (3 : ℝ) < p - 2 by linarith)).const_mul A) hb

private lemma slice_est (H : CitedInputs) {p W ν : ℝ} (hp : 6 < p) (hW : 0 < W) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 4), ∃ C ≥ (1 : ℝ), ∀ (ℓ₀ a b : ℝ) (G g q : ℝ → Phase → ℝ) (ω : ℝ → ℝ),
      LinHyp p W ν ℓ₀ a b G g q ω → ∀ s ∈ Icc a b, ∀ Y n D : ℝ, 0 < Y → 0 ≤ D →
        (∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s z|) ≤ Y) → MomBound ω g s n →
        (∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |q s z|) ≤ D * ang z.2) →
          ∀ᵐ z : Phase, ν * ang z.2 ≤ pathN G (s, z) ∧ pathN G (s, z) ≤ C * ang z.2 ∧
            ω z.1 * (ang z.2 ^ p * |pathR G g q (s, z) + pathN G (s, z) * g s z|) ≤
              (1 - 2 * η) * pathN G (s, z) * Y + C * ang z.2 * (n + D) + C * Y := by
  obtain ⟨η, hη, C, hC, hrhs⟩ := linS_rhs H hp hW
  set I1 := ∫ w : Vec3, ang w ^ (-(p - 1)) with hI1
  have hI1n : 0 ≤ I1 := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  have hWI : 0 ≤ 2 * (W * I1) := by positivity
  refine ⟨η, hη, C + 2 * (W * I1), by linarith, ?_⟩
  intro ℓ₀ a b G g q ω hL s hs Y n D hY hD hgb hn hqb
  have hgood : ∀ᵐ x : ℝ, ∀ v : Vec3, G s (x, v) ≤ W * ang v ^ (-p) →
      ν * ang v ≤ pathN G (s, (x, v)) ∧ pathN G (s, (x, v)) ≤ (2 * (W * I1)) * ang v ∧
        ω x * (ang v ^ p * |2 * Qbilin (fun w => G s (x, w)) (fun w => g s (x, w)) v
          + pathN G (s, (x, v)) * g s (x, v)|) ≤
          (1 - 2 * η) * pathN G (s, (x, v)) * Y + C * ang v * n + C * Y := by
    filter_upwards [ae_slices (hL.bG s hs), hL.lG s hs, ae_slices hgb, hn] with x h1 h2 h3 h4 v hv
    have hGm : Measurable fun w => G s (x, w) :=
      hL.mG.comp (by fun_prop : Measurable fun w : Vec3 => (s, (x, w)))
    have hgm : Measurable fun w => g s (x, w) :=
      hL.mg.comp (by fun_prop : Measurable fun w : Vec3 => (s, (x, w)))
    have hωx := (hL.pω x).1
    refine ⟨h2 v, ?_, ?_⟩
    · have h5 := linS_nu_le hp hGm (fun w => hL.nG s _) h1 v
      have h6 := linS_int_ang_le hp hGm (fun w => hL.nG s _) h1
      have hv' := ang_pos v
      calc pathN G (s, (x, v)) ≤ 2 * ang v * ∫ w, ang w * G s (x, w) := h5
        _ ≤ 2 * ang v * (W * I1) := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by ring
    · have hY' : 0 < Y / ω x := by positivity
      have h3' : ∀ᵐ w : Vec3, |g s (x, w)| ≤ (Y / ω x) * ang w ^ (-p) := by
        filter_upwards [h3] with w hw
        refine unweight ?_
        rw [le_div_iff₀ hωx, mul_comm]; exact hw
      have h7 := hrhs (fun w => G s (x, w)) (fun w => g s (x, w)) hGm hgm (fun w => hL.nG s _) h1
        (Y / ω x) hY' h3' v hv
      have h8 := mul_le_mul_of_nonneg_left h7 hωx.le
      refine h8.trans ?_
      have h9 : ω x * (Y / ω x) = Y := by field_simp
      have h10 : C * ang v * (ω x * ∫ w, ang w * |g s (x, w)|) ≤ C * ang v * n :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg (by linarith) (ang_pos v).le)
      have h11 : C * Y / ang v ≤ C * Y := div_le_self (by positivity) (one_le_ang v)
      calc _ = (1 - 2 * η) * nu (fun w => G s (x, w)) v * (ω x * (Y / ω x)) +
            C * ang v * (ω x * ∫ w, ang w * |g s (x, w)|) + C * (ω x * (Y / ω x)) / ang v := by ring
        _ ≤ _ := by rw [h9]; simp only [pathN]; linarith
  filter_upwards [hL.bG s hs, ae_of_slices hgood, hqb, hgb] with z h1 h2 h3 h4
  obtain ⟨h5, h6, h7⟩ := h2 z.2 h1
  have hz := ang_pos z.2
  have hzp : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg hz.le _
  have hω := (hL.pω z.1).1
  refine ⟨h5, h6.trans (mul_le_mul_of_nonneg_right (by linarith) hz.le), ?_⟩
  have e1 : pathR G g q (s, z) + pathN G (s, z) * g s z =
      (2 * Qbilin (fun w => G s (z.1, w)) (fun w => g s (z.1, w)) z.2 + pathN G (s, (z.1, z.2)) * g s (z.1, z.2))
        + q s z := by
    simp only [pathR]; ring
  rw [e1]
  have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le
    (2 * Qbilin (fun w => G s (z.1, w)) (fun w => g s (z.1, w)) z.2 + pathN G (s, (z.1, z.2)) * g s (z.1, z.2))
    (q s z)) hzp) hω.le
  have hn0 : 0 ≤ n := by
    obtain ⟨x, hx⟩ := (hn : ∀ᵐ x : ℝ, _).exists
    exact (mul_nonneg (hL.pω x).1.le (integral_nonneg fun w =>
      mul_nonneg (ang_pos w).le (abs_nonneg _))).trans hx
  refine h8.trans ?_
  rw [mul_add, mul_add]
  have h9 : D * ang z.2 ≤ C * ang z.2 * D := by
    have := mul_le_mul_of_nonneg_right hC (mul_nonneg hD hz.le)
    linarith
  have h10 : 0 ≤ 2 * (W * I1) * (ang z.2 * (n + D) + Y) :=
    mul_nonneg hWI (add_nonneg (mul_nonneg hz.le (add_nonneg hn0 hD)) hY.le)
  have e2 : (z.1, z.2) = z := rfl
  rw [e2] at h7
  rw [e2]
  nlinarith

private lemma weight_path {ℓ₀ : ℝ} (hℓ : 0 < ℓ₀) {ω : ℝ → ℝ}
    (h2 : ∀ x x', ω x ≤ ω x' * Real.exp (|x - x'| / ℓ₀)) (x c a : ℝ) {r s : ℝ} (hrs : r ≤ s) :
    ω (x + (s - a) * c) ≤ ω (x + (r - a) * c) * Real.exp (|c| / ℓ₀ * (s - r)) := by
  have h := h2 (x + (s - a) * c) (x + (r - a) * c)
  have e : |x + (s - a) * c - (x + (r - a) * c)| / ℓ₀ = |c| / ℓ₀ * (s - r) := by
    rw [show x + (s - a) * c - (x + (r - a) * c) = c * (s - r) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hrs)]
    ring
  rwa [e] at h

/-- The equation between two times. -/
private lemma sol_between {a b s₀ e : ℝ} {G g q : ℝ → Phase → ℝ} (h : SolvesLinear a b G g q)
    (h0 : a ≤ s₀) (h1 : s₀ ≤ e) (h2 : e ≤ b) :
    ∀ᵐ z : Phase, IntervalIntegrable (fun r => pathR G g q (r, shiftP (r - a) z)) volume s₀ e ∧
      ∀ s ∈ Icc s₀ e, g s (shiftP (s - a) z) =
        g s₀ (shiftP (s₀ - a) z) + ∫ r in s₀..s, pathR G g q (r, shiftP (r - a) z) := by
  filter_upwards [h] with z hz
  have ha := hz s₀ ⟨h0, h1.trans h2⟩
  have key : ∀ s ∈ Icc s₀ e,
      IntervalIntegrable (fun r => pathR G g q (r, shiftP (r - a) z)) volume s₀ s ∧
      g s (shiftP (s - a) z) =
        g s₀ (shiftP (s₀ - a) z) + ∫ r in s₀..s, pathR G g q (r, shiftP (r - a) z) := by
    intro s hs
    have hb := hz s ⟨h0.trans hs.1, hs.2.trans h2⟩
    have hi : IntervalIntegrable (fun r => pathR G g q (r, shiftP (r - a) z)) volume s₀ s :=
      ha.1.symm.trans hb.1
    refine ⟨hi, ?_⟩
    have h3 : (∫ r in a..s₀, pathR G g q (r, shiftP (r - a) z)) +
        ∫ r in s₀..s, pathR G g q (r, shiftP (r - a) z) = ∫ r in a..s, pathR G g q (r, shiftP (r - a) z) :=
      intervalIntegral.integral_add_adjacent_intervals ha.1 hi
    have h4 : g s (shiftP (s - a) z) = g a z + ∫ r in a..s, pathR G g q (r, shiftP (r - a) z) := hb.2
    have h5 : g s₀ (shiftP (s₀ - a) z) = g a z + ∫ r in a..s₀, pathR G g q (r, shiftP (r - a) z) := ha.2
    rw [h4, h5, ← h3, add_assoc]
  exact ⟨(key e ⟨h1, le_rfl⟩).1, fun s hs => (key s hs).2⟩

set_option maxHeartbeats 2000000 in
/-- One window: from a bound `Y` to a smaller bound. -/
private lemma lin_window (H : CitedInputs) {p W ν : ℝ} (hp : 6 < p) (hW : 0 < W) (hν : 0 < ν) :
    ∃ ℓ₀ ≥ (1 : ℝ), ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ K ≥ (1 : ℝ),
      ∀ (a b : ℝ) (G g q : ℝ → Phase → ℝ) (ω : ℝ → ℝ), LinHyp p W ν ℓ₀ a b G g q ω →
        ∀ s₀ e : ℝ, a ≤ s₀ → s₀ ≤ e → e ≤ b → e ≤ s₀ + τ → ∀ A D : ℝ, 0 ≤ A → 0 ≤ D →
          (∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s₀ z|) ≤ A) →
          (∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |q s z|) ≤ D * ang z.2) →
          ∀ Y > 0, (∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s z|) ≤ Y) →
            ∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s z|) ≤ θ * Y + K * (A + D) := by
  obtain ⟨η, hη, C, hC, hslice⟩ := slice_est H (ν := ν) hp hW
  have hη0 := hη.1
  have hC0 : 0 < C := by linarith
  set I2 := ∫ w : Vec3, ang w ^ (-(p - 2)) with hI2
  have hI2n : 0 ≤ I2 := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  let K1 := 2 * C / ν
  have hK1 : 0 < K1 := by positivity
  let B := max 1 (4 * K1 * I2 / η)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := by linarith
  have hB2 : K1 * I2 ≤ η / 4 * B := by
    have h1 : 4 * K1 * I2 / η ≤ B := le_max_right _ _
    rw [div_le_iff₀ hη0] at h1; linarith
  let C5 := C * (3 + I2)
  have hC5 : 0 < C5 := by positivity
  let Z := C + K1 * I2 * Real.exp B * C5 * B
  have hZ : 0 < Z := by positivity
  let τ := min 1 (η / (4 * Z))
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτZ : τ * Z ≤ η / 4 := by
    have h1 : τ ≤ η / (4 * Z) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  let ℓ₀ := max 1 (1 / (η * ν))
  have hℓ1 : 1 ≤ ℓ₀ := le_max_left _ _
  have hℓ0 : 0 < ℓ₀ := by linarith
  have hℓ2 : 1 ≤ η * ν * ℓ₀ := by
    have h1 : 1 / (η * ν) ≤ ℓ₀ := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  let K := 1 + K1 + K1 * I2 * Real.exp B * (1 + C5 * B)
  have hK : 1 ≤ K := by
    have : 0 ≤ K1 + K1 * I2 * Real.exp B * (1 + C5 * B) := by positivity
    simp only [K]; linarith
  refine ⟨ℓ₀, hℓ1, τ, ⟨hτ0, hτ1⟩, 1 - η / 2, ⟨by linarith [hη.2], by linarith⟩, K, hK, ?_⟩
  intro a b G g q ω hL s₀ e h0 h1 h2 h3 A D hA hD hgA hqD Y hY hgY s₁ hs₁
  have hωm := omega_meas hL.pω hL.lω
  have hsub : ∀ s ∈ Icc s₀ e, s ∈ Icc a b := fun s hs => ⟨h0.trans hs.1, hs.2.trans h2⟩
  have hwt : ∀ (z : Phase) {r s : ℝ}, r ≤ s →
      ω (shiftP (s - a) z).1 ≤ ω (shiftP (r - a) z).1 * Real.exp (|z.2 0| / ℓ₀ * (s - r)) :=
    fun z r s hrs => weight_path hℓ0 hL.lω z.1 (z.2 0) a hrs
  have hv0 : ∀ v : Vec3, |v 0| ≤ ang v := fun v => (PiLp.norm_apply_le v 0).trans (norm_le_ang v)
  have hmN := pathN_meas hL.mG
  have hmR := pathR_meas hL.mG hL.mg hL.mq
  have hmg : Measurable fun p : ℝ × Phase => g p.1 p.2 := hL.mg
  have ham := linS_measurable_ang
  -- the estimate with the crude bound for the moment
  have hmom0 : ∀ s ∈ Icc s₀ e, MomBound ω g s (Y * I2) := by
    intro s hs
    refine mom_of_bound hp hL.pω hL.mg ?_
    filter_upwards [hgY s hs] with z hz
    exact hz.trans (le_mul_of_one_le_right hY.le (one_le_ang _))
  have hcrude : ∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase,
      ω z.1 * (ang z.2 ^ p * |g s z|) ≤ Real.exp (ang z.2) * (A + τ * (C5 * ang z.2 * (Y + D))) := by
    have hR : ∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase,
        ω z.1 * (ang z.2 ^ p * |pathR G g q (s, z)|) ≤ C5 * ang z.2 * (Y + D) := by
      intro s hs
      filter_upwards [hslice ℓ₀ a b G g q ω hL s (hsub s hs) Y (Y * I2) D hY hD (hgY s hs) (hmom0 s hs)
        (hqD s hs), hgY s hs] with z ⟨h4, h5, h6⟩ h7
      have hz := ang_pos z.2
      have hz1 := one_le_ang z.2
      have hzp : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg hz.le _
      have hω := (hL.pω z.1).1
      set N := pathN G (s, z)
      set R := pathR G g q (s, z)
      have hN : 0 ≤ N := (mul_nonneg hν.le hz.le).trans h4
      have h8 : |R| ≤ |R + N * g s z| + N * |g s z| := by
        have := abs_sub (R + N * g s z) (N * g s z)
        rwa [add_sub_cancel_right, abs_mul N, abs_of_nonneg hN] at this
      have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hzp) hω.le
      have h10 : N * (ω z.1 * (ang z.2 ^ p * |g s z|)) ≤ C * ang z.2 * Y :=
        mul_le_mul h5 h7 (mul_nonneg hω.le (mul_nonneg hzp (abs_nonneg _))) (by positivity)
      have h11 : (1 - 2 * η) * N * Y ≤ C * ang z.2 * Y := by
        refine mul_le_mul_of_nonneg_right ?_ hY.le
        have : 0 ≤ η * N := mul_nonneg hη0.le hN
        linarith
      have h12 : C * Y ≤ C * ang z.2 * Y := by
        have := mul_le_mul_of_nonneg_left hz1 (mul_nonneg hC0.le hY.le)
        linarith
      have h13 : 0 ≤ C * ang z.2 * D * (2 + I2) := by positivity
      simp only [C5]
      nlinarith
    intro s hs
    have hP : MeasurableSet {u : ℝ × Phase | ω u.2.1 * (ang u.2.2 ^ p * |pathR G g q u|) ≤
        C5 * ang u.2.2 * (Y + D)} := by
      refine measurableSet_le ?_ ?_
      · exact (hωm.comp measurable_snd.fst).mul (((ham.comp measurable_snd.snd).pow_const p).mul hmR.norm)
      · exact ((ham.comp measurable_snd.snd).const_mul C5).mul_const (Y + D)
    refine ae_unshift (r := s - a) ?_
    filter_upwards [sol_between hL.sol h0 h1 h2, ae_path (a := a) hP hR, ae_shift hgA (s₀ - a)]
      with z ⟨hzi, hzs⟩ hzR hzA
    have hz := ang_pos z.2
    have hz1 := one_le_ang z.2
    have hzp : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg hz.le _
    let c := ω (shiftP (s - a) z).1 * ang z.2 ^ p
    have hc : 0 ≤ c := mul_nonneg (hL.pω _).1.le hzp
    have hi' : IntervalIntegrable (fun r => pathR G g q (r, shiftP (r - a) z)) volume s₀ s :=
      hzi.mono_set (by rw [uIcc_of_le h1, uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
    have hκ : ∀ r ∈ Icc s₀ s, |z.2 0| / ℓ₀ * (s - r) ≤ ang z.2 := by
      intro r hr
      have e1 : |z.2 0| / ℓ₀ ≤ ang z.2 := (div_le_self (abs_nonneg _) hℓ1).trans (hv0 _)
      have e2 : s - r ≤ 1 := by linarith [hr.1, hs.2]
      calc _ ≤ ang z.2 * 1 := mul_le_mul e1 e2 (by linarith [hr.2]) hz.le
        _ = _ := mul_one _
    have hcr : ∀ r ∈ Icc s₀ s, c ≤ Real.exp (ang z.2) * (ω (shiftP (r - a) z).1 * ang z.2 ^ p) := by
      intro r hr
      have e1 := hwt z hr.2
      have e2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hκ r hr)) (hL.pω (shiftP (r - a) z).1).1.le
      have e3 := mul_le_mul_of_nonneg_right (e1.trans e2) hzp
      simp only [c]; linarith
    have hE := Real.exp_pos (ang z.2)
    have hmain := linS_scalar_abs (y := fun r => c * g r (shiftP (r - a) z))
      (D := fun r => c * pathR G g q (r, shiftP (r - a) z)) (k := fun _ => 0) (L := 0)
      (h := Real.exp (ang z.2) * (C5 * ang z.2 * (Y + D))) hs.1 (by positivity) (hi'.const_mul c)
      (fun r hr => by
        rw [intervalIntegral.integral_const_mul, ← mul_add, hzs r ⟨hr.1, hr.2.trans hs.2⟩])
      (by
        have h4 : ∀ᵐ r ∂volume.restrict (Ioc s₀ s), ω (shiftP (r - a) z).1 *
            (ang z.2 ^ p * |pathR G g q (r, shiftP (r - a) z)|) ≤ C5 * ang z.2 * (Y + D) :=
          ae_mono (Measure.restrict_mono
            (show Ioc s₀ s ⊆ Icc s₀ e from fun r hr => ⟨hr.1.le, hr.2.trans hs.2⟩) le_rfl) hzR
        filter_upwards [h4, ae_restrict_mem measurableSet_Ioc] with r hr hr'
        refine ⟨le_rfl, ?_⟩
        rw [zero_mul, zero_mul, add_zero, zero_add, abs_mul, abs_of_nonneg hc]
        calc _ ≤ (Real.exp (ang z.2) * (ω (shiftP (r - a) z).1 * ang z.2 ^ p)) *
              |pathR G g q (r, shiftP (r - a) z)| :=
              mul_le_mul_of_nonneg_right (hcr r ⟨hr'.1.le, hr'.2⟩) (abs_nonneg _)
          _ = Real.exp (ang z.2) * (ω (shiftP (r - a) z).1 *
              (ang z.2 ^ p * |pathR G g q (r, shiftP (r - a) z)|)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hr hE.le)
    have h5 : |c * g s₀ (shiftP (s₀ - a) z)| ≤ Real.exp (ang z.2) * A := by
      rw [abs_mul, abs_of_nonneg hc]
      calc _ ≤ (Real.exp (ang z.2) * (ω (shiftP (s₀ - a) z).1 * ang z.2 ^ p)) *
            |g s₀ (shiftP (s₀ - a) z)| :=
            mul_le_mul_of_nonneg_right (hcr s₀ ⟨le_rfl, hs.1⟩) (abs_nonneg _)
        _ = Real.exp (ang z.2) * (ω (shiftP (s₀ - a) z).1 *
            (ang z.2 ^ p * |g s₀ (shiftP (s₀ - a) z)|)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hzA hE.le
    have h6 : max |c * g s₀ (shiftP (s₀ - a) z)| 0 ≤ Real.exp (ang z.2) * A :=
      max_le h5 (by positivity)
    have h7 : Real.exp (ang z.2) * (C5 * ang z.2 * (Y + D)) * (s - s₀) ≤
        Real.exp (ang z.2) * (C5 * ang z.2 * (Y + D)) * τ :=
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
    have h8 : ω (shiftP (s - a) z).1 * (ang (shiftP (s - a) z).2 ^ p * |g s (shiftP (s - a) z)|) =
        |c * g s (shiftP (s - a) z)| := by
      rw [abs_mul, abs_of_nonneg hc]; simp only [c, shiftP]; ring
    rw [h8]
    change _ ≤ Real.exp (ang z.2) * (A + τ * (C5 * ang z.2 * (Y + D)))
    calc _ ≤ _ := hmain
      _ ≤ Real.exp (ang z.2) * A + Real.exp (ang z.2) * (C5 * ang z.2 * (Y + D)) * τ := add_le_add h6 h7
      _ = _ := by ring
  -- the better bound for the moment
  let M := Real.exp B * (A + τ * (C5 * B * (Y + D))) + Y / B
  have hM : 0 ≤ M := by positivity
  have hmom : ∀ s ∈ Icc s₀ e, MomBound ω g s (M * I2) := by
    intro s hs
    refine mom_of_bound hp hL.pω hL.mg ?_
    filter_upwards [hgY s hs, hcrude s hs] with z hz1 hz2
    have hz := ang_pos z.2
    rcases le_total (ang z.2) B with hzB | hzB
    · have h4 : Real.exp (ang z.2) * (A + τ * (C5 * ang z.2 * (Y + D))) ≤
          Real.exp B * (A + τ * (C5 * B * (Y + D))) := by gcongr
      have h5 : 0 ≤ Y / B := by positivity
      have h6 : M ≤ M * ang z.2 := le_mul_of_one_le_right hM (one_le_ang _)
      simp only [M] at h6 ⊢; linarith
    · have h4 : Y ≤ Y / B * ang z.2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hB0]; exact mul_le_mul_of_nonneg_left hzB hY.le
      have h5 : 0 ≤ Real.exp B * (A + τ * (C5 * B * (Y + D))) * ang z.2 := by positivity
      simp only [M]; linarith
  -- the final estimate along the paths
  let n := M * I2
  have hn : 0 ≤ n := by positivity
  have hP : MeasurableSet {u : ℝ × Phase | ν * ang u.2.2 ≤ pathN G u ∧
      ω u.2.1 * (ang u.2.2 ^ p * |pathR G g q u + pathN G u * g u.1 u.2|) ≤
        (1 - 2 * η) * pathN G u * Y + C * ang u.2.2 * (n + D) + C * Y} := by
    have ha2 : Measurable fun u : ℝ × Phase => ang u.2.2 := ham.comp measurable_snd.snd
    have hsum : Measurable fun u : ℝ × Phase => |pathR G g q u + pathN G u * g u.1 u.2| :=
      (hmR.add (hmN.mul hmg)).norm
    have h4 : Measurable fun u : ℝ × Phase =>
        ω u.2.1 * (ang u.2.2 ^ p * |pathR G g q u + pathN G u * g u.1 u.2|) :=
      (hωm.comp measurable_snd.fst).mul ((ha2.pow_const p).mul hsum)
    have h5 : Measurable fun u : ℝ × Phase =>
        (1 - 2 * η) * pathN G u * Y + C * ang u.2.2 * (n + D) + C * Y :=
      (((hmN.const_mul _).mul_const Y).add ((ha2.const_mul C).mul_const (n + D))).add_const _
    exact (measurableSet_le (ha2.const_mul ν) hmN).inter (measurableSet_le h4 h5)
  have hest : ∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase, ν * ang z.2 ≤ pathN G (s, z) ∧
      ω z.1 * (ang z.2 ^ p * |pathR G g q (s, z) + pathN G (s, z) * g s z|) ≤
        (1 - 2 * η) * pathN G (s, z) * Y + C * ang z.2 * (n + D) + C * Y := by
    intro s hs
    filter_upwards [hslice ℓ₀ a b G g q ω hL s (hsub s hs) Y n D hY hD (hgY s hs) (hmom s hs)
        (hqD s hs)] with z ⟨h4, _, h6⟩
    exact ⟨h4, h6⟩
  refine ae_unshift (r := s₁ - a) ?_
  filter_upwards [sol_between hL.sol h0 h1 h2, ae_path (a := a) hP hest, ae_shift hgA (s₀ - a)]
    with z ⟨hzi, hzs⟩ hzR hzA
  have hz := ang_pos z.2
  have hzp : 0 ≤ ang z.2 ^ p := Real.rpow_nonneg hz.le _
  let E := C * (n + D) / ν
  have hE : 0 ≤ E := by positivity
  have hmain := path_scalar (y := fun r => g r (shiftP (r - a) z))
    (D := fun r => pathR G g q (r, shiftP (r - a) z)) (N := fun r => pathN G (r, shiftP (r - a) z))
    (o := fun r => ω (shiftP (r - a) z).1) (κ := |z.2 0| / ℓ₀) (P := ang z.2 ^ p) (η := η) (Y := Y)
    (E := E) (h := C * Y) hs₁.1 (by positivity) hzp hη0 hη.2 hY.le hE (by positivity)
    (hzi.mono_set (by rw [uIcc_of_le h1, uIcc_of_le hs₁.1]; exact Icc_subset_Icc_right hs₁.2))
    (fun s hs => hzs s ⟨hs.1, hs.2.trans hs₁.2⟩) (fun s => (hL.pω _).1) (fun r hr => hwt z hr)
    (by
      have h4 := ae_mono (Measure.restrict_mono
        (show Ioc s₀ s₁ ⊆ Icc s₀ e from fun r hr => ⟨hr.1.le, hr.2.trans hs₁.2⟩) le_rfl) hzR
      filter_upwards [h4] with r hr
      obtain ⟨h5, h6⟩ := hr
      change ν * ang z.2 ≤ _ at h5
      constructor
      · rw [div_le_iff₀ hℓ0]
        have h7 := hv0 z.2
        have h8 : ν * ang z.2 * (η * ℓ₀) ≤ pathN G (r, shiftP (r - a) z) * (η * ℓ₀) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
        nlinarith
      · refine h6.trans ?_
        have h7 : C * ang z.2 * (n + D) ≤ pathN G (r, shiftP (r - a) z) * E := by
          have h8 := mul_le_mul_of_nonneg_right h5 hE
          have h9 : ν * ang z.2 * E = C * ang z.2 * (n + D) := by simp only [E]; field_simp
          linarith
        change _ + C * ang z.2 * (n + D) + _ ≤ _
        linarith)
  change ω (shiftP (s₁ - a) z).1 * (ang z.2 ^ p * |g s₁ (shiftP (s₁ - a) z)|) ≤ _
  refine hmain.trans ?_
  have h4 : ω (shiftP (s₀ - a) z).1 * (ang z.2 ^ p * |g s₀ (shiftP (s₀ - a) z)|) ≤ A := hzA
  have h5 : 0 ≤ (1 - η) * Y + 2 * E := by
    have : 0 ≤ (1 - η) * Y := mul_nonneg (by linarith [hη.2]) hY.le
    linarith
  have h6 : max (ω (shiftP (s₀ - a) z).1 * (ang z.2 ^ p * |g s₀ (shiftP (s₀ - a) z)|))
      ((1 - η) * Y + 2 * E) ≤ A + ((1 - η) * Y + 2 * E) := max_le (by linarith) (by linarith)
  have h7 : C * Y * (s₁ - s₀) ≤ C * Y * τ := mul_le_mul_of_nonneg_left (by linarith [hs₁.2]) (by positivity)
  have h8 : 2 * E = K1 * n + K1 * D := by simp only [E, K1]; field_simp
  have h9 : K1 * n = K1 * I2 * Real.exp B * A + τ * (K1 * I2 * Real.exp B * C5 * B) * Y +
      τ * (K1 * I2 * Real.exp B * C5 * B) * D + K1 * I2 / B * Y := by
    simp only [n, M]; ring
  have h10 : K1 * I2 / B * Y ≤ η / 4 * Y :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hB0).mpr hB2) hY.le
  have h11 : τ * (K1 * I2 * Real.exp B * C5 * B) * Y + C * Y * τ ≤ η / 4 * Y := by
    have := mul_le_mul_of_nonneg_right hτZ hY.le
    simp only [Z] at this; linarith
  have h12 : τ * (K1 * I2 * Real.exp B * C5 * B) * D ≤ (K1 * I2 * Real.exp B * C5 * B) * D :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hτ1) hD
  have h13 : K * (A + D) = A + K1 * I2 * Real.exp B * A + K1 * D + (K1 * I2 * Real.exp B * C5 * B) * D +
      (D + K1 * A + K1 * I2 * Real.exp B * D + (K1 * I2 * Real.exp B * C5 * B) * A) := by
    simp only [K]; ring
  have h14 : 0 ≤ D + K1 * A + K1 * I2 * Real.exp B * D + (K1 * I2 * Real.exp B * C5 * B) * A := by positivity
  linarith

private lemma lin_window_closed (H : CitedInputs) {p W ν : ℝ} (hp : 6 < p) (hW : 0 < W) (hν : 0 < ν) :
    ∃ ℓ₀ ≥ (1 : ℝ), ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ K ≥ (1 : ℝ),
      ∀ (a b : ℝ) (G g q : ℝ → Phase → ℝ) (ω : ℝ → ℝ), LinHyp p W ν ℓ₀ a b G g q ω →
        (∃ M : ℝ, ∀ s ∈ Icc a b, ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s z|) ≤ M) →
        ∀ s₀ e : ℝ, a ≤ s₀ → s₀ ≤ e → e ≤ b → e ≤ s₀ + τ → ∀ A D : ℝ, 0 ≤ A → 0 ≤ D →
          (∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s₀ z|) ≤ A) →
          (∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |q s z|) ≤ D * ang z.2) →
            ∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s z|) ≤ K * (A + D) := by
  obtain ⟨ℓ₀, hℓ, τ, hτ, θ, hθ, K, hK, hw⟩ := lin_window H hp hW hν
  have h1θ : 0 < 1 - θ := by linarith [hθ.2]
  refine ⟨ℓ₀, hℓ, τ, hτ, K / (1 - θ), ?_, ?_⟩
  · rw [ge_iff_le, le_div_iff₀ h1θ]; linarith [hθ.1]
  intro a b G g q ω hL ⟨M, hM⟩ s₀ e h0 h1 h2 h3 A D hA hD hgA hqD s hs
  let M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let Yn : ℕ → ℝ := fun n => θ ^ n * M' + K / (1 - θ) * (A + D)
  have hc : 0 ≤ K / (1 - θ) * (A + D) := by positivity
  have hYn : ∀ n, 0 < Yn n := fun n => add_pos_of_pos_of_nonneg (mul_pos (pow_pos hθ.1 n) hM') hc
  have hstep : ∀ n, ∀ s ∈ Icc s₀ e, ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s z|) ≤ Yn n := by
    intro n
    induction n with
    | zero =>
      intro s hs
      filter_upwards [hM s ⟨h0.trans hs.1, hs.2.trans h2⟩] with z hz
      have h4 : M ≤ M' := le_max_left _ _
      simp only [Yn, pow_zero, one_mul]; linarith
    | succ n ih =>
      intro s hs
      filter_upwards [hw a b G g q ω hL s₀ e h0 h1 h2 h3 A D hA hD hgA hqD (Yn n) (hYn n) ih s hs] with z hz
      refine hz.trans (le_of_eq ?_)
      simp only [Yn, pow_succ]
      field_simp
      ring
  filter_upwards [ae_all_iff.mpr fun n => hstep n s hs] with z hz
  have hlim : Tendsto Yn atTop (𝓝 (0 * M' + K / (1 - θ) * (A + D))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).mul_const M').add_const _
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto' hlim hz

/-- **Lemma 5.8:** on a bounded time interval the linearized equation is stable, also in a norm with a weight `ω(x)`. -/
theorem linear_stability {p W ν : ℝ} (hp : 6 < p) (hW : 0 < W) (hν : 0 < ν) (H : CitedInputs) :
    ∃ ℓ₀ ≥ (1 : ℝ), ∃ CS ≥ (1 : ℝ), ∀ (a b : ℝ) (G g q : ℝ → Phase → ℝ) (ω : ℝ → ℝ), a ≤ b →
      Measurable (Function.uncurry G) → Measurable (Function.uncurry g) → Measurable (Function.uncurry q) →
      (∀ t z, 0 ≤ G t z) → (∀ t ∈ Icc a b, phaseNorm p (G t) ≤ ENNReal.ofReal W) →
      (∀ t ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => G t (x, w)) v) →
      (∀ x, 0 < ω x ∧ ω x ≤ 1) → (∀ x x', ω x ≤ ω x' * Real.exp (|x - x'| / ℓ₀)) →
      (∃ M : ℝ, ∀ t ∈ Icc a b, phaseNorm p (g t) ≤ ENNReal.ofReal M) → SolvesLinear a b G g q →
        ∀ t ∈ Icc a b, ∀ A D : ℝ, 0 ≤ A → 0 ≤ D →
          phaseNorm p (fun z => ω z.1 * g a z) ≤ ENNReal.ofReal A →
          (∀ s ∈ Icc a t, phaseNorm p (fun z => ω z.1 * (ang z.2)⁻¹ * q s z) ≤ ENNReal.ofReal D) →
            phaseNorm p (fun z => ω z.1 * g t z) ≤ ENNReal.ofReal (CS * Real.exp (CS * (t - a)) * (A + D)) := by
  obtain ⟨ℓ₀, hℓ, τ, hτ, K, hK, hwin⟩ := lin_window_closed H hp hW hν
  have hK2 : 1 ≤ 2 * K := by linarith
  have hlogK : 0 ≤ Real.log (2 * K) := Real.log_nonneg hK2
  let CS := 2 * K + Real.log (2 * K) / τ
  have hCS1 : 2 * K ≤ CS := le_add_of_nonneg_right (div_nonneg hlogK hτ.1.le)
  have hCS2 : Real.log (2 * K) / τ ≤ CS := le_add_of_nonneg_left (by linarith)
  refine ⟨ℓ₀, hℓ, CS, by linarith, ?_⟩
  intro a b G g q ω hab hG hg hq hGn hGb hGl hω1 hω2 ⟨M, hM⟩ hsol t ht A D hA hD hgA hqD
  have hω0 : ∀ x, |ω x| = ω x := fun x => abs_of_pos (hω1 x).1
  have hL : LinHyp p W ν ℓ₀ a t G g q ω := by
    refine ⟨hG, hg, hq, hGn, ?_, fun s hs => hGl s ⟨hs.1, hs.2.trans ht.2⟩, hω1, hω2, ?_⟩
    · intro s hs
      filter_upwards [(phaseNorm_iff hW.le _).mp (hGb s ⟨hs.1, hs.2.trans ht.2⟩)] with z hz
      rw [abs_of_nonneg (hGn s z)] at hz
      exact unweight hz
    · filter_upwards [hsol] with z hz s hs
      exact hz s ⟨hs.1, hs.2.trans ht.2⟩
  have hMb : ∃ M : ℝ, ∀ s ∈ Icc a t, ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s z|) ≤ M := by
    refine ⟨max M 0, fun s hs => ?_⟩
    have h1 : phaseNorm p (g s) ≤ ENNReal.ofReal (max M 0) :=
      (hM s ⟨hs.1, hs.2.trans ht.2⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    filter_upwards [(phaseNorm_iff (le_max_right _ _) _).mp h1] with z hz
    exact (mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (ang_pos _).le _) (abs_nonneg _))
      (hω1 z.1).2).trans hz
  have hgA' : ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g a z|) ≤ A := by
    filter_upwards [(phaseNorm_iff hA _).mp hgA] with z hz
    rw [abs_mul, hω0] at hz; linarith
  have hqD' : ∀ s ∈ Icc a t, ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |q s z|) ≤ D * ang z.2 := by
    intro s hs
    filter_upwards [(phaseNorm_iff hD _).mp (hqD s hs)] with z hz
    have hz' := ang_pos z.2
    rw [abs_mul, abs_mul, hω0, abs_of_pos (inv_pos.mpr hz')] at hz
    have h1 := mul_le_mul_of_nonneg_right hz hz'.le
    calc _ = ang z.2 ^ p * (ω z.1 * (ang z.2)⁻¹ * |q s z|) * ang z.2 := by field_simp
      _ ≤ _ := h1
  have hiter : ∀ k : ℕ, ∀ s ∈ Icc a t, s ≤ a + k * τ →
      ∀ᵐ z : Phase, ω z.1 * (ang z.2 ^ p * |g s z|) ≤ (2 * K) ^ k * (A + D) := by
    intro k
    induction k with
    | zero =>
      intro s hs hsk
      have : s = a := le_antisymm (by simpa using hsk) hs.1
      subst this
      filter_upwards [hgA'] with z hz
      simp only [pow_zero, one_mul]; linarith
    | succ k ih =>
      intro s hs hsk
      let s₀ := max a (s - τ)
      have h1 : a ≤ s₀ := le_max_left _ _
      have h2 : s₀ ≤ s := max_le hs.1 (by linarith [hτ.1])
      have h3 : s ≤ s₀ + τ := by have := le_max_right a (s - τ); simp only [s₀]; linarith
      have hk0 : 0 ≤ (k : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ.1.le
      have h4 : s₀ ≤ a + k * τ := by
        refine max_le (by linarith) ?_
        push_cast at hsk; linarith
      have h5 : 0 ≤ (2 * K) ^ k * (A + D) := by positivity
      have h6 := hwin a t G g q ω hL hMb s₀ s h1 h2 hs.2 h3 _ D h5 hD
        (ih s₀ ⟨h1, h2.trans hs.2⟩ h4) (fun r hr => hqD' r ⟨h1.trans hr.1, hr.2.trans hs.2⟩) s ⟨h2, le_rfl⟩
      filter_upwards [h6] with z hz
      refine hz.trans ?_
      have h7 : 1 ≤ (2 * K) ^ k := one_le_pow₀ hK2
      have h8 : D ≤ (2 * K) ^ k * (A + D) := by nlinarith
      rw [pow_succ]
      nlinarith
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, t ≤ a + N * τ ∧ (N : ℝ) ≤ (t - a) / τ + 1 := by
    refine ⟨⌈(t - a) / τ⌉₊, ?_, (Nat.ceil_lt_add_one (div_nonneg (by linarith [ht.1]) hτ.1.le)).le⟩
    have h1 := Nat.le_ceil ((t - a) / τ)
    rw [div_le_iff₀ hτ.1] at h1; linarith
  have hfin := hiter N t ⟨ht.1, le_rfl⟩ hN1
  have hpow : (2 * K) ^ N ≤ CS * Real.exp (CS * (t - a)) := by
    have h1 : (2 * K) ^ N = Real.exp (Real.log (2 * K) * N) := by
      rw [mul_comm (Real.log (2 * K)), Real.exp_nat_mul, Real.exp_log (by linarith)]
    have h2 : Real.log (2 * K) * N ≤ Real.log (2 * K) + CS * (t - a) := by
      calc _ ≤ Real.log (2 * K) * ((t - a) / τ + 1) := mul_le_mul_of_nonneg_left hN2 hlogK
        _ = Real.log (2 * K) + Real.log (2 * K) / τ * (t - a) := by ring
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hCS2 (sub_nonneg.mpr ht.1)
          linarith
    calc (2 * K) ^ N ≤ Real.exp (Real.log (2 * K) + CS * (t - a)) := by
          rw [h1]; exact Real.exp_le_exp.mpr h2
      _ = (2 * K) * Real.exp (CS * (t - a)) := by rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCS1 (Real.exp_pos _).le
  have hCS0 : 0 ≤ CS * Real.exp (CS * (t - a)) * (A + D) := by
    have : 0 ≤ CS := by linarith
    positivity
  refine (phaseNorm_iff hCS0 _).mpr ?_
  filter_upwards [hfin] with z hz
  rw [abs_mul, hω0]
  calc _ = ω z.1 * (ang z.2 ^ p * |g t z|) := by ring
    _ ≤ (2 * K) ^ N * (A + D) := hz
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (add_nonneg hA hD)

end GasFollowsEuler
