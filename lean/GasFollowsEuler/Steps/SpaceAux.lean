-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ConvergeAux

public import GasFollowsEuler.Steps.CenteredWave

public import Mathlib.Analysis.Calculus.FDeriv.Partial

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace GasFollowsEuler.SpaceAux

open MeasureTheory Set Filter BoltzmannRelaxation ConvergeAux

open scoped ENNReal Topology

/-! ### The position of a fluid particle of the reference -/

/-- The position `X̄(t, y)` of the particle with the mass coordinate `y` in the flow of the reference. -/
noncomputable def refPos (F : Ref) (t₀ x₀ t y : ℝ) : ℝ :=
  x₀ + (∫ s in t₀..t, F.u (max s t₀) 0) + ∫ η in (0 : ℝ)..y, F.τ t η

/-- The derivatives of the position: `∂_t X̄ = ū` and `∂_y X̄ = τ̄`. -/
theorem refPos_deriv {F : Ref} {t₀ x₀ E : ℝ} (hpt : ∀ t ≥ t₀, ∀ y, RefPoint F t y)
    (hmass : ∀ t ≥ t₀, ∀ y, deriv (fun s => F.τ s y) t = F.a t y) (hE : ∀ t ≥ t₀, ∀ y, |F.a t y| ≤ E) :
    (∀ t > t₀, ∀ y, HasDerivAt (fun s => refPos F t₀ x₀ s y) (F.u t y) t) ∧
    (∀ t ≥ t₀, ∀ y, HasDerivAt (refPos F t₀ x₀ t) (F.τ t y) y) := by
  have hτc := cont_late (fun t ht y => (hpt t ht y).sτ)
  have huc := cont_late (fun t ht y => (hpt t ht y).su)
  have hτt : ∀ t ≥ t₀, Continuous (F.τ t) := by
    intro t ht
    have h1 : Continuous (fun y : ℝ => F.τ (max t t₀) y) := hτc.comp (f := fun y : ℝ => (t, y)) (by fun_prop)
    rwa [max_eq_left ht] at h1
  have hu0 : Continuous (fun s : ℝ => F.u (max s t₀) 0) := huc.comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop)
  have hac : ∀ t ≥ t₀, Continuous (F.a t) := by
    intro t ht
    have h1 := cont_late_dirD (fun t ht y => (hpt t ht y).su)
    have h2 : Continuous (fun y : ℝ => dirD F.u (max t t₀) y 1 - dirD F.u (max t t₀) y 0) :=
      (h1.comp (f := fun y : ℝ => (t, y, (1 : ℝ))) (by fun_prop)).sub
        (h1.comp (f := fun y : ℝ => (t, y, (0 : ℝ))) (by fun_prop))
    rw [max_eq_left ht] at h2
    convert h2 using 2 with y
    rw [dirD_eq ((hpt t ht y).su.differentiableAt two_ne_zero), dirD_eq ((hpt t ht y).su.differentiableAt two_ne_zero)]
    unfold Ref.a
    ring
  have hud : ∀ t ≥ t₀, ∀ y, DifferentiableAt ℝ (F.u t) y := fun t ht y =>
    DifferentiableAt.comp y (f := fun s : ℝ => (t, s)) (g := Function.uncurry F.u)
      ((hpt t ht y).su.differentiableAt two_ne_zero) (by fun_prop)
  constructor
  · intro t ht y
    have h1 : HasDerivAt (fun s => ∫ r in t₀..s, F.u (max r t₀) 0) (F.u t 0) t := by
      have := (hu0.integral_hasStrictDerivAt t₀ t).hasDerivAt
      rwa [max_eq_left ht.le] at this
    have h2 : HasDerivAt (fun s => ∫ η in (0 : ℝ)..y, F.τ s η) (∫ η in (0 : ℝ)..y, F.a t η) t := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s η => F.τ s η)
        (F' := fun s η => F.a s η) (bound := fun _ => E) (Ioi_mem_nhds ht) ?_ ?_ ?_ ?_ ?_ ?_).2
      · filter_upwards [Ioi_mem_nhds ht] with s hs
        exact (hτt s (le_of_lt hs)).aestronglyMeasurable
      · exact (hτt t ht.le).intervalIntegrable _ _
      · exact (hac t ht.le).aestronglyMeasurable
      · exact Eventually.of_forall fun η _ s hs => hE s (le_of_lt hs) η
      · exact continuous_const.intervalIntegrable _ _
      · refine Eventually.of_forall fun η _ s hs => ?_
        have hs' : t₀ ≤ s := le_of_lt hs
        have h3 : DifferentiableAt ℝ (fun s => F.τ s η) s :=
          DifferentiableAt.comp s (f := fun s : ℝ => (s, η)) (g := Function.uncurry F.τ)
            ((hpt s hs' η).sτ.differentiableAt two_ne_zero) (by fun_prop)
        have h4 := h3.hasDerivAt
        rwa [hmass s hs' η] at h4
    have h5 : ∫ η in (0 : ℝ)..y, F.a t η = F.u t y - F.u t 0 := by
      unfold Ref.a
      exact intervalIntegral.integral_deriv_eq_sub (fun η _ => hud t ht.le η) ((hac t ht.le).intervalIntegrable _ _)
    have h6 := (h1.const_add x₀).add h2
    rw [h5] at h6
    have h7 : F.u t 0 + (F.u t y - F.u t 0) = F.u t y := by ring
    rw [h7] at h6
    exact h6
  · intro t ht y
    exact ((hτt t ht).integral_hasStrictDerivAt 0 y).hasDerivAt.const_add _

/-- The position is continuously differentiable. -/
theorem refPos_contDiffAt {F : Ref} {t₀ x₀ E : ℝ} (hpt : ∀ t ≥ t₀, ∀ y, RefPoint F t y)
    (hmass : ∀ t ≥ t₀, ∀ y, deriv (fun s => F.τ s y) t = F.a t y) (hE : ∀ t ≥ t₀, ∀ y, |F.a t y| ≤ E)
    {t : ℝ} (ht : t₀ < t) (y : ℝ) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => refPos F t₀ x₀ q.1 q.2) (t, y) ∧
      ∀ α β : ℝ, fderiv ℝ (fun q : ℝ × ℝ => refPos F t₀ x₀ q.1 q.2) (t, y) (α, β) = α * F.u t y + β * F.τ t y := by
  obtain ⟨hd1, hd2⟩ := refPos_deriv (x₀ := x₀) hpt hmass hE
  let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q =>
    F.u q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + F.τ q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hopen : IsOpen (Ioi t₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hcu : ∀ q ∈ Ioi t₀ ×ˢ (univ : Set ℝ), ContinuousAt (fun q : ℝ × ℝ => F.u q.1 q.2) q := fun q hq =>
    (hpt q.1 (le_of_lt hq.1) q.2).su.continuousAt
  have hcτ : ∀ q ∈ Ioi t₀ ×ˢ (univ : Set ℝ), ContinuousAt (fun q : ℝ × ℝ => F.τ q.1 q.2) q := fun q hq =>
    (hpt q.1 (le_of_lt hq.1) q.2).sτ.continuousAt
  have hder : ∀ q ∈ Ioi t₀ ×ˢ (univ : Set ℝ),
      HasFDerivAt (fun q : ℝ × ℝ => refPos F t₀ x₀ q.1 q.2) (f' q) q := by
    intro q hq
    have h1 := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := q) (f := refPos F t₀ x₀)
      (f₁ := fun s y => ContinuousLinearMap.toSpanSingleton ℝ (F.u s y))
      (f₂ := fun s y => ContinuousLinearMap.toSpanSingleton ℝ (F.τ s y))
      (by
        filter_upwards [hopen.mem_nhds hq] with v hv
        exact (hd1 v.1 hv.1 v.2).hasFDerivAt)
      (by
        filter_upwards [hopen.mem_nhds hq] with v hv
        exact (hd2 v.1 (le_of_lt hv.1) v.2).hasFDerivAt)
      (by
        have h2 : Continuous fun c : ℝ => ContinuousLinearMap.toSpanSingleton ℝ c :=
          (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
        exact h2.continuousAt.comp (hcu q hq))
      (by
        have h2 : Continuous fun c : ℝ => ContinuousLinearMap.toSpanSingleton ℝ c :=
          (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
        exact h2.continuousAt.comp (hcτ q hq))
    have h3 := h1.hasFDerivAt
    have h4 : (ContinuousLinearMap.toSpanSingleton ℝ (F.u q.1 q.2)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (F.τ q.1 q.2)) = f' q := by
      ext <;> simp [f']
    change HasFDerivAt _ ((ContinuousLinearMap.toSpanSingleton ℝ (F.u q.1 q.2)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (F.τ q.1 q.2))) q at h3
    rw [h4] at h3
    exact h3
  have hmem : (t, y) ∈ Ioi t₀ ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ _⟩
  constructor
  · rw [contDiffAt_one_iff]
    refine ⟨f', _, hopen.mem_nhds hmem, ?_, hder⟩
    intro q hq
    apply ContinuousAt.continuousWithinAt
    exact ((hcu q hq).smul continuousAt_const).add ((hcτ q hq).smul continuousAt_const)
  · intro α β
    rw [(hder _ hmem).fderiv]
    simp [f']
    ring

theorem abs_integral_le_ae {D : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (h : ∀ᵐ s : ℝ, s ∈ Ioc a b → |D s| ≤ C) :
    |∫ s in a..b, D s| ≤ C * (b - a) := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b) (f := D) (C := C)
    (by rw [uIoc_of_le hab]; exact h)
  rwa [abs_of_nonneg (sub_nonneg.2 hab)] at h1

/-- The integral of a bounded function that tends to zero grows slower than `t`. -/
theorem lin_small {D : ℝ → ℝ} {t₁ C : ℝ} (ht₁ : 0 < t₁) (hi : ∀ t ≥ t₁, IntervalIntegrable D volume t₁ t)
    (hb : ∀ᵐ s : ℝ, t₁ ≤ s → |D s| ≤ C) (hs : ∀ ε > (0 : ℝ), ∃ a ≥ t₁, ∀ᵐ s : ℝ, a ≤ s → |D s| ≤ ε) :
    ∀ ε > (0 : ℝ), ∃ a ≥ t₁, ∀ t ≥ a, |∫ s in t₁..t, D s| ≤ ε * t := by
  intro ε hε
  obtain ⟨a, ha, hae⟩ := hs (ε / 2) (by positivity)
  have ha0 : 0 < a := ht₁.trans_le ha
  let G := |C| * (a - t₁)
  have hG : 0 ≤ G := mul_nonneg (abs_nonneg _) (by linarith)
  refine ⟨max a (2 * G / ε), ha.trans (le_max_left _ _), ?_⟩
  intro t ht
  have hta : a ≤ t := (le_max_left _ _).trans ht
  have htG : 2 * G / ε ≤ t := (le_max_right _ _).trans ht
  have h1 := hi a ha
  have h2 := h1.symm.trans (hi t (ha.trans hta))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h3 : |∫ s in t₁..a, D s| ≤ |C| * (a - t₁) := by
    apply abs_integral_le_ae ha
    filter_upwards [hb] with s hs hsI
    exact (hs hsI.1.le).trans (le_abs_self C)
  have h4 : |∫ s in a..t, D s| ≤ ε / 2 * (t - a) := by
    apply abs_integral_le_ae hta
    filter_upwards [hae] with s hs hsI
    exact hs hsI.1.le
  have h5 : 2 * G ≤ t * ε := (div_le_iff₀ hε).1 htG
  refine (abs_add_le _ _).trans ?_
  have h6 : ε / 2 * (t - a) ≤ ε / 2 * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change |∫ s in t₁..a, D s| ≤ G at h3
  linarith

theorem stateDist_nonneg (S S' : State) : 0 ≤ stateDist S S' := by unfold stateDist; positivity

theorem stateDist_triangle (S S' S'' : State) : stateDist S S'' ≤ stateDist S S' + stateDist S' S'' := by
  unfold stateDist
  linarith [abs_sub_le S.ρ S'.ρ S''.ρ, abs_sub_le S.u S'.u S''.u, abs_sub_le S.θ S'.θ S''.θ]

theorem abs_inv_sub_inv_le {m x z : ℝ} (hm : 0 < m) (hx : m ≤ x) (hz : m ≤ z) : |x⁻¹ - z⁻¹| ≤ |x - z| / m ^ 2 := by
  have hx0 := hm.trans_le hx
  have hz0 := hm.trans_le hz
  rw [inv_sub_inv hx0.ne' hz0.ne', abs_div, abs_of_pos (mul_pos hx0 hz0), abs_sub_comm]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  rw [sq]
  exact mul_le_mul hx hz hm.le hx0.le

/-- The position of the reference is close to the one of the centered wave. -/
theorem refPos_near {F : Ref} {L R : State} {t₀ m K : ℝ} (ht₀ : 0 < t₀) (hm : 0 < m)
    (hpt : ∀ t ≥ t₀, ∀ y, RefPoint F t y) (hFm : ∀ t ≥ t₀, ∀ y, m ≤ (F.state t y).ρ)
    (hwm : ∀ η, m ≤ (massWave L R η).ρ) (hwc : Continuous fun η => (massWave L R η).ρ)
    (hnb : ∀ t ≥ t₀, ∀ y, stateDist (F.state t y) (massWave L R (y / t)) ≤ K)
    (hns : ∀ ε > (0 : ℝ), ∃ a ≥ t₀, ∀ t ≥ a, ∀ y, stateDist (F.state t y) (massWave L R (y / t)) ≤ ε) :
    ∀ ε > (0 : ℝ), ∃ a ≥ t₀, ∀ t ≥ a, ∀ y,
      |refPos F t₀ (t₀ * (massWave L R 0).u) t y - t * fanMap L R (y / t)| ≤ ε * (t + |y|) := by
  intro ε hε
  set u₀ := (massWave L R 0).u with hu₀
  have huc := cont_late (fun t ht y => (hpt t ht y).su)
  have hτc := cont_late (fun t ht y => (hpt t ht y).sτ)
  have hu0 : Continuous (fun s : ℝ => F.u (max s t₀) 0) := huc.comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop)
  have hudist : ∀ s ≥ t₀, |F.u (max s t₀) 0 - u₀| ≤ stateDist (F.state s 0) (massWave L R (0 / s)) := by
    intro s hs
    rw [max_eq_left hs, zero_div]
    have h1 : |(F.state s 0).u - (massWave L R 0).u| ≤ stateDist (F.state s 0) (massWave L R 0) := by
      unfold stateDist
      linarith [abs_nonneg ((F.state s 0).ρ - (massWave L R 0).ρ), abs_nonneg ((F.state s 0).θ - (massWave L R 0).θ)]
    exact h1
  obtain ⟨a₁, ha₁, h1⟩ := lin_small (D := fun s => F.u (max s t₀) 0 - u₀) (t₁ := t₀) (C := K) ht₀
    (fun t _ => (hu0.sub continuous_const).intervalIntegrable _ _)
    (Eventually.of_forall fun s hs => (hudist s hs).trans (hnb s hs 0))
    (by
      intro e he
      obtain ⟨a, ha, h⟩ := hns e he
      exact ⟨a, ha, Eventually.of_forall fun s hs => (hudist s (ha.trans hs)).trans (h s hs 0)⟩) ε hε
  obtain ⟨a₂, ha₂, h2⟩ := hns (ε * m ^ 2) (by positivity)
  refine ⟨max a₁ a₂, ha₁.trans (le_max_left _ _), ?_⟩
  intro t ht y
  have ht1 : a₁ ≤ t := (le_max_left _ _).trans ht
  have ht2 : a₂ ≤ t := (le_max_right _ _).trans ht
  have htt : t₀ ≤ t := ha₁.trans ht1
  have ht0 : 0 < t := ht₀.trans_le htt
  have hτt : Continuous (F.τ t) := by
    have h1 : Continuous (fun y : ℝ => F.τ (max t t₀) y) := hτc.comp (f := fun y : ℝ => (t, y)) (by fun_prop)
    rwa [max_eq_left htt] at h1
  have hwi : Continuous fun η => ((massWave L R η).ρ)⁻¹ := hwc.inv₀ fun η => (hm.trans_le (hwm η)).ne'
  have hwi' : Continuous fun η => ((massWave L R (η / t)).ρ)⁻¹ := hwi.comp (continuous_id.div_const t)
  have e1 : t * fanMap L R (y / t) = t * u₀ + ∫ η in (0 : ℝ)..y, ((massWave L R (η / t)).ρ)⁻¹ := by
    unfold fanMap
    rw [intervalIntegral.integral_comp_div (fun η => ((massWave L R η).ρ)⁻¹) ht0.ne', zero_div, smul_eq_mul, mul_add]
  have e2 : ∫ s in t₀..t, (F.u (max s t₀) 0 - u₀) = (∫ s in t₀..t, F.u (max s t₀) 0) - (t - t₀) * u₀ := by
    rw [intervalIntegral.integral_sub (hu0.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul]
  have e3 : ∫ η in (0 : ℝ)..y, (F.τ t η - ((massWave L R (η / t)).ρ)⁻¹) =
      (∫ η in (0 : ℝ)..y, F.τ t η) - ∫ η in (0 : ℝ)..y, ((massWave L R (η / t)).ρ)⁻¹ :=
    intervalIntegral.integral_sub (hτt.intervalIntegrable _ _) (hwi'.intervalIntegrable _ _)
  have e4 : refPos F t₀ (t₀ * u₀) t y - t * fanMap L R (y / t) =
      (∫ s in t₀..t, (F.u (max s t₀) 0 - u₀)) + ∫ η in (0 : ℝ)..y, (F.τ t η - ((massWave L R (η / t)).ρ)⁻¹) := by
    rw [e1, e2, e3]
    unfold refPos
    ring
  rw [e4]
  have e5 : |∫ η in (0 : ℝ)..y, (F.τ t η - ((massWave L R (η / t)).ρ)⁻¹)| ≤ ε * |y - 0| := by
    refine (le_of_eq (Real.norm_eq_abs _).symm).trans (intervalIntegral.norm_integral_le_of_norm_le_const ?_)
    intro η _
    have h3 : F.τ t η = ((F.state t η).ρ)⁻¹ := by unfold Ref.state; simp
    rw [h3, Real.norm_eq_abs]
    refine (abs_inv_sub_inv_le hm (hFm t htt η) (hwm _)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine le_trans ?_ (h2 t ht2 η)
    unfold stateDist
    linarith [abs_nonneg ((F.state t η).u - (massWave L R (η / t)).u),
      abs_nonneg ((F.state t η).θ - (massWave L R (η / t)).θ)]
  rw [sub_zero] at e5
  refine (abs_add_le _ _).trans ?_
  have := h1 t ht1
  linarith

/-! ### The mass coordinate of the gas and the position in the reference -/

theorem ae_swap_time {G : ℝ × ℝ → ℝ} (hG : Measurable G) {a e : ℝ} (h : ∀ s ≥ a, ∀ᵐ x : ℝ, G (s, x) ≤ e) :
    ∀ᵐ x : ℝ, ∀ᵐ s : ℝ, a ≤ s → G (s, x) ≤ e := by
  have hs : MeasurableSet {q : ℝ × ℝ | a ≤ q.1 → G q ≤ e} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_le measurable_const measurable_fst).compl.union (measurableSet_le hG measurable_const)
  apply (Measure.ae_ae_comm hs).mp
  filter_upwards with s
  by_cases hsa : a ≤ s
  · filter_upwards [h s hsa] with x hx using fun _ => hx
  · exact Eventually.of_forall fun _ h' => (hsa h').elim

/-- The distance of the density and the flux of the gas from the ones of the reference. -/
noncomputable def momentGap (F : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t x : ℝ) : ℝ :=
  |dens (fun v => f t (x, v)) - (F.state t (y t x)).ρ| +
    |massFlux (fun v => f t (x, v)) - (F.state t (y t x)).ρ * F.u t (y t x)|

theorem flux_slice_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (t₀ : ℝ) :
    Measurable (fun q : ℝ × ℝ => dens (fun v => f (max q.1 t₀) (q.2, v))) ∧
    Measurable (fun q : ℝ × ℝ => massFlux (fun v => f (max q.1 t₀) (q.2, v))) := by
  have h1 : Measurable (fun q : (ℝ × ℝ) × Vec3 => f (max q.1.1 t₀) (q.1.2, q.2)) :=
    hf.comp (f := fun q : (ℝ × ℝ) × Vec3 => (max q.1.1 t₀, (q.1.2, q.2))) (by fun_prop)
  constructor
  · exact core_meas_integral (fun (q : ℝ × ℝ) (w : Vec3) => f (max q.1 t₀) (q.2, w)) h1
  · apply core_meas_integral (fun (q : ℝ × ℝ) (w : Vec3) => w 0 * f (max q.1 t₀) (q.2, w))
    exact (show Measurable (fun q : (ℝ × ℝ) × Vec3 => q.2 0) by fun_prop).mul h1

theorem ref_state_meas {F : Ref} {t₀ : ℝ} (hpt : ∀ t ≥ t₀, ∀ y, RefPoint F t y) {y : ℝ → ℝ → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Ici t₀ ×ˢ univ)) :
    Measurable (fun q : ℝ × ℝ => (F.state (max q.1 t₀) (y (max q.1 t₀) q.2)).ρ) ∧
    Measurable (fun q : ℝ × ℝ => F.u (max q.1 t₀) (y (max q.1 t₀) q.2)) := by
  have hyc : Continuous (fun q : ℝ × ℝ => y (max q.1 t₀) q.2) :=
    hy.comp_continuous (f := fun q : ℝ × ℝ => (max q.1 t₀, q.2)) (by fun_prop) (fun q => ⟨le_max_right _ _, mem_univ _⟩)
  have h1 : Measurable (fun q : ℝ × ℝ => F.τ (max q.1 t₀) (y (max q.1 t₀) q.2)) :=
    (cont_late (fun t ht y => (hpt t ht y).sτ)).measurable.comp (measurable_fst.prodMk hyc.measurable)
  have h2 : Measurable (fun q : ℝ × ℝ => F.u (max q.1 t₀) (y (max q.1 t₀) q.2)) :=
    (cont_late (fun t ht y => (hpt t ht y).su)).measurable.comp (measurable_fst.prodMk hyc.measurable)
  exact ⟨h1.inv, h2⟩

set_option maxHeartbeats 1600000 in
/-- `X̄(t, y(t, x)) - x` grows slower than `t + |x|`. -/
theorem shift_small {F : Ref} {t₀ x₀ x₁ m B E C : ℝ} (ht₀ : 0 < t₀) (hm : 0 < m) (hB : 1 ≤ B)
    (hpt : ∀ t ≥ t₀, ∀ y, RefPoint F t y)
    (hmass : ∀ t ≥ t₀, ∀ y, deriv (fun s => F.τ s y) t = F.a t y) (hE : ∀ t ≥ t₀, ∀ y, |F.a t y| ≤ E)
    (hbox : ∀ t ≥ t₀, ∀ y, (F.state t y).InBox m B) {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hf : Measurable (Function.uncurry f)) (hy : IsMassCoord t₀ x₁ (Ici t₀) f y)
    (hgb : ∀ t ≥ t₀, ∀ᵐ x : ℝ, momentGap F y f t x ≤ C)
    (hgs : ∀ ε > (0 : ℝ), ∃ a ≥ t₀, ∀ t ≥ a, ∀ᵐ x : ℝ, momentGap F y f t x ≤ ε) :
    ∀ ε > (0 : ℝ), ∃ a ≥ t₀, ∀ t ≥ a, ∀ x, |refPos F t₀ x₀ t (y t x) - x| ≤ ε * (t + |x|) := by
  obtain ⟨hdm, hfm⟩ := flux_slice_meas hf t₀
  obtain ⟨hρm, hum⟩ := ref_state_meas hpt hy.cont
  let G : ℝ × ℝ → ℝ := fun q => momentGap F y f (max q.1 t₀) q.2
  have hGm : Measurable G := by
    unfold G momentGap
    exact (core_meas_abs (hdm.sub hρm)).add (core_meas_abs (hfm.sub (hρm.mul hum)))
  have hτ : ∀ t ≥ t₀, ∀ y', F.τ t y' = ((F.state t y').ρ)⁻¹ := fun t _ y' => by unfold Ref.state; simp
  have hτb : ∀ t ≥ t₀, ∀ y', 0 < F.τ t y' ∧ F.τ t y' ≤ m⁻¹ := by
    intro t ht y'
    have h1 := (hbox t ht y').1
    refine ⟨(hpt t ht y').τpos, ?_⟩
    rw [hτ t ht y']
    exact inv_anti₀ hm h1
  -- the shift in space
  have hspace : ∀ t > t₀, ∀ e, (∀ᵐ x : ℝ, momentGap F y f t x ≤ e) → ∀ x' x, x' ≤ x →
      |(refPos F t₀ x₀ t (y t x) - x) - (refPos F t₀ x₀ t (y t x') - x')| ≤ m⁻¹ * e * (x - x') := by
    intro t ht e he x' x hxx
    have ht' : t₀ ≤ t := le_of_lt ht
    have hdt : Measurable (fun r : ℝ => dens (fun v => f t (r, v))) := by
      have := hdm.comp (f := fun r : ℝ => (t, r)) (by fun_prop)
      simp only [Function.comp_def, max_eq_left ht'] at this
      exact this
    have hdb : ∀ᵐ r : ℝ, |dens (fun v => f t (r, v))| ≤ B + e := by
      filter_upwards [he] with r hr
      unfold momentGap at hr
      have h1 := (hbox t ht' (y t r)).2.1
      have h2 := (hbox t ht' (y t r)).1
      have h3 := abs_nonneg (massFlux (fun v => f t (r, v)) - (F.state t (y t r)).ρ * F.u t (y t r))
      have h4 := abs_le.1 (show |dens (fun v => f t (r, v)) - (F.state t (y t r)).ρ| ≤ e by linarith)
      rw [abs_le]
      constructor <;> linarith
    have hdi : ∀ a b : ℝ, IntervalIntegrable (fun r => dens (fun v => f t (r, v))) volume a b := by
      intro a b
      apply (continuous_const (y := B + e)).intervalIntegrable a b |>.mono_fun' hdt.aestronglyMeasurable
      filter_upwards [ae_restrict_of_ae hdb] with r hr using hr
    have hC := refPos_contDiffAt (x₀ := x₀) hpt hmass hE ht
    have hK : ∀ s ∈ Icc x' x, ∀ y', ContDiffAt ℝ 1 (fun q : ℝ × ℝ => refPos F t₀ x₀ t q.2) (s, y') := by
      intro s _ y'
      exact ContDiffAt.comp (s, y') (f := fun q : ℝ × ℝ => (t, q.2)) (g := fun q : ℝ × ℝ => refPos F t₀ x₀ q.1 q.2)
        (hC y').1 (contDiffAt_const.prodMk contDiffAt_snd)
    have hKf : ∀ s y' β : ℝ, fderiv ℝ (fun q : ℝ × ℝ => refPos F t₀ x₀ t q.2) (s, y') (1, β) = β * F.τ t y' := by
      intro s y' β
      have h1 : HasDerivAt (refPos F t₀ x₀ t) (F.τ t y') y' := (refPos_deriv (x₀ := x₀) hpt hmass hE).2 t ht' y'
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => refPos F t₀ x₀ t q.2)
          (F.τ t y' • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, y') :=
        HasDerivAt.comp_hasFDerivAt (s, y') (f := fun q : ℝ × ℝ => q.2) h1 hasFDerivAt_snd
      rw [h2.fderiv]
      simp [mul_comm]
    have h1 := path_chain (Y := y t) (β := fun r => dens (fun v => f t (r, v))) (Λ := B + e) hxx hK (hdi _ _)
      (ae_restrict_of_ae hdb) (by
        intro r _
        linarith [hy.space t ht' x' r])
    obtain ⟨h2, h3⟩ := h1
    simp only [hKf] at h2 h3
    have h4 : (refPos F t₀ x₀ t (y t x) - x) - (refPos F t₀ x₀ t (y t x') - x') =
        ∫ r in x'..x, (dens (fun v => f t (r, v)) * F.τ t (y t r) - 1) := by
      rw [intervalIntegral.integral_sub h2 (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
        smul_eq_mul, mul_one, h3]
      ring
    rw [h4]
    apply abs_integral_le_ae hxx
    filter_upwards [he] with r hr _
    obtain ⟨h5, h6⟩ := hτb t ht' (y t r)
    have h7 : dens (fun v => f t (r, v)) * F.τ t (y t r) - 1 =
        F.τ t (y t r) * (dens (fun v => f t (r, v)) - (F.state t (y t r)).ρ) := by
      have h8 : F.τ t (y t r) * (F.state t (y t r)).ρ = 1 := by
        rw [hτ t ht']
        exact inv_mul_cancel₀ (box_ρ_pos hm (hbox t ht' (y t r))).ne'
      rw [mul_sub, h8]
      ring
    rw [h7, abs_mul, abs_of_pos h5]
    unfold momentGap at hr
    apply mul_le_mul h6 _ (abs_nonneg _) (inv_pos.2 hm).le
    linarith [abs_nonneg (massFlux (fun v => f t (r, v)) - (F.state t (y t r)).ρ * F.u t (y t r))]
  -- a point where the equation in time holds
  let t₁ := t₀ + 1
  have ht₁ : t₀ < t₁ := by unfold t₁; linarith
  have ht₁0 : 0 < t₁ := ht₀.trans ht₁
  have hGt : ∀ s ≥ t₀, ∀ x, G (s, x) = momentGap F y f s x := by
    intro s hs x
    change momentGap F y f (max s t₀) x = _
    rw [max_eq_left hs]
  have hA1 : ∀ᵐ x : ℝ, ∀ᵐ s : ℝ, t₀ ≤ s → G (s, x) ≤ C := by
    apply ae_swap_time hGm
    intro s hs
    filter_upwards [hgb s hs] with x hx
    rwa [hGt s hs]
  choose! α hα hαs using hgs
  have hA2 : ∀ᵐ x : ℝ, ∀ n : ℕ, ∀ᵐ s : ℝ, α (1 / ((n : ℝ) + 1)) ≤ s → G (s, x) ≤ 1 / ((n : ℝ) + 1) := by
    rw [ae_all_iff]
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    apply ae_swap_time hGm
    intro s hs
    filter_upwards [hαs _ hn s hs] with x hx
    rwa [hGt s ((hα _ hn).le.trans hs)]
  obtain ⟨xs, hx1, hx2, hx3⟩ := (hy.time.and (hA1.and hA2)).exists
  -- the shift in time at this point
  let D : ℝ → ℝ := fun s => 1 * F.u (max s t₀) (y (max s t₀) xs) +
    -massFlux (fun v => f (max s t₀) (xs, v)) * F.τ (max s t₀) (y (max s t₀) xs)
  have hmin : 0 < m⁻¹ := inv_pos.2 hm
  have hDG : ∀ s ≥ t₀, |D s| ≤ m⁻¹ * G (s, xs) := by
    intro s hs
    rw [hGt s hs]
    unfold D
    rw [max_eq_left hs]
    obtain ⟨h5, h6⟩ := hτb s hs (y s xs)
    have h8 : F.τ s (y s xs) * (F.state s (y s xs)).ρ = 1 := by
      rw [hτ s hs]
      exact inv_mul_cancel₀ (box_ρ_pos hm (hbox s hs (y s xs))).ne'
    have h7 : 1 * F.u s (y s xs) + -massFlux (fun v => f s (xs, v)) * F.τ s (y s xs) =
        -(F.τ s (y s xs) * (massFlux (fun v => f s (xs, v)) - (F.state s (y s xs)).ρ * F.u s (y s xs))) := by
      linear_combination (-F.u s (y s xs)) * h8
    rw [h7, abs_neg, abs_mul, abs_of_pos h5]
    unfold momentGap
    apply mul_le_mul h6 _ (abs_nonneg _) hmin.le
    linarith [abs_nonneg (dens (fun v => f s (xs, v)) - (F.state s (y s xs)).ρ)]
  have hmf : Measurable (fun s : ℝ => massFlux (fun v => f (max s t₀) (xs, v))) :=
    hfm.comp (f := fun s : ℝ => (s, xs)) (by fun_prop)
  have hmfb : ∀ᵐ s : ℝ, t₀ ≤ s → |massFlux (fun v => f (max s t₀) (xs, v))| ≤ B * B + C := by
    filter_upwards [hx2] with s hs hs0
    have h1 := hs hs0
    rw [hGt s hs0] at h1
    rw [max_eq_left hs0]
    unfold momentGap at h1
    have hb := hbox s hs0 (y s xs)
    have h2 : |(F.state s (y s xs)).ρ * F.u s (y s xs)| ≤ B * B := by
      rw [abs_mul, abs_of_pos (box_ρ_pos hm hb)]
      exact mul_le_mul hb.2.1 hb.2.2.1 (abs_nonneg _) (by linarith)
    have h3 := abs_nonneg (dens (fun v => f s (xs, v)) - (F.state s (y s xs)).ρ)
    have h4 := abs_sub_abs_le_abs_sub (massFlux (fun v => f s (xs, v))) ((F.state s (y s xs)).ρ * F.u s (y s xs))
    linarith
  have hmfi : ∀ a b : ℝ, t₀ ≤ a → a ≤ b →
      IntervalIntegrable (fun s : ℝ => massFlux (fun v => f (max s t₀) (xs, v))) volume a b := by
    intro a b ha hab
    apply (continuous_const (y := B * B + C)).intervalIntegrable a b |>.mono_fun' hmf.aestronglyMeasurable
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_of_ae hmfb, ae_restrict_mem measurableSet_Ioc] with s hs hsI
    exact hs (ha.trans hsI.1.le)
  have htime : ∀ t ≥ t₁, IntervalIntegrable D volume t₁ t ∧
      refPos F t₀ x₀ t (y t xs) = refPos F t₀ x₀ t₁ (y t₁ xs) + ∫ s in t₁..t, D s := by
    intro t ht
    have hYt : ∀ s ≥ t₀, y s xs = y t₀ xs + ∫ r in t₀..s, -massFlux (fun v => f (max r t₀) (xs, v)) := by
      intro s hs
      have h1 := hx1 s hs
      rw [intervalIntegral.integral_neg]
      have h2 : ∫ r in t₀..s, massFlux (fun v => f (max r t₀) (xs, v)) = ∫ r in t₀..s, massFlux (fun v => f r (xs, v)) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hs] at hr
        simp only [max_eq_left hr.1]
      rw [h2]
      linarith
    obtain ⟨h3, h4⟩ := mild_window (y := fun s => y s xs) (y₀ := y t₀ xs) ht₁.le ht
      (fun s hs => ⟨(hmfi t₀ s le_rfl hs).neg, hYt s hs⟩)
    have h5 := path_chain (K := fun q : ℝ × ℝ => refPos F t₀ x₀ q.1 q.2) (Λ := B * B + C) ht
      (fun s hs y' => (refPos_contDiffAt (x₀ := x₀) hpt hmass hE (ht₁.trans_le hs.1) y').1) h3 (by
        filter_upwards [ae_restrict_of_ae hmfb, ae_restrict_mem measurableSet_Ioc] with s hs hsI
        rw [Pi.neg_apply, abs_neg]
        exact hs (ht₁.le.trans hsI.1.le)) h4
    have hcongr : ∀ s ∈ Icc t₁ t, fderiv ℝ (fun q : ℝ × ℝ => refPos F t₀ x₀ q.1 q.2) (s, y s xs)
        (1, -massFlux (fun v => f (max s t₀) (xs, v))) = D s := by
      intro s hs
      rw [(refPos_contDiffAt (x₀ := x₀) hpt hmass hE (ht₁.trans_le hs.1) (y s xs)).2]
      unfold D
      rw [max_eq_left (ht₁.le.trans hs.1)]
    obtain ⟨h6, h7⟩ := intervalIntegrable_congr_Icc ht hcongr h5.1
    refine ⟨h6, ?_⟩
    rw [h7]
    exact h5.2
  have hlin := lin_small (D := D) (C := m⁻¹ * C) ht₁0 (fun t ht => (htime t ht).1)
    (by
      filter_upwards [hx2] with s hs hs1
      have hs0 : t₀ ≤ s := ht₁.le.trans hs1
      exact (hDG s hs0).trans (mul_le_mul_of_nonneg_left (hs hs0) hmin.le))
    (by
      intro e he
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < m * e by positivity)
      have hn0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      refine ⟨max t₁ (α (1 / ((n : ℝ) + 1))), le_max_left _ _, ?_⟩
      filter_upwards [hx3 n] with s hs hs1
      have hs0 : t₀ ≤ s := ht₁.le.trans ((le_max_left _ _).trans hs1)
      have h1 := hs ((le_max_right _ _).trans hs1)
      calc _ ≤ m⁻¹ * G (s, xs) := hDG s hs0
        _ ≤ m⁻¹ * (m * e) := mul_le_mul_of_nonneg_left (h1.trans hn.le) hmin.le
        _ = e := by field_simp)
  -- the conclusion
  intro ε hε
  obtain ⟨a₁, ha₁, h1⟩ := hlin (ε / 4) (by positivity)
  let e := m * (ε / 4)
  have he : 0 < e := by unfold e; positivity
  let V := |refPos F t₀ x₀ t₁ (y t₁ xs) - xs| + ε / 4 * |xs|
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨max (max a₁ (α e)) (4 * V / ε), (ht₁.le.trans ha₁).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro t ht x
  have hta : a₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have htα : α e ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have htV : 4 * V / ε ≤ t := (le_max_right _ _).trans ht
  have htt : t₁ ≤ t := ha₁.trans hta
  have htV' : V ≤ ε / 4 * t := by
    have := (div_le_iff₀ hε).1 htV
    linarith
  have hsp := hspace t (ht₁.trans_le htt) e (hαs e he t htα)
  have hme : m⁻¹ * e = ε / 4 := by unfold e; field_simp
  rw [hme] at hsp
  have h2 : |(refPos F t₀ x₀ t (y t x) - x) - (refPos F t₀ x₀ t (y t xs) - xs)| ≤ ε / 4 * |x - xs| := by
    rcases le_total xs x with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact hsp xs x h
    · rw [abs_sub_comm, abs_sub_comm x xs, abs_of_nonneg (sub_nonneg.2 h)]
      exact hsp x xs h
  have h3 : |refPos F t₀ x₀ t (y t xs) - xs| ≤ |refPos F t₀ x₀ t₁ (y t₁ xs) - xs| + ε / 4 * t := by
    have h4 : refPos F t₀ x₀ t (y t xs) - xs = (refPos F t₀ x₀ t₁ (y t₁ xs) - xs) + ∫ s in t₁..t, D s := by
      rw [(htime t htt).2]; ring
    rw [h4]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (h1 t hta))
  have h5 : |refPos F t₀ x₀ t (y t x) - x| ≤ |(refPos F t₀ x₀ t (y t x) - x) - (refPos F t₀ x₀ t (y t xs) - xs)| +
      |refPos F t₀ x₀ t (y t xs) - xs| := by
    have := abs_add_le ((refPos F t₀ x₀ t (y t x) - x) - (refPos F t₀ x₀ t (y t xs) - xs)) (refPos F t₀ x₀ t (y t xs) - xs)
    rwa [sub_add_cancel] at this
  have h6 : |x - xs| ≤ |x| + |xs| := abs_sub x xs
  have h7 : ε / 4 * |x - xs| ≤ ε / 4 * |x| + ε / 4 * |xs| := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have h8 : 0 ≤ ε * |x| := by positivity
  have h9 : 0 ≤ ε * t := mul_nonneg hε.le (ht₁0.le.trans htt)
  have hVe : V = |refPos F t₀ x₀ t₁ (y t₁ xs) - xs| + ε / 4 * |xs| := rfl
  rw [mul_add]
  linarith

/-! ### The reference and the centered wave in space -/

theorem box_mono {m B m' B' : ℝ} (hm : m' ≤ m) (hB : B ≤ B') {S : State} (h : S.InBox m B) : S.InBox m' B' :=
  ⟨hm.trans h.1, h.2.1.trans hB, h.2.2.1.trans hB, hm.trans h.2.2.2.1, h.2.2.2.2.trans hB⟩

/-- A small norm of the difference makes the difference of the first two moments small. -/
theorem momentGap_le {p m B W e t : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) {F : Ref} {y : ℝ → ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (hbox : ∀ y', (F.state t y').InBox m B)
    (hW : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |f t z| ≤ W)
    (he : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |f t z - refGas F y t z| ≤ e) :
    ∀ᵐ x : ℝ, momentGap F y f t x ≤ 2 * (e * ∫ w : Vec3, ang w ^ (-4 : ℝ)) := by
  obtain ⟨A, hA, hAb⟩ := box_gas_le hm hB p (by linarith)
  have h1 : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |f t (x, v)| ≤ W := Measure.ae_ae_of_ae_prod hW
  have h2 : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |f t (x, v) - refGas F y t (x, v)| ≤ e := Measure.ae_ae_of_ae_prod he
  filter_upwards [h1, h2] with x hx1 hx2
  let S := F.state t (y t x)
  have hS : S.InBox m B := hbox _
  have hg : Measurable (fun v => f t (x, v)) := hf.comp (f := fun w : Vec3 => (t, (x, w))) (by fun_prop)
  have hM : Measurable S.gas := gas_meas S
  obtain ⟨i1, i2, _, _⟩ := slice_moments hp hg hx1
  obtain ⟨j1, j2, _, _⟩ := slice_moments (W := A) hp hM (Eventually.of_forall fun v => by
    rw [abs_of_pos (box_gas_pos hm hS v)]; exact hAb S hS v)
  obtain ⟨_, _, k1, k2⟩ := slice_moments (g := fun v => f t (x, v) - S.gas v) hp (hg.sub hM) hx2
  have e1 : dens (fun v => f t (x, v) - S.gas v) = dens (fun v => f t (x, v)) - S.ρ := by
    rw [← dens_gas (box_θ_pos hm hS)]
    exact integral_sub i1 j1
  have e2 : massFlux (fun v => f t (x, v) - S.gas v) = massFlux (fun v => f t (x, v)) - S.ρ * S.u := by
    rw [← massFlux_gas hm hB hS]
    unfold massFlux
    rw [← integral_sub i2 j2]
    apply integral_congr_ae
    filter_upwards with v
    ring
  rw [e1] at k1
  rw [e2] at k2
  change |dens (fun v => f t (x, v)) - S.ρ| + |massFlux (fun v => f t (x, v)) - S.ρ * S.u| ≤ _
  linarith

/-- The map from the mass coordinate to space for the centered wave: bounds. -/
theorem fanMap_bounds {L R : State} {m K : ℝ} (hm : 0 < m) (hK : 0 ≤ K) (hwm : ∀ η, m ≤ (massWave L R η).ρ)
    (hwc : Continuous fun η => (massWave L R η).ρ) :
    (∀ η ≤ K, fanMap L R η ≤ (massWave L R 0).u + K / m) ∧ (∀ η ≥ -K, (massWave L R 0).u - K / m ≤ fanMap L R η) := by
  have hwi : Continuous fun η => ((massWave L R η).ρ)⁻¹ := hwc.inv₀ fun η => (hm.trans_le (hwm η)).ne'
  have hpos : ∀ η, 0 ≤ ((massWave L R η).ρ)⁻¹ := fun η => (inv_pos.2 (hm.trans_le (hwm η))).le
  have hle : ∀ η, ((massWave L R η).ρ)⁻¹ ≤ m⁻¹ := fun η => inv_anti₀ hm (hwm η)
  have hKm : 0 ≤ K / m := by positivity
  have key : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ η in a..b, ((massWave L R η).ρ)⁻¹ ∧
      ∫ η in a..b, ((massWave L R η).ρ)⁻¹ ≤ (b - a) / m := by
    intro a b hab
    refine ⟨intervalIntegral.integral_nonneg hab fun η _ => hpos η, ?_⟩
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => m⁻¹) hab (hwi.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) (fun η _ => hle η)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rwa [div_eq_mul_inv]
  constructor
  · intro η hη
    unfold fanMap
    rcases le_total 0 η with h | h
    · have h1 := (key 0 η h).2
      have h2 : (η - 0) / m ≤ K / m := div_le_div_of_nonneg_right (by linarith) hm.le
      linarith
    · have h1 := (key η 0 h).1
      rw [intervalIntegral.integral_symm]
      linarith
  · intro η hη
    unfold fanMap
    rcases le_total 0 η with h | h
    · have h1 := (key 0 η h).1
      linarith
    · have h1 := (key η 0 h).2
      have h2 : (0 - η) / m ≤ K / m := div_le_div_of_nonneg_right (by linarith) hm.le
      rw [intervalIntegral.integral_symm]
      linarith

set_option maxHeartbeats 1600000 in
/-- The states of the reference and of the centered wave are uniformly close for late times. -/
theorem states_close {c : RefConst} {m B K p W H₂ t₀ : ℝ} {L R : State} {F : Ref}
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B)
    (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀)
    (hconv : Tendsto (fun t => phaseNorm p (fun z => f t z - refGas F y t z)) atTop (𝓝 0)) :
    ∃ m' > (0 : ℝ), ∃ B' ≥ (1 : ℝ), (∀ t ≥ t₀, ∀ y', (F.state t y').InBox m' B') ∧
      (∀ ξ, (centeredWave L R ξ).InBox m' B') ∧
      ∀ ε > (0 : ℝ), ∃ a ≥ t₀, ∀ t ≥ a, ∀ x, stateDist (F.state t (y t x)) (centeredWave L R (x / t)) ≤ ε := by
  have ht₀1 : 1 ≤ t₀ := hf.t₀_ge
  have ht₀ : 0 < t₀ := by linarith
  have hc := hf.good
  obtain ⟨r, hF⟩ := hf.ref
  obtain ⟨m₁, hm₁, B₁, hB₁, hbox₁⟩ := ref_box hc
  obtain ⟨K₁, hK₁, hprops⟩ := centered_wave_props hm hB
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hprops L R hf.conn hf.boxL hf.boxR hf.boxM
  have hK₁0 : 0 < K₁ := by linarith
  let m' := min m₁ (m / K₁)
  let B' := max B₁ (K₁ * B)
  have hm' : 0 < m' := by unfold m'; positivity
  have hB' : 1 ≤ B' := le_trans hB₁ (le_max_left _ _)
  have hbox : ∀ t ≥ t₀, ∀ y', (F.state t y').InBox m' B' := fun t ht y' =>
    box_mono (min_le_left _ _) (le_max_left _ _) (hbox₁ t₀ t F F.a r (hF t ht) t ⟨ht, le_rfl⟩ y')
  have hwbox : ∀ η, (massWave L R η).InBox m' B' := fun η => box_mono (min_le_right _ _) (le_max_right _ _) (p2 η)
  have hcbox : ∀ ξ, (centeredWave L R ξ).InBox m' B' := fun ξ => box_mono (min_le_right _ _) (le_max_right _ _) (p3 ξ)
  refine ⟨m', hm', B', hB', hbox, hcbox, ?_⟩
  -- the reference is close to the wave in the mass coordinate
  obtain ⟨d, _, hd1, hd2, _, _⟩ := hf.near
  have hK0 : 0 ≤ K := by
    have h1 := (stateDist_nonneg _ _).trans ((hd1 t₀ le_rfl 0).trans (hd2 t₀ le_rfl 0))
    have h2 : 0 < t₀ ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos ht₀ _
    exact nonneg_of_mul_nonneg_left h1 h2
  have hnb : ∀ t ≥ t₀, ∀ y', stateDist (F.state t y') (massWave L R (y' / t)) ≤ K := by
    intro t ht y'
    refine (hd1 t ht y').trans ((hd2 t ht y').trans (mul_le_of_le_one_right hK0 ?_))
    exact Real.rpow_le_one_of_one_le_of_nonpos (ht₀1.trans ht) (by norm_num)
  have hns : ∀ ε > (0 : ℝ), ∃ a ≥ t₀, ∀ t ≥ a, ∀ y', stateDist (F.state t y') (massWave L R (y' / t)) ≤ ε := by
    intro ε hε
    have h1 : Tendsto (fun t : ℝ => K * t ^ (-(1 / 3) : ℝ)) atTop (𝓝 (K * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul K
    rw [mul_zero] at h1
    obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_ge_atTop t₀).and (h1.eventually (gt_mem_nhds hε)))
    refine ⟨a, (ha a le_rfl).1, fun t ht y' => ?_⟩
    have ht' := ha t ht
    exact (hd1 t ht'.1 y').trans ((hd2 t ht'.1 y').trans ht'.2.le)
  -- the facts on the reference
  have hpt : ∀ t ≥ t₀, ∀ y', RefPoint F t y' := fun t ht y' => ref_point hc (hF t ht) ⟨ht, le_rfl⟩ y'
  have hmass : ∀ t ≥ t₀, ∀ y', deriv (fun s => F.τ s y') t = F.a t y' := fun t ht y' => (hF t ht).mass t ⟨ht, le_rfl⟩ y'
  have hE : ∀ t ≥ t₀, ∀ y', |F.a t y'| ≤ c.C * c.C := by
    intro t ht y'
    have h1 := (hF t ht).slopes t ⟨ht, le_rfl⟩ y'
    have h2 := (hF t ht).A_le t ⟨ht, le_rfl⟩ y'
    have h3 : c.C / t ≤ c.C := div_le_self (by linarith [hc.one_le_C]) (ht₀1.trans ht)
    have h4 : c.C * F.a t y' ≤ c.C * c.C := mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith [hc.one_le_C])
    linarith [abs_nonneg (deriv (F.τ t) y'), abs_nonneg (F.b t y')]
  have hwm : ∀ η, m' ≤ (massWave L R η).ρ := fun η => (hwbox η).1
  have hwc : Continuous fun η => (massWave L R η).ρ := by
    have h1 : LipschitzWith (Real.toNNReal K₁) fun η => (massWave L R η).ρ := by
      apply LipschitzWith.of_dist_le_mul
      intro η η'
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK₁0.le]
      refine le_trans ?_ (p4 η η')
      unfold stateDist
      linarith [abs_nonneg ((massWave L R η).u - (massWave L R η').u),
        abs_nonneg ((massWave L R η).θ - (massWave L R η').θ)]
    exact h1.continuous
  set u₀ := (massWave L R 0).u with hu₀
  -- the moments of the gas
  let W' := max W 0
  have hW' : 0 ≤ W' := le_max_right _ _
  have hfW : ∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W' := fun t ht =>
    (hf.norm t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hfWae : ∀ t ≥ t₀, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |f t z| ≤ W' := fun t ht => ae_of_phaseNorm hW' (hfW t ht)
  obtain ⟨A₀, hA₀, hgas⟩ := box_gas_le hm' hB' p (by linarith)
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  have hgb : ∀ t ≥ t₀, ∀ᵐ x : ℝ, momentGap F y f t x ≤ 2 * ((W' + A₀) * I) := by
    intro t ht
    apply momentGap_le hp hm' hB' hf.sol.meas (hbox t ht) (hfWae t ht)
    filter_upwards [hfWae t ht] with z hz
    apply core_difference_bound z.2 hz
    have h1 : 0 < refGas F y t z := box_gas_pos hm' (hbox t ht (y t z.1)) z.2
    rw [abs_of_pos h1]
    exact hgas (F.state t (y t z.1)) (hbox t ht _) z.2
  have hgs : ∀ ε > (0 : ℝ), ∃ a ≥ t₀, ∀ t ≥ a, ∀ᵐ x : ℝ, momentGap F y f t x ≤ ε := by
    intro ε hε
    let e := ε / (2 * (I + 1))
    have he : 0 < e := by unfold e; positivity
    obtain ⟨a, ha⟩ := eventually_atTop.1 ((eventually_ge_atTop t₀).and
      (hconv.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 he))))
    refine ⟨a, (ha a le_rfl).1, fun t ht => ?_⟩
    have ht' := ha t ht
    filter_upwards [momentGap_le hp hm' hB' hf.sol.meas (hbox t ht'.1) (hfWae t ht'.1)
      (ae_of_phaseNorm he.le ht'.2.le)] with x hx
    refine hx.trans ?_
    have h1 : 2 * (e * (I + 1)) = ε := by unfold e; field_simp
    have h2 : e * I ≤ e * (I + 1) := mul_le_mul_of_nonneg_left (by linarith) he.le
    change 2 * (e * I) ≤ ε
    linarith
  have hpos := refPos_near ht₀ hm' hpt (fun t ht y' => (hbox t ht y').1) hwm hwc hnb hns
  have hshift := shift_small (x₀ := t₀ * u₀) ht₀ hm' hB' hpt hmass hE hbox hf.sol.meas hf.coord hgb hgs
  -- the mass coordinate grows at most linearly
  obtain ⟨KL, hKL⟩ := massCoord_lipschitz hp W' hW'
  have hyb : ∀ t ≥ t₀, ∀ x, |y t x| ≤ KL * (t + |x| + |t₀ * u₀|) := by
    intro t ht x
    have h1 := hKL t₀ t (t₀ * u₀) f f₀ y ht (sol_Icc_of_Ici hf.sol) (fun s hs => hfW s hs.1) (coord_Icc_of_Ici hf.coord)
    have h2 := h1.dist_le_mul (t, x) ⟨⟨ht, le_rfl⟩, mem_univ _⟩ (t₀, t₀ * u₀) ⟨⟨le_rfl, ht⟩, mem_univ _⟩
    have h3 : Function.uncurry y (t₀, t₀ * u₀) = 0 := hf.coord.base
    rw [h3, dist_zero_right] at h2
    refine le_trans h2 (mul_le_mul_of_nonneg_left ?_ KL.2)
    rw [Prod.dist_eq]
    apply max_le
    · change dist t t₀ ≤ _
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [abs_nonneg x, abs_nonneg (t₀ * u₀)]
    · change dist x (t₀ * u₀) ≤ _
      rw [Real.dist_eq]
      linarith [abs_sub x (t₀ * u₀)]
  have hKL0 : (0 : ℝ) ≤ KL := KL.2
  -- the comparison in bounded sets of x / t
  have hmid : ∀ Λ ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ a ≥ t₀, ∀ t ≥ a, ∀ x, |x| ≤ Λ * t →
      |fanMap L R (y t x / t) - x / t| ≤ ε := by
    intro Λ hΛ ε hε
    let V := 1 + KL * (1 + Λ + |t₀ * u₀|)
    have hV : 0 < V := by unfold V; positivity
    obtain ⟨a₁, ha₁, h1⟩ := hpos (ε / (2 * V)) (by positivity)
    obtain ⟨a₂, ha₂, h2⟩ := hshift (ε / (2 * (1 + Λ))) (by positivity)
    refine ⟨max a₁ a₂, ha₁.trans (le_max_left _ _), ?_⟩
    intro t ht x hx
    have ht1 : a₁ ≤ t := (le_max_left _ _).trans ht
    have ht2 : a₂ ≤ t := (le_max_right _ _).trans ht
    have htt : t₀ ≤ t := ha₁.trans ht1
    have ht0 : 0 < t := ht₀.trans_le htt
    have hge1 : 1 ≤ t := ht₀1.trans htt
    have g1 := h1 t ht1 (y t x)
    have g2 := h2 t ht2 x
    have g3 : t + |y t x| ≤ V * t := by
      have g4 := hyb t htt x
      have g5 : t + |x| + |t₀ * u₀| ≤ (1 + Λ + |t₀ * u₀|) * t := by
        have : |t₀ * u₀| ≤ |t₀ * u₀| * t := le_mul_of_one_le_right (abs_nonneg _) hge1
        linarith
      have g6 := mul_le_mul_of_nonneg_left g5 hKL0
      unfold V
      linarith
    have g7 : t + |x| ≤ (1 + Λ) * t := by linarith
    have g8 : |refPos F t₀ (t₀ * u₀) t (y t x) - t * fanMap L R (y t x / t)| ≤ ε / 2 * t := by
      refine g1.trans ((mul_le_mul_of_nonneg_left g3 (by positivity)).trans (le_of_eq ?_))
      field_simp
    have g9 : |refPos F t₀ (t₀ * u₀) t (y t x) - x| ≤ ε / 2 * t := by
      refine g2.trans ((mul_le_mul_of_nonneg_left g7 (by positivity)).trans (le_of_eq ?_))
      field_simp
    have g10 : fanMap L R (y t x / t) - x / t =
        ((refPos F t₀ (t₀ * u₀) t (y t x) - x) - (refPos F t₀ (t₀ * u₀) t (y t x) - t * fanMap L R (y t x / t))) / t := by
      field_simp
      ring
    rw [g10, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    refine (abs_sub _ _).trans ?_
    linarith
  -- the mass coordinate increases in space
  have hmono : ∀ t ≥ t₀, ∀ x x', x ≤ x' → y t x ≤ y t x' := by
    intro t ht x x' hxx
    have h1 := hf.coord.space t ht x x'
    have h2 : 0 ≤ ∫ r in x..x', dens (fun v => f t (r, v)) :=
      intervalIntegral.integral_nonneg hxx fun r _ => integral_nonneg fun v => hf.sol.nonneg t ht _
    linarith
  obtain ⟨hup, hlo⟩ := fanMap_bounds hm' hK₁0.le hwm hwc
  let Λ := K₁ + 2 + |u₀| + K₁ / m'
  have hKm : 0 ≤ K₁ / m' := by positivity
  have hΛ : 0 ≤ Λ := by unfold Λ; positivity
  have hΛK : K₁ ≤ Λ := by unfold Λ; linarith [abs_nonneg u₀]
  intro ε hε
  obtain ⟨a₁, ha₁, h1⟩ := hns (ε / 2) (by positivity)
  obtain ⟨a₂, ha₂, h2⟩ := hmid Λ hΛ (min 1 (ε / (2 * K₁))) (by positivity)
  refine ⟨max a₁ a₂, ha₁.trans (le_max_left _ _), ?_⟩
  intro t ht x
  have ht1 : a₁ ≤ t := (le_max_left _ _).trans ht
  have ht2 : a₂ ≤ t := (le_max_right _ _).trans ht
  have htt : t₀ ≤ t := ha₁.trans ht1
  have ht0 : 0 < t := ht₀.trans_le htt
  have h3 := h1 t ht1 (y t x)
  have hΛt : |Λ * t| ≤ Λ * t := le_of_eq (abs_of_nonneg (by positivity))
  rcases le_total |x| (Λ * t) with hx | hx
  · -- the middle
    have g1 := (h2 t ht2 x hx).trans (min_le_right _ _)
    have g2 := p5 (fanMap L R (y t x / t)) (x / t)
    rw [p1] at g2
    have g3 : K₁ * |fanMap L R (y t x / t) - x / t| ≤ ε / 2 := by
      calc _ ≤ K₁ * (ε / (2 * K₁)) := mul_le_mul_of_nonneg_left g1 hK₁0.le
        _ = ε / 2 := by field_simp
    have g4 := stateDist_triangle (F.state t (y t x)) (massWave L R (y t x / t)) (centeredWave L R (x / t))
    linarith
  · rcases le_total 0 x with hx0 | hx0
    · -- the right side
      rw [abs_of_nonneg hx0] at hx
      have g1 := (h2 t ht2 (Λ * t) hΛt).trans (min_le_left _ _)
      have g2 : Λ * t / t = Λ := by field_simp
      rw [g2] at g1
      have g3 : K₁ < y t (Λ * t) / t := by
        by_contra! hcon
        have g4 := hup _ hcon
        have g5 := (abs_le.1 g1).1
        have g6 : Λ = K₁ + 2 + |u₀| + K₁ / m' := rfl
        have g7 := le_abs_self u₀
        have g8 : fanMap L R (y t (Λ * t) / t) ≤ u₀ + K₁ / m' := g4
        linarith
      have g4 : K₁ ≤ y t x / t := g3.le.trans (div_le_div_of_nonneg_right (hmono t htt _ _ hx) ht0.le)
      have g5 : K₁ ≤ x / t := by
        rw [le_div_iff₀ ht0]
        exact (mul_le_mul_of_nonneg_right hΛK ht0.le).trans hx
      rw [p7 _ g4] at h3
      rw [p9 _ g5]
      linarith
    · -- the left side
      rw [abs_of_nonpos hx0] at hx
      have g1 := (h2 t ht2 (-(Λ * t)) (by rw [abs_neg]; exact hΛt)).trans (min_le_left _ _)
      have g2 : -(Λ * t) / t = -Λ := by field_simp
      rw [g2] at g1
      have g3 : y t (-(Λ * t)) / t < -K₁ := by
        by_contra! hcon
        have g4 := hlo _ hcon
        have g5 := (abs_le.1 g1).2
        have g6 : Λ = K₁ + 2 + |u₀| + K₁ / m' := rfl
        have g7 := neg_abs_le u₀
        have g8 : u₀ - K₁ / m' ≤ fanMap L R (y t (-(Λ * t)) / t) := g4
        linarith
      have g4 : y t x / t ≤ -K₁ :=
        (div_le_div_of_nonneg_right (hmono t htt _ _ (by linarith : x ≤ -(Λ * t))) ht0.le).trans g3.le
      have g5 : x / t ≤ -K₁ := by
        rw [div_le_iff₀ ht0]
        have := mul_le_mul_of_nonneg_right hΛK ht0.le
        linarith
      rw [p6 _ g4] at h3
      rw [p8 _ g5]
      linarith

end GasFollowsEuler.SpaceAux
