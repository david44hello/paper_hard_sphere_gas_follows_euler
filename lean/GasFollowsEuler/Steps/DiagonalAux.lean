-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

public import Mathlib.Analysis.Calculus.ContDiff.Deriv

public import Mathlib.Analysis.Calculus.FDeriv.Partial

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Mathlib.Topology.ContinuousMap.Bounded.Normed

public import Mathlib.Topology.MetricSpace.Contracting

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Helpers for the global diagonal system, part A

Functions of two real variables with continuous partial derivatives, integrals along segments, and the linear Volterra
system in characteristic coordinates.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter

open scoped Topology ContDiff

/-- The linear form `(h₁, h₂) ↦ a h₁ + b h₂`. -/
noncomputable def lin2 (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem lin2_apply (a b : ℝ) (z : ℝ × ℝ) : lin2 a b z = a * z.1 + b * z.2 := by simp [lin2]

/-- The integral in the first variable from `a` to `b`, at the second variable `b`. -/
noncomputable def segInt (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := ∫ x in z.1..z.2, g (x, z.2)

theorem diag_strict {f fa fb : ℝ × ℝ → ℝ} (ha : ∀ a b, HasDerivAt (fun x => f (x, b)) (fa (a, b)) a)
    (hb : ∀ a b, HasDerivAt (fun x => f (a, x)) (fb (a, b)) b) (hca : Continuous fa) (hcb : Continuous fb) (z : ℝ × ℝ) :
    HasStrictFDerivAt f (lin2 (fa z) (fb z)) z := by
  have hcs : ∀ {g : ℝ × ℝ → ℝ}, Continuous g →
      Continuous fun v : ℝ × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (g v) := by
    intro g hg
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hg
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := z) (f := fun a b => f (a, b))
    (f₁ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (fa (a, b)))
    (f₂ := fun a b => ContinuousLinearMap.toSpanSingleton ℝ (fb (a, b)))
    (Eventually.of_forall fun v => (ha v.1 v.2).hasFDerivAt)
    (Eventually.of_forall fun v => (hb v.1 v.2).hasFDerivAt)
    (hcs hca).continuousAt (hcs hcb).continuousAt
  have he : lin2 (fa z) (fb z) = (ContinuousLinearMap.toSpanSingleton ℝ (fa z)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (fb z)) := by
    ext <;> simp [lin2]
  rw [he]
  exact h

theorem diag_contDiff_succ {f fa fb : ℝ × ℝ → ℝ} (ha : ∀ a b, HasDerivAt (fun x => f (x, b)) (fa (a, b)) a)
    (hb : ∀ a b, HasDerivAt (fun x => f (a, x)) (fb (a, b)) b) {m : ℕ} (hca : ContDiff ℝ m fa) (hcb : ContDiff ℝ m fb) :
    ContDiff ℝ (m + 1 : ℕ) f := by
  have h := (contDiff_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := m) (f := f)).2
    ⟨fun z => lin2 (fa z) (fb z), ?_, fun z => (diag_strict ha hb hca.continuous hcb.continuous z).hasFDerivAt⟩
  · exact_mod_cast h
  · unfold lin2
    exact (hca.smul contDiff_const).add (hcb.smul contDiff_const)

theorem diag_partial_snd {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (a b : ℝ) :
    HasDerivAt (fun x => f (a, x)) (fderiv ℝ f (a, b) (0, 1)) b :=
  (hf (a, b)).hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))

theorem continuous_primitive_fst {g : ℝ × ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    Continuous fun z : ℝ × ℝ => ∫ x in a..z.1, g (x, z.2) := by
  have h := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := a)
    (f := fun b x : ℝ => g (x, b)) (hg.comp continuous_swap)
  exact h.comp continuous_swap

theorem continuous_segInt {g : ℝ × ℝ → ℝ} (hg : Continuous g) : Continuous (segInt g) := by
  have h : segInt g = fun z => (∫ x in (0 : ℝ)..z.2, g (x, z.2)) - ∫ x in (0 : ℝ)..z.1, g (x, z.2) := by
    funext z
    have hi : ∀ u v : ℝ, IntervalIntegrable (fun x => g (x, z.2)) volume u v := fun u v =>
      (hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable u v
    exact (intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)).symm
  rw [h]
  exact ((continuous_primitive_fst hg 0).comp (continuous_snd.prodMk continuous_snd)).sub
    (continuous_primitive_fst hg 0)

theorem segInt_self (g : ℝ × ℝ → ℝ) (a : ℝ) : segInt g (a, a) = 0 := by simp [segInt]

theorem hasDerivAt_segInt_fst {g : ℝ × ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    HasDerivAt (fun x => segInt g (x, b)) (-g (a, b)) a := by
  have hc : Continuous fun x => g (x, b) := hg.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Differentiation under the integral sign for a fixed interval. -/
theorem hasDerivAt_param {g gb : ℝ × ℝ → ℝ} (hg : Continuous g) (hgb : Continuous gb)
    (hd : ∀ a b, HasDerivAt (fun x => g (a, x)) (gb (a, b)) b) (a u v : ℝ) :
    HasDerivAt (fun y => ∫ x in a..u, g (x, y)) (∫ x in a..u, gb (x, v)) v := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_Icc (a := v - 1) (b := v + 1))).exists_bound_of_continuousOn
    (s := uIcc a u ×ˢ Icc (v - 1) (v + 1)) (f := gb) hgb.continuousOn
  have hsec : ∀ {h : ℝ × ℝ → ℝ}, Continuous h → ∀ y, Continuous fun x => h (x, y) := fun hh y =>
    hh.comp (continuous_id.prodMk continuous_const)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℝ)
    (F := fun y x => g (x, y)) (F' := fun y x => gb (x, y)) (bound := fun _ => C)
    (Icc_mem_nhds (show v - 1 < v by linarith) (show v < v + 1 by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun y => (hsec hg y).aestronglyMeasurable
  · exact (hsec hg v).intervalIntegrable _ _
  · exact (hsec hgb v).aestronglyMeasurable
  · exact ae_of_all _ fun x hx y hy => hC (x, y) ⟨uIoc_subset_uIcc hx, hy⟩
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun x _ y _ => hd x y

theorem hasDerivAt_segInt_snd {g gb : ℝ × ℝ → ℝ} (hg : Continuous g) (hgb : Continuous gb)
    (hd : ∀ a b, HasDerivAt (fun x => g (a, x)) (gb (a, b)) b) (a b : ℝ) :
    HasDerivAt (fun x => segInt g (a, x)) (g (b, b) + segInt gb (a, b)) b := by
  have hs := diag_strict (f := fun z : ℝ × ℝ => ∫ x in a..z.1, g (x, z.2)) (fa := g)
    (fb := fun z => ∫ x in a..z.1, gb (x, z.2)) (fun u v => ?_) (fun u v => hasDerivAt_param hg hgb hd a u v) hg
    (continuous_primitive_fst hgb a) (b, b)
  · have hid : HasDerivAt (fun x : ℝ => (x, x)) (1, 1) b := (hasDerivAt_id' b).prodMk (hasDerivAt_id' b)
    have h := HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, x)) b hs.hasFDerivAt hid
    simpa [lin2_apply, segInt, Function.comp_def] using! h
  · have hc : Continuous fun x => g (x, v) := hg.comp (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem contDiff_partial_fst {f : ℝ × ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ) f) (e : ℝ × ℝ) :
    ContDiff ℝ m fun z => fderiv ℝ f z e :=
  (hf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const

theorem contDiff_segInt_nat (m : ℕ) : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ m g → ContDiff ℝ m (segInt g) := by
  induction m with
  | zero =>
    intro g hg
    exact contDiff_zero.2 (continuous_segInt hg.continuous)
  | succ m ih =>
    intro g hg
    have hd : Differentiable ℝ g := hg.differentiable (by simp)
    have hgb : ContDiff ℝ m fun z => fderiv ℝ g z (0, 1) := contDiff_partial_fst hg _
    have hgm : ContDiff ℝ m g := hg.of_le (by exact_mod_cast Nat.le_succ m)
    refine diag_contDiff_succ (fa := fun z => -g z)
      (fb := fun z => g (z.2, z.2) + segInt (fun z => fderiv ℝ g z (0, 1)) z)
      (fun a b => hasDerivAt_segInt_fst hg.continuous a b)
      (fun a b => hasDerivAt_segInt_snd hg.continuous hgb.continuous (fun a b => diag_partial_snd hd a b) a b)
      hgm.neg ((hgm.comp (contDiff_snd.prodMk contDiff_snd)).add (ih hgb))

theorem contDiff_segInt {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (segInt g) :=
  contDiff_infty.2 fun m => contDiff_segInt_nat m (contDiff_infty.1 hg m)

/-! ### Regularity for the Volterra system -/

/-- One step of the regularity induction. -/
theorem volterra_step {κ κ' p q : ℝ × ℝ → ℝ} {p₀ q₀ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ContDiff ℝ ∞ κ')
    (hp₀ : ContDiff ℝ ∞ p₀) (hpe : ∀ z, p z = p₀ z.2 + segInt (fun z => κ z * q z.swap) z)
    (hqe : ∀ z, q z = q₀ z.2 + segInt (fun z => κ' z * p z.swap) z) {m : ℕ} (hp : ContDiff ℝ m p)
    (hq : ContDiff ℝ m q) : ContDiff ℝ (m + 1 : ℕ) p := by
  have hsw : ContDiff ℝ m (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  have hκd : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hκm : ContDiff ℝ m κ := contDiff_infty.1 hκ m
  have hκm' : ContDiff ℝ m κ' := contDiff_infty.1 hκ' m
  have hκb : ContDiff ℝ m fun z => fderiv ℝ κ z (0, 1) := contDiff_partial_fst (contDiff_infty.1 hκ (m + 1)) _
  have hg : ContDiff ℝ m fun z => κ z * q z.swap := hκm.mul (hq.comp hsw)
  have hgb : ContDiff ℝ m fun z : ℝ × ℝ => fderiv ℝ κ z (0, 1) * q z.swap + κ z * -(κ' z.swap * p z) :=
    (hκb.mul (hq.comp hsw)).add (hκm.mul ((hκm'.comp hsw).mul hp).neg)
  have hqa : ∀ a b, HasDerivAt (fun x => q (x, b)) (-(κ' (a, b) * p (b, a))) a := by
    intro a b
    have h := (hasDerivAt_segInt_fst (g := fun z => κ' z * p z.swap)
      (hκm'.continuous.mul (hp.continuous.comp continuous_swap)) a b).const_add (q₀ b)
    simp only [hqe]
    exact h
  have hgd : ∀ a b, HasDerivAt (fun x => κ (a, x) * q (a, x).swap)
      (fderiv ℝ κ (a, b) (0, 1) * q (a, b).swap + κ (a, b) * -(κ' (a, b).swap * p (a, b))) b := fun a b =>
    (diag_partial_snd hκd a b).mul (hqa b a)
  have hp₀d : ContDiff ℝ m (deriv p₀) := by
    have h : ContDiff ℝ (m + 1 : ℕ) p₀ := contDiff_infty.1 hp₀ (m + 1)
    exact (contDiff_succ_iff_deriv.1 (by exact_mod_cast h)).2.2
  refine diag_contDiff_succ (fa := fun z => -(κ z * q z.swap))
    (fb := fun z => deriv p₀ z.2 + (κ (z.2, z.2) * q (z.2, z.2) +
      segInt (fun z : ℝ × ℝ => fderiv ℝ κ z (0, 1) * q z.swap + κ z * -(κ' z.swap * p z)) z)) ?_ ?_ hg.neg
      ((hp₀d.comp contDiff_snd).add ((hg.comp (contDiff_snd.prodMk contDiff_snd)).add (contDiff_segInt_nat m hgb)))
  · intro a b
    have he : (fun x => p (x, b)) = fun x => p₀ b + segInt (fun z => κ z * q z.swap) (x, b) := funext fun x => hpe _
    rw [he]
    exact (hasDerivAt_segInt_fst hg.continuous a b).const_add (p₀ b)
  · intro a b
    have he : (fun x => p (a, x)) = fun x => p₀ x + segInt (fun z => κ z * q z.swap) (a, x) := funext fun x => hpe _
    rw [he]
    exact ((hp₀.differentiable (by simp)) b).hasDerivAt.add
      (hasDerivAt_segInt_snd hg.continuous hgb.continuous hgd a b)

theorem volterra_contDiff {κ κ' p q : ℝ × ℝ → ℝ} {p₀ q₀ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ContDiff ℝ ∞ κ')
    (hp₀ : ContDiff ℝ ∞ p₀) (hq₀ : ContDiff ℝ ∞ q₀) (hpe : ∀ z, p z = p₀ z.2 + segInt (fun z => κ z * q z.swap) z)
    (hqe : ∀ z, q z = q₀ z.2 + segInt (fun z => κ' z * p z.swap) z) (hp : Continuous p) (hq : Continuous q) :
    ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q := by
  have h : ∀ m : ℕ, ContDiff ℝ m p ∧ ContDiff ℝ m q := by
    intro m
    induction m with
    | zero => exact ⟨contDiff_zero.2 hp, contDiff_zero.2 hq⟩
    | succ m ih => exact ⟨volterra_step hκ hκ' hp₀ hpe hqe ih.1 ih.2, volterra_step hκ' hκ hq₀ hqe hpe ih.2 ih.1⟩
  exact ⟨contDiff_infty.2 fun m => (h m).1, contDiff_infty.2 fun m => (h m).2⟩

end GasFollowsEuler
