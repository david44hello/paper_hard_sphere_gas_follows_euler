-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

import GasFollowsEuler.Steps.ExpandingRefAux

import Mathlib.Tactic

@[expose] public section

/-!
# Admissible references (Section 9.3)

A reference whose slope is at most a constant times `A(t) = min {ε, 1 / t}` with a small number `ε` that does not depend on
the initial time, for all times `t ≥ 0`. The reference `IsRef` of Part I needs `t₀ ≥ 1`, and its errors are small if `t₀` is
large. Here all errors are small if `ε` is small. The two notions are related by `IsAdmRef.exists_isRef`: on every compact
time interval an admissible reference, translated in time, is a reference of Part I with some constants. These constants are
not uniform, and so this serves only for the statements that some quantity is finite and for identities.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The bound for the slope -/

/-- `A(t) = min {ε, 1 / t}` for `t > 0` and `A(0) = ε`, see `slopeA_eq`. -/
noncomputable def slopeA (ε t : ℝ) : ℝ := ε / max 1 (ε * t)

theorem slopeA_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) : slopeA ε t = min ε (1 / t) := by
  unfold slopeA
  rcases le_total (ε * t) 1 with h | h
  · rw [max_eq_left h, div_one, min_eq_left]
    rw [le_div_iff₀ ht]; exact h
  · rw [max_eq_right h, min_eq_right]
    · field_simp
    · rw [div_le_iff₀ ht]; exact h

theorem slopeA_pos {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < slopeA ε t :=
  div_pos hε (lt_of_lt_of_le one_pos (le_max_left _ _))

theorem slopeA_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) : slopeA ε t ≤ ε :=
  div_le_self hε.le (le_max_left _ _)

theorem slopeA_le_inv {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) : slopeA ε t ≤ 1 / t := by
  rw [slopeA_eq hε ht]; exact min_le_right _ _

theorem slopeA_continuous (ε : ℝ) : Continuous (slopeA ε) := by
  unfold slopeA
  refine continuous_const.div (by fun_prop) fun t => ?_
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

/-! ### Norms in the mass coordinate and the function `𝗋` -/

/-- `sup_y |k(y)|`, with values in `[0, ∞]`. -/
noncomputable def supY (k : ℝ → ℝ) : ℝ≥0∞ := ⨆ y, ENNReal.ofReal |k y|

/-- The norm of `k` in `L²(dy)`, with values in `[0, ∞]`. -/
noncomputable def normY (k : ℝ → ℝ) : ℝ≥0∞ := (∫⁻ y, ENNReal.ofReal (k y ^ 2)) ^ (1 / 2 : ℝ)

/-- `𝗋`, the sum of `𝖺²` and of the absolute values of all second derivatives of `τ̄`, `ū` and `θ̄` in `(t, y)`. Different from the
bound `r` in `IsRef`, the function `𝗋₀` is not a part of it. -/
noncomputable def Ref.rr (R : Ref) (t y : ℝ) : ℝ :=
  R.a t y ^ 2 + Ref.second R.τ t y + Ref.second R.u t y + Ref.second R.θ t y

theorem Ref.second_nonneg' (k : ℝ → ℝ → ℝ) (t y : ℝ) : 0 ≤ Ref.second k t y := by unfold Ref.second; positivity

theorem Ref.rr_nonneg (R : Ref) (t y : ℝ) : 0 ≤ R.rr t y := by
  have h1 := Ref.second_nonneg' R.τ t y
  have h2 := Ref.second_nonneg' R.u t y
  have h3 := Ref.second_nonneg' R.θ t y
  unfold Ref.rr; positivity

/-- The reference with the origin of the time moved to `-s`. -/
def Ref.shift (R : Ref) (s : ℝ) : Ref := ⟨fun t => R.τ (t + s), fun t => R.u (t + s), fun t => R.θ (t + s)⟩

theorem Ref.shift_derivs (R : Ref) (s t y : ℝ) :
    deriv (fun r => (R.shift s).τ r y) t = deriv (fun r => R.τ r y) (t + s) ∧
      deriv (fun r => (R.shift s).θ r y) t = deriv (fun r => R.θ r y) (t + s) ∧
      (R.shift s).r₀ t y = R.r₀ (t + s) y ∧ (R.shift s).rr t y = R.rr (t + s) y := by
  have h1 : ∀ k : ℝ → ℝ, deriv (fun r => k (r + s)) t = deriv k (t + s) := fun k => deriv_comp_add_const k s t
  have h2 : ∀ k : ℝ → ℝ → ℝ, Ref.second (fun r => k (r + s)) t y = Ref.second k (t + s) y := by
    intro k
    unfold Ref.second
    have e1 : (fun r => deriv (fun s' => k (s' + s) y) r) = fun r => deriv (fun s' => k s' y) (r + s) := by
      funext r; exact deriv_comp_add_const (fun s' => k s' y) s r
    rw [e1, deriv_comp_add_const (fun r => deriv (fun s' => k s' y) r) s t,
      deriv_comp_add_const (fun r => deriv (k r) y) s t]
  refine ⟨h1 fun r => R.τ r y, h1 fun r => R.θ r y, ?_, ?_⟩
  · change deriv (fun r => R.u (r + s) y) t + deriv (R.pres (t + s)) y = _
    rw [h1 fun r => R.u r y]; rfl
  · unfold Ref.rr
    rw [show Ref.second (R.shift s).τ t y = _ from h2 R.τ, show Ref.second (R.shift s).u t y = _ from h2 R.u,
      show Ref.second (R.shift s).θ t y = _ from h2 R.θ]
    rfl

/-! ### Admissible references -/

/-- *The list* in Section 9.3: a compact set `𝖪` of states, here a box with specific volume and temperature in `[m, B]` and velocity
in `[-B, B]`, the number `ϖ`, and the constants `C_*` and `C_{*,l}`. -/
structure RefList where
  m : ℝ
  B : ℝ
  ϖ : ℝ
  C : ℝ
  Cl : ℝ → ℝ

/-- The numbers in the list are admissible. -/
structure RefList.Good (c : RefList) : Prop where
  m_pos : 0 < c.m
  m_le : c.m ≤ 1
  one_le_B : 1 ≤ c.B
  ϖ_pos : 0 < c.ϖ
  ϖ_le : c.ϖ ≤ 1
  one_le_C : 1 ≤ c.C
  Cl_nonneg : ∀ l, 0 ≤ c.Cl l

/-- The condition (H1) for the times in `J`: it holds for the smooth wave. -/
structure RefH1 (C ε : ℝ) (J : Set ℝ) (R : Ref) : Prop where
  slope : ∀ t ∈ J, ∀ y, R.rr t y ≤ C * ε * R.a t y
  sup : ∀ t ∈ J, ∀ y, R.rr t y ≤ C * slopeA ε t ^ (3 / 2 : ℝ)
  norm : ∀ t ∈ J, normY (R.rr t) ≤ ENNReal.ofReal (C * slopeA ε t ^ (5 / 4 : ℝ))

/-- The condition (H2) for the times in `J`: it holds for expanding flows. -/
structure RefH2 (C ϖ ε : ℝ) (J : Set ℝ) (R : Ref) : Prop where
  slope : ∀ t ∈ J, ∀ y, R.rr t y ^ 2 ≤ C * ε ^ 3 * R.a t y
  time : ∀ t ∈ J, t ≤ (ε ^ 2)⁻¹
  int : (∫⁻ t in J, (supY (R.rr t) + normY (R.rr t))) ≤ ENNReal.ofReal (C * ε ^ (ϖ / 2))

/-- **An admissible reference** with the slope `ε` for the times in `J` (Section 9.3). In the paper `J = [0, T_r)`, here `J` is any
interval of times `t ≥ 0`. The three equations are (6.3), where the equation for the velocity is the definition of `𝗋₀`. -/
structure IsAdmRef (c : RefList) (δ₁ ε : ℝ) (J : Set ℝ) (R : Ref) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  conn : J.OrdConnected
  nonneg : ∀ t ∈ J, 0 ≤ t
  smooth_τ : ∀ t ∈ J, ∀ y, ContDiffAt ℝ 2 (Function.uncurry R.τ) (t, y)
  smooth_u : ∀ t ∈ J, ∀ y, ContDiffAt ℝ 2 (Function.uncurry R.u) (t, y)
  smooth_θ : ∀ t ∈ J, ∀ y, ContDiffAt ℝ 2 (Function.uncurry R.θ) (t, y)
  box_τ : ∀ t ∈ J, ∀ y, c.m ≤ R.τ t y ∧ R.τ t y ≤ c.B
  box_u : ∀ t ∈ J, ∀ y, |R.u t y| ≤ c.B
  box_θ : ∀ t ∈ J, ∀ y, c.m ≤ R.θ t y ∧ R.θ t y ≤ c.B
  entropy : ∃ sb : ℝ, ∀ t ∈ J, ∀ y, R.ent t y = sb
  mass : ∀ t ∈ J, ∀ y, deriv (fun s => R.τ s y) t = R.a t y
  energy : ∀ t ∈ J, ∀ y, deriv (fun s => R.θ s y) t = -(2 / 3) * R.pres t y * R.a t y
  a_nonneg : ∀ t ∈ J, ∀ y, 0 ≤ R.a t y
  a_le : ∀ t ∈ J, ∀ y, R.a t y ≤ c.C * slopeA ε t
  slopes : ∀ t ∈ J, ∀ y, |deriv (R.τ t) y| + |R.b t y| + |R.r₀ t y| ≤ c.C * R.a t y
  a_int : ∀ t ∈ J, ∀ l ≥ 1, (∫⁻ y, ENNReal.ofReal (R.a t y ^ l)) ≤ ENNReal.ofReal (c.Cl l * slopeA ε t ^ (l - 1))
  rr_le : ∀ t ∈ J, ∀ y, R.rr t y ≤ c.C
  rr_int : ∀ t ∈ J, (∫⁻ y, ENNReal.ofReal (R.rr t y)) ≤ ENNReal.ofReal c.C
  cond : RefH1 c.C ε J R ∨ RefH2 c.C c.ϖ ε J R
  r₀_norm : (∫⁻ t in J, normY (R.r₀ t)) ≤ ENNReal.ofReal (c.C * ε ^ (-(1 / 2) : ℝ))
  r₀_sup : (∫⁻ t in J, supY (R.r₀ t)) ≤ ENNReal.ofReal δ₁

/-- What the pointwise bounds of Section 10 use of the reference near one point `(t, y)`: the equations and the bounds (a) at this
point, and `𝗋² ≤ C ε 𝖺`, which follows from (H1) and from (H2). Nothing is supposed about other points, so that Section 12 can use
the pointwise bounds for the two waves beside a contact discontinuity. -/
structure AdmAt (c : RefList) (ε : ℝ) (R : Ref) (t y : ℝ) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  t_nonneg : 0 ≤ t
  smooth_τ : ContDiffAt ℝ 2 (Function.uncurry R.τ) (t, y)
  smooth_u : ContDiffAt ℝ 2 (Function.uncurry R.u) (t, y)
  smooth_θ : ContDiffAt ℝ 2 (Function.uncurry R.θ) (t, y)
  box_τ : c.m ≤ R.τ t y ∧ R.τ t y ≤ c.B
  box_u : |R.u t y| ≤ c.B
  box_θ : c.m ≤ R.θ t y ∧ R.θ t y ≤ c.B
  mass : deriv (fun s => R.τ s y) t = R.a t y
  energy : deriv (fun s => R.θ s y) t = -(2 / 3) * R.pres t y * R.a t y
  a_nonneg : 0 ≤ R.a t y
  a_le : R.a t y ≤ c.C * slopeA ε t
  slopes : |deriv (R.τ t) y| + |R.b t y| + |R.r₀ t y| ≤ c.C * R.a t y
  rr_sq : R.rr t y ^ 2 ≤ c.C ^ 3 * ε * R.a t y

namespace IsAdmRef

variable {c : RefList} {δ₁ ε : ℝ} {J : Set ℝ} {R : Ref}

/-- A part of the time interval. -/
theorem mono (h : IsAdmRef c δ₁ ε J R) {J' : Set ℝ} (hJ : J' ⊆ J) (hc : J'.OrdConnected) : IsAdmRef c δ₁ ε J' R where
  ε_pos := h.ε_pos
  ε_le := h.ε_le
  conn := hc
  nonneg := fun t ht => h.nonneg t (hJ ht)
  smooth_τ := fun t ht => h.smooth_τ t (hJ ht)
  smooth_u := fun t ht => h.smooth_u t (hJ ht)
  smooth_θ := fun t ht => h.smooth_θ t (hJ ht)
  box_τ := fun t ht => h.box_τ t (hJ ht)
  box_u := fun t ht => h.box_u t (hJ ht)
  box_θ := fun t ht => h.box_θ t (hJ ht)
  entropy := by
    obtain ⟨sb, hs⟩ := h.entropy
    exact ⟨sb, fun t ht => hs t (hJ ht)⟩
  mass := fun t ht => h.mass t (hJ ht)
  energy := fun t ht => h.energy t (hJ ht)
  a_nonneg := fun t ht => h.a_nonneg t (hJ ht)
  a_le := fun t ht => h.a_le t (hJ ht)
  slopes := fun t ht => h.slopes t (hJ ht)
  a_int := fun t ht => h.a_int t (hJ ht)
  rr_le := fun t ht => h.rr_le t (hJ ht)
  rr_int := fun t ht => h.rr_int t (hJ ht)
  cond := by
    rcases h.cond with h1 | h2
    · exact Or.inl ⟨fun t ht => h1.slope t (hJ ht), fun t ht => h1.sup t (hJ ht), fun t ht => h1.norm t (hJ ht)⟩
    · exact Or.inr ⟨fun t ht => h2.slope t (hJ ht), fun t ht => h2.time t (hJ ht), (lintegral_mono_set hJ).trans h2.int⟩
  r₀_norm := (lintegral_mono_set hJ).trans h.r₀_norm
  r₀_sup := (lintegral_mono_set hJ).trans h.r₀_sup

/-- A larger bound for the integral of `sup |𝗋₀|`. -/
theorem mono_δ (h : IsAdmRef c δ₁ ε J R) {δ : ℝ} (hδ : δ₁ ≤ δ) : IsAdmRef c δ ε J R :=
  { h with r₀_sup := h.r₀_sup.trans (ENNReal.ofReal_le_ofReal hδ) }

/-- `𝗋 ≤ C ε^{1/2} 𝖺^{1/2}` in both cases. In particular `𝗋 = 0` where `𝖺 = 0`. -/
theorem rr_sq_le (h : IsAdmRef c δ₁ ε J R) (hc : c.Good) {t : ℝ} (ht : t ∈ J) (y : ℝ) :
    R.rr t y ^ 2 ≤ c.C ^ 3 * ε * R.a t y := by
  have hC := hc.one_le_C
  have hC0 : 0 < c.C := by linarith
  have ha := h.a_nonneg t ht y
  have hε := h.ε_pos
  have hr := R.rr_nonneg t y
  rcases h.cond with h1 | h2
  · have e1 := h1.slope t ht y
    have e2 := h.rr_le t ht y
    calc R.rr t y ^ 2 = R.rr t y * R.rr t y := sq _
      _ ≤ c.C * (c.C * ε * R.a t y) := mul_le_mul e2 e1 hr hC0.le
      _ = c.C ^ 2 * (ε * R.a t y) := by ring
      _ ≤ c.C ^ 3 * (ε * R.a t y) := by
          have : c.C ^ 2 ≤ c.C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
          gcongr
      _ = _ := by ring
  · refine (h2.slope t ht y).trans ?_
    have e1 : ε ^ 3 ≤ ε := by
      calc ε ^ 3 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le h.ε_le (by norm_num)
        _ = ε := pow_one _
    have e2 : c.C ≤ c.C ^ 3 := le_self_pow₀ hC (by norm_num)
    gcongr

/-- An admissible reference has the properties `AdmAt` at every point. -/
theorem admAt (h : IsAdmRef c δ₁ ε J R) (hc : c.Good) {t : ℝ} (ht : t ∈ J) (y : ℝ) : AdmAt c ε R t y where
  ε_pos := h.ε_pos
  ε_le := h.ε_le
  t_nonneg := h.nonneg t ht
  smooth_τ := h.smooth_τ t ht y
  smooth_u := h.smooth_u t ht y
  smooth_θ := h.smooth_θ t ht y
  box_τ := h.box_τ t ht y
  box_u := h.box_u t ht y
  box_θ := h.box_θ t ht y
  mass := h.mass t ht y
  energy := h.energy t ht y
  a_nonneg := h.a_nonneg t ht y
  a_le := h.a_le t ht y
  slopes := h.slopes t ht y
  rr_sq := h.rr_sq_le hc ht y

/-- The number `𝖻(t)` in (10.3): `𝗋² ≤ 𝖻 𝖺` with `𝖻 = C ε A^{3/2}` for (H1) and `𝖻 = C ε³` for (H2). -/
theorem exists_bsup (h : IsAdmRef c δ₁ ε J R) (hc : c.Good) :
    (∀ t ∈ J, ∀ y, R.rr t y ^ 2 ≤ c.C ^ 2 * ε * slopeA ε t ^ (3 / 2 : ℝ) * R.a t y) ∨
      ((∀ t ∈ J, ∀ y, R.rr t y ^ 2 ≤ c.C * ε ^ 3 * R.a t y) ∧ ∀ t ∈ J, ε ^ 2 ≤ slopeA ε t) := by
  have hC0 : 0 < c.C := by linarith [hc.one_le_C]
  have hε := h.ε_pos
  rcases h.cond with h1 | h2
  · refine Or.inl fun t ht y => ?_
    have hA : 0 ≤ slopeA ε t ^ (3 / 2 : ℝ) := Real.rpow_nonneg (slopeA_pos hε t).le _
    calc R.rr t y ^ 2 = R.rr t y * R.rr t y := sq _
      _ ≤ (c.C * slopeA ε t ^ (3 / 2 : ℝ)) * (c.C * ε * R.a t y) :=
          mul_le_mul (h1.sup t ht y) (h1.slope t ht y) (R.rr_nonneg t y) (by positivity)
      _ = _ := by ring
  · refine Or.inr ⟨h2.slope, fun t ht => ?_⟩
    have h3 := h2.time t ht
    have h4 : (0 : ℝ) < max 1 (ε * t) := lt_of_lt_of_le one_pos (le_max_left _ _)
    unfold slopeA
    rw [le_div_iff₀ h4]
    have h5 : ε * max 1 (ε * t) ≤ 1 := by
      rw [mul_max_of_nonneg _ _ hε.le]
      refine max_le (by simpa using h.ε_le) ?_
      have h6 : ε ^ 2 * t ≤ ε ^ 2 * (ε ^ 2)⁻¹ := by gcongr
      rw [mul_inv_cancel₀ (by positivity)] at h6
      linarith
    calc ε ^ 2 * max 1 (ε * t) = ε * (ε * max 1 (ε * t)) := by ring
      _ ≤ ε * 1 := by gcongr
      _ = ε := mul_one _

theorem continuousOn_a (h : IsAdmRef c δ₁ ε J R) : ContinuousOn (Function.uncurry R.a) (J ×ˢ univ) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  exact (XRef.continuousAt_dy (k := R.u) (q := (t, y)) (h.smooth_u t ht y)).continuousWithinAt

/-- The functions of `(t, y)` in the definition are continuous on `J × ℝ`. -/
theorem continuousOn_rr (h : IsAdmRef c δ₁ ε J R) : ContinuousOn (Function.uncurry R.rr) (J ×ˢ univ) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have h1 := XRef.continuousAt_dy (k := R.u) (q := (t, y)) (h.smooth_u t ht y)
  have h2 := XRef.continuousAt_second (k := R.τ) (q := (t, y)) (h.smooth_τ t ht y)
  have h3 := XRef.continuousAt_second (k := R.u) (q := (t, y)) (h.smooth_u t ht y)
  have h4 := XRef.continuousAt_second (k := R.θ) (q := (t, y)) (h.smooth_θ t ht y)
  exact ((((h1.pow 2).add h2).add h3).add h4).continuousWithinAt

theorem continuousOn_r₀ (h : IsAdmRef c δ₁ ε J R) (hc : c.Good) : ContinuousOn (Function.uncurry R.r₀) (J ×ˢ univ) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have hτ : R.τ t y ≠ 0 := (hc.m_pos.trans_le (h.box_τ t ht y).1).ne'
  have hp : ContDiffAt ℝ 2 (Function.uncurry R.pres) (t, y) := (h.smooth_θ t ht y).div (h.smooth_τ t ht y) hτ
  have h1 := XRef.continuousAt_dy (k := R.pres) (q := (t, y)) hp
  have h2 : ContinuousAt (fun q : ℝ × ℝ => deriv (fun s => R.u s q.2) q.1) (t, y) := by
    have hk := h.smooth_u t ht y
    have hev : ∀ᶠ p in 𝓝 (t, y), ContDiffAt ℝ 2 (Function.uncurry R.u) p := hk.eventually (by simp)
    have key : (fun p : ℝ × ℝ => deriv (fun s => R.u s p.2) p.1) =ᶠ[𝓝 (t, y)]
        fun p => fderiv ℝ (Function.uncurry R.u) p (1, 0) := by
      filter_upwards [hev] with p hp using (XRef.continuousAt_partials (by norm_num) hp).1.deriv
    refine ContinuousAt.congr ?_ key.symm
    exact ((hk.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
  exact (h2.add h1).continuousWithinAt

/-- The supremum over `y` is a measurable function of the time. -/
theorem measurable_supY {k : ℝ → ℝ → ℝ} (hJ : MeasurableSet J) (hk : ContinuousOn (Function.uncurry k) (J ×ˢ univ)) :
    Measurable (J.indicator fun t => supY (k t)) := by
  classical
  have h1 : (J.indicator fun t => supY (k t)) = fun t => ⨆ q : ℚ, J.indicator (fun t => ENNReal.ofReal |k t q|) t := by
    funext t
    by_cases ht : t ∈ J
    · simp only [indicator_of_mem ht]
      have hc : Continuous (k t) := by
        rw [continuous_iff_continuousAt]
        intro y
        have h2 : ContinuousOn (fun y => Function.uncurry k (t, y)) univ :=
          hk.comp (by fun_prop) fun y _ => ⟨ht, mem_univ _⟩
        exact h2.continuousAt univ_mem
      refine le_antisymm (iSup_le fun y => ?_) (iSup_le fun q => le_iSup (fun y => ENNReal.ofReal |k t y|) (q : ℝ))
      refine Rat.denseRange_cast.induction_on
        (p := fun y => ENNReal.ofReal |k t y| ≤ ⨆ q : ℚ, ENNReal.ofReal |k t q|) y ?_ fun q =>
          le_iSup (fun q : ℚ => ENNReal.ofReal |k t q|) q
      exact isClosed_le (ENNReal.continuous_ofReal.comp hc.abs) continuous_const
    · simp [indicator_of_notMem ht]
  rw [h1]
  refine Measurable.iSup fun q => ?_
  have h3 : ContinuousOn (fun t => ENNReal.ofReal |k t q|) J := by
    refine ENNReal.continuous_ofReal.comp_continuousOn (ContinuousOn.abs ?_)
    exact hk.comp (f := fun t => (t, (q : ℝ))) (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩
  have h4 := h3.measurable_piecewise (g := fun _ => (0 : ℝ≥0∞)) continuousOn_const hJ
  convert h4 using 1
  funext t
  by_cases ht : t ∈ J
  · rw [indicator_of_mem ht, piecewise_eq_of_mem _ _ _ ht]
  · rw [indicator_of_notMem ht, piecewise_eq_of_notMem _ _ _ ht]

theorem measurable_normY {k : ℝ → ℝ → ℝ} (hJ : MeasurableSet J) (hk : ContinuousOn (Function.uncurry k) (J ×ˢ univ)) :
    Measurable (J.indicator fun t => normY (k t)) := by
  classical
  have h3 : ContinuousOn (fun q : ℝ × ℝ => ENNReal.ofReal (k q.1 q.2 ^ 2)) (J ×ˢ univ) :=
    ENNReal.continuous_ofReal.comp_continuousOn (hk.pow 2)
  have h4 := h3.measurable_piecewise (g := fun _ => (0 : ℝ≥0∞)) continuousOn_const (hJ.prod MeasurableSet.univ)
  have h5 := (h4.lintegral_prod_right' (ν := (volume : Measure ℝ))).pow_const (1 / 2 : ℝ)
  convert h5 using 1
  funext t
  by_cases ht : t ∈ J
  · rw [indicator_of_mem ht]
    unfold normY
    congr 1
    refine lintegral_congr fun y => ?_
    rw [piecewise_eq_of_mem _ _ _ (show ((t, y) : ℝ × ℝ) ∈ J ×ˢ (univ : Set ℝ) from ⟨ht, mem_univ _⟩)]
  · rw [indicator_of_notMem ht]
    have : ∀ y, (J ×ˢ (univ : Set ℝ)).piecewise (fun q : ℝ × ℝ => ENNReal.ofReal (k q.1 q.2 ^ 2)) (fun _ => 0) (t, y) = 0 :=
      fun y => piecewise_eq_of_notMem _ _ _ fun h => ht h.1
    simp [this]

/-- **The relation to Part I.** On a compact time interval `[t₀, T]` an admissible reference, with the time counted from `t₀ - 1` on,
is a reference `IsRef` with some constants. They may depend on the reference and on the interval. So the lemmas of Part I
that have no quantitative content (the balance of the entropy with a cut-off, the crude bound) hold for `R` too. -/
theorem exists_isRef (h : IsAdmRef c δ₁ ε J R) (hc : c.Good) {t₀ T : ℝ} (hT : t₀ ≤ T) (hJ : Icc t₀ T ⊆ J) :
    ∃ c' : RefConst, c'.Good ∧ ∃ A r : ℝ → ℝ → ℝ, IsRef c' 1 (T - t₀ + 1) (R.shift (t₀ - 1)) A r := by
  classical
  have hC := hc.one_le_C
  have hC0 : 0 < c.C := by linarith
  set σ := t₀ - 1 with hσ
  set D := T - t₀ + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  have hD0 : 0 < D := by linarith
  have hmem : ∀ t ∈ Icc 1 D, t + σ ∈ Icc t₀ T := fun t ht =>
    ⟨by rw [hσ]; linarith [ht.1], by have := ht.2; rw [hD] at this; rw [hσ]; linarith⟩
  have hJ' : ∀ t ∈ Icc 1 D, t + σ ∈ J := fun t ht => hJ (hmem t ht)
  set M := c.C + c.C * c.C with hM
  set K := c.C + c.C * c.Cl 1 with hK
  have hM0 : 0 < M := by rw [hM]; positivity
  have hCl1 := hc.Cl_nonneg 1
  have hK0 : 0 < K := by rw [hK]; positivity
  have hsl : ∀ t, slopeA ε t ≤ 1 := fun t => (slopeA_le h.ε_pos t).trans h.ε_le
  have ha1 : ∀ s ∈ J, ∀ y, R.a s y ≤ c.C := fun s hs y =>
    (h.a_le s hs y).trans (by have := hsl s; nlinarith)
  have hr₀ : ∀ s ∈ J, ∀ y, |R.r₀ s y| ≤ c.C * R.a s y := fun s hs y => by
    have := h.slopes s hs y
    linarith [abs_nonneg (deriv (R.τ s) y), abs_nonneg (R.b s y)]
  -- the functions `A` and `r`
  set S : Set (ℝ × ℝ) := Icc 1 D ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hcomp : ∀ {k : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry k) (J ×ˢ univ) →
      ContinuousOn (fun q : ℝ × ℝ => k (q.1 + σ) q.2) S := fun hk =>
    hk.comp (f := fun q : ℝ × ℝ => (q.1 + σ, q.2)) (by fun_prop) fun q hq => ⟨hJ' _ hq.1, mem_univ _⟩
  let A : ℝ → ℝ → ℝ := fun t y => S.piecewise (fun q : ℝ × ℝ => R.a (q.1 + σ) q.2) (fun _ => 0) (t, y)
  let r : ℝ → ℝ → ℝ := fun t y => S.piecewise (fun q : ℝ × ℝ => R.rr (q.1 + σ) q.2 + |R.r₀ (q.1 + σ) q.2|) (fun _ => 0) (t, y)
  have hA : ∀ t ∈ Icc 1 D, ∀ y, A t y = R.a (t + σ) y := fun t ht y =>
    piecewise_eq_of_mem _ _ _ (show ((t, y) : ℝ × ℝ) ∈ S from ⟨ht, mem_univ _⟩)
  have hr : ∀ t ∈ Icc 1 D, ∀ y, r t y = R.rr (t + σ) y + |R.r₀ (t + σ) y| := fun t ht y =>
    piecewise_eq_of_mem _ _ _ (show ((t, y) : ℝ × ℝ) ∈ S from ⟨ht, mem_univ _⟩)
  have hrM : ∀ t ∈ Icc 1 D, ∀ y, r t y ≤ M := fun t ht y => by
    rw [hr t ht y, hM]
    have e1 := h.rr_le _ (hJ' t ht) y
    have e2 := hr₀ _ (hJ' t ht) y
    have e3 := mul_le_mul_of_nonneg_left (ha1 _ (hJ' t ht) y) hC0.le
    linarith
  have hr0 : ∀ t ∈ Icc 1 D, ∀ y, 0 ≤ r t y := fun t ht y => by
    rw [hr t ht y]; exact add_nonneg (R.rr_nonneg _ _) (abs_nonneg _)
  have hrK : ∀ t ∈ Icc 1 D, (∫⁻ y, ENNReal.ofReal (r t y)) ≤ ENNReal.ofReal K := by
    intro t ht
    have e1 := h.rr_int _ (hJ' t ht)
    have e2 := h.a_int _ (hJ' t ht) 1 le_rfl
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at e2
    calc (∫⁻ y, ENNReal.ofReal (r t y))
        ≤ ∫⁻ y, (ENNReal.ofReal (R.rr (t + σ) y) + ENNReal.ofReal c.C * ENNReal.ofReal (R.a (t + σ) y)) := by
          refine lintegral_mono fun y => ?_
          rw [hr t ht y, ← ENNReal.ofReal_mul hC0.le, ← ENNReal.ofReal_add (R.rr_nonneg _ _)
            (mul_nonneg hC0.le (h.a_nonneg _ (hJ' t ht) y))]
          exact ENNReal.ofReal_le_ofReal (by linarith [hr₀ _ (hJ' t ht) y])
      _ = (∫⁻ y, ENNReal.ofReal (R.rr (t + σ) y)) + ENNReal.ofReal c.C * ∫⁻ y, ENNReal.ofReal (R.a (t + σ) y) := by
          have hm : Measurable fun y => ENNReal.ofReal (R.a (t + σ) y) := by
            have h2 : ContinuousOn (fun y => Function.uncurry R.a (t + σ, y)) univ :=
              h.continuousOn_a.comp (by fun_prop) fun y _ => ⟨hJ' t ht, mem_univ _⟩
            exact (continuousOn_univ.1 h2).measurable.ennreal_ofReal
          rw [lintegral_add_right _ (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal c.C + ENNReal.ofReal c.C * ENNReal.ofReal (c.Cl 1) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hC0.le, ← ENNReal.ofReal_add hC0.le (by positivity), hK]
  let Cc : ℝ := (1 + c.C) * D + M * D + K
  have hCc : (1 + c.C) * D + M * D + K = Cc := rfl
  have q1 : 0 < c.C * D := by positivity
  have q2 : 0 < M * D := by positivity
  have hMD : M ≤ M * D := le_mul_of_one_le_right hM0.le hD1
  have hCD : 1 + c.C ≤ (1 + c.C) * D := le_mul_of_one_le_right (by linarith) hD1
  let Cl' : ℝ → ℝ := fun l => c.Cl l * D ^ (l - 1) + (M ^ (l - 1) * K) ^ (1 / l) * D
  have hCl'1 : ∀ l, c.Cl l * D ^ (l - 1) ≤ Cl' l := fun l => le_add_of_nonneg_right (by positivity)
  have hCl'2 : ∀ l, (M ^ (l - 1) * K) ^ (1 / l) * D ≤ Cl' l := fun l =>
    le_add_of_nonneg_left (mul_nonneg (hc.Cl_nonneg l) (by positivity))
  have hvol : volume (Icc 1 D) = ENNReal.ofReal (D - 1) := Real.volume_Icc
  refine ⟨⟨c.m, c.B, Cc, 1, 2, Cl'⟩, ⟨hc.m_pos, hc.m_le, hc.one_le_B, by change 1 ≤ Cc; rw [← hCc]; linarith, one_pos,
    by norm_num, fun l => le_trans (mul_nonneg (hc.Cl_nonneg l) (by positivity)) (hCl'1 l)⟩, A, r, ?_⟩
  have hsm : ∀ {k : ℝ → ℝ → ℝ}, (∀ t ∈ J, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) → ∀ t ∈ Icc 1 D, ∀ y,
      ContDiffAt ℝ 2 (Function.uncurry fun t => k (t + σ)) (t, y) := fun {k} hk t ht y =>
    ContDiffAt.comp (g := Function.uncurry k) (f := fun q : ℝ × ℝ => ((q.1 + σ, q.2) : ℝ × ℝ)) (t, y)
      (hk _ (hJ' t ht) y) (by fun_prop)
  exact
    { smooth_τ := hsm h.smooth_τ
      smooth_u := hsm h.smooth_u
      smooth_θ := hsm h.smooth_θ
      box_τ := fun t ht y => h.box_τ _ (hJ' t ht) y
      box_u := fun t ht y => h.box_u _ (hJ' t ht) y
      box_θ := fun t ht y => h.box_θ _ (hJ' t ht) y
      mass := fun t ht y => ((R.shift_derivs σ t y).1).trans (h.mass _ (hJ' t ht) y)
      energy := fun t ht y => ((R.shift_derivs σ t y).2.1).trans (h.energy _ (hJ' t ht) y)
      A_meas := (hcomp h.continuousOn_a).measurable_piecewise continuousOn_const hSm
      A_nonneg := fun t ht y => by rw [hA t ht y]; exact h.a_nonneg _ (hJ' t ht) y
      slopes := fun t ht y => by
        rw [hA t ht y]
        have e1 := h.slopes _ (hJ' t ht) y
        have e2 := h.a_nonneg _ (hJ' t ht) y
        have e3 : |(R.shift σ).a t y| = R.a (t + σ) y := abs_of_nonneg e2
        have e4 : (1 + c.C) * R.a (t + σ) y ≤ Cc * R.a (t + σ) y := by
          refine mul_le_mul_of_nonneg_right ?_ e2
          rw [← hCc]; linarith
        rw [e3]
        change R.a (t + σ) y + |deriv (R.τ (t + σ)) y| + |R.b (t + σ) y| ≤ Cc * R.a (t + σ) y
        linarith [abs_nonneg (R.r₀ (t + σ) y)]
      A_le := fun t ht y => by
        have ht0 : 0 < t := by linarith [ht.1]
        rw [hA t ht y, le_div_iff₀ ht0]
        change _ ≤ Cc
        have e1 := ha1 _ (hJ' t ht) y
        have e2 : R.a (t + σ) y * t ≤ c.C * D := mul_le_mul e1 ht.2 ht0.le hC0.le
        rw [← hCc]; nlinarith
      A_int := fun t ht l hl => by
        have ht0 : 0 < t := by linarith [ht.1]
        have e0 : (∫⁻ y, ENNReal.ofReal (A t y ^ l)) = ∫⁻ y, ENNReal.ofReal (R.a (t + σ) y ^ l) :=
          lintegral_congr fun y => by rw [hA t ht y]
        rw [e0]
        refine (h.a_int _ (hJ' t ht) l hl).trans (ENNReal.ofReal_le_ofReal ?_)
        change _ ≤ Cl' l * t ^ (1 - l)
        have e1 : slopeA ε (t + σ) ^ (l - 1) ≤ 1 :=
          Real.rpow_le_one (slopeA_pos h.ε_pos _).le (hsl _) (by linarith)
        have e2 : 1 ≤ D ^ (l - 1) * t ^ (1 - l) := by
          rw [show (1 : ℝ) - l = -(l - 1) by ring, Real.rpow_neg ht0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact Real.rpow_le_rpow ht0.le ht.2 (by linarith)
        calc c.Cl l * slopeA ε (t + σ) ^ (l - 1) ≤ c.Cl l * 1 := mul_le_mul_of_nonneg_left e1 (hc.Cl_nonneg l)
          _ ≤ c.Cl l * (D ^ (l - 1) * t ^ (1 - l)) := mul_le_mul_of_nonneg_left e2 (hc.Cl_nonneg l)
          _ = c.Cl l * D ^ (l - 1) * t ^ (1 - l) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hCl'1 l) (by positivity)
      r_meas := ((hcomp h.continuousOn_rr).add (hcomp (h.continuousOn_r₀ hc)).abs).measurable_piecewise continuousOn_const hSm
      r_lower := fun t ht y => by
        obtain ⟨-, -, e3, e4⟩ := R.shift_derivs σ t y
        rw [hr t ht y, hA t ht y, e3, ← e4]
        unfold Ref.rr
        change _ ≤ R.a (t + σ) y ^ 2 + _ + _ + _ + _
        linarith
      r₀_le := fun t ht y => by
        obtain ⟨-, -, e3, -⟩ := R.shift_derivs σ t y
        rw [e3, hA t ht y]
        refine (hr₀ _ (hJ' t ht) y).trans (mul_le_mul_of_nonneg_right ?_ (h.a_nonneg _ (hJ' t ht) y))
        change _ ≤ Cc
        rw [← hCc]; linarith
      r_le := fun t ht y => (hrM t ht y).trans (by change _ ≤ Cc; rw [← hCc]; linarith)
      r_int₁ := fun t ht => (hrK t ht).trans (ENNReal.ofReal_le_ofReal (by change _ ≤ Cc; rw [← hCc]; linarith))
      r_sup := by
        refine ⟨fun _ => M, measurable_const, hrM, ?_⟩
        rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul hM0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        change _ ≤ Cc * (1 : ℝ) ^ (-1 : ℝ)
        rw [Real.one_rpow, mul_one, ← hCc]
        nlinarith
      r_int := fun l hl => by
        have hl2 : (2 : ℝ) ≤ l := hl
        have hl0 : 0 < l := by linarith
        have e1 : ∀ t ∈ Icc 1 D, (∫⁻ y, ENNReal.ofReal (r t y ^ l)) ^ (1 / l) ≤ ENNReal.ofReal ((M ^ (l - 1) * K) ^ (1 / l)) := by
          intro t ht
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          calc (∫⁻ y, ENNReal.ofReal (r t y ^ l)) ≤ ∫⁻ y, ENNReal.ofReal (M ^ (l - 1)) * ENNReal.ofReal (r t y) := by
                refine lintegral_mono fun y => ?_
                rw [← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                have e2 := hr0 t ht y
                calc r t y ^ l = r t y ^ (l - 1) * r t y := by
                      rw [← Real.rpow_add_one' e2 (by linarith)]; congr 1; ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow e2 (hrM t ht y) (by linarith)) e2
            _ = ENNReal.ofReal (M ^ (l - 1)) * ∫⁻ y, ENNReal.ofReal (r t y) :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (M ^ (l - 1)) * ENNReal.ofReal K := by gcongr; exact hrK t ht
            _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
        calc _ ≤ ∫⁻ _ in Icc 1 D, ENNReal.ofReal ((M ^ (l - 1) * K) ^ (1 / l)) :=
              setLIntegral_mono' measurableSet_Icc e1
          _ = ENNReal.ofReal ((M ^ (l - 1) * K) ^ (1 / l) * (D - 1)) := by
              rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ _ := by
              refine ENNReal.ofReal_le_ofReal ?_
              change _ ≤ Cl' l * (1 : ℝ) ^ (-1 : ℝ)
              rw [Real.one_rpow, mul_one]
              refine le_trans ?_ (hCl'2 l)
              have : 0 ≤ (M ^ (l - 1) * K) ^ (1 / l) := by positivity
              nlinarith }

end IsAdmRef

end GasFollowsEuler
