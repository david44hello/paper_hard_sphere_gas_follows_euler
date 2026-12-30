-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxG

@[expose] public section

/-!
# The flow as a function of `x`: the equations of Euler and the comparison with the centered wave
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-- `X(t, y)` is the point with the mass coordinate `y`, and `Y(t, ·)` is its inverse function. -/
structure XSol (K₀ δ : ℝ) (r s X Y : ℝ → ℝ → ℝ) : Prop where
  base : X 0 0 = 0
  sX : SmO δ X
  sY : SmO δ Y
  Xt : ∀ t > -δ, ∀ y, HasDerivAt (fun t' => X t' y) ((expRef K₀ r s).u t y) t
  Xy : ∀ t > -δ, ∀ y, HasDerivAt (X t) ((expRef K₀ r s).τ t y) y
  XY : ∀ t > -δ, ∀ x, X t (Y t x) = x
  YX : ∀ t > -δ, ∀ y, Y t (X t y) = y
  Yx : ∀ t > -δ, ∀ x, HasDerivAt (Y t) ((expRef K₀ r s).τ t (Y t x))⁻¹ x

theorem SmO.comp_Y {δ : ℝ} {k Y : ℝ → ℝ → ℝ} (hk : SmO δ k) (hY : SmO δ Y) : SmO δ fun t x => k t (Y t x) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (q.1, Function.uncurry Y q)) (Ioi (-δ) ×ˢ univ) :=
    contDiffOn_fst.prodMk hY
  exact ContDiffOn.comp (g := Function.uncurry k) hk h1 fun q hq => ⟨hq.1, mem_univ _⟩

section

variable {F : ℝ → ℝ} {c₀ V K₀ a b L δ : ℝ} {r s : ℝ → ℝ → ℝ} {A B : State}

theorem ExpSol.τ_bounds (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    (K₀ * b ^ 3)⁻¹ ≤ (expRef K₀ r s).τ t y ∧ (expRef K₀ r s).τ t y ≤ (K₀ * a ^ 3)⁻¹ := by
  have hc := h.rangeT t ht y
  have ha := h.a_pos
  have hK := h.K_pos
  have hc0 := ha.trans hc.1
  have h1 := hc.1.le
  have h2 := hc.2.le
  simp only [expRef]
  constructor <;> gcongr

theorem ExpSol.b_pos (h : ExpSol F c₀ V K₀ a b L δ r s) : 0 < b := h.a_pos.trans ((h.range 0 0).1.trans (h.range 0 0).2)

theorem ExpSol.exists_X (h : ExpSol F c₀ V K₀ a b L δ r s) : ∃ X Y : ℝ → ℝ → ℝ, XSol K₀ δ r s X Y := by
  obtain ⟨X, h1, h2, h3, h4⟩ := exists_potential h.δ_pos h.smooth_u h.smooth_τ fun t ht y => by
    rw [(h.derivs ht y).2.2.2.1.deriv, (h.derivs ht y).1.deriv]
  have hb := h.b_pos
  have hK := h.K_pos
  obtain ⟨Y, h5, h6, h7, h8⟩ := exists_inverse (m := (K₀ * b ^ 3)⁻¹) (by positivity) h2 h4 fun t ht y => (h.τ_bounds ht y).1
  exact ⟨X, Y, h1, h2, h5, h3, h4, h6, h7, h8⟩

/-- The flow as a function of `x`. -/
noncomputable def flowU (K₀ : ℝ) (r s Y : ℝ → ℝ → ℝ) (t x : ℝ) : State := (expRef K₀ r s).state t (Y t x)

theorem XSol.Yt {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y) {t : ℝ} (ht : t > -δ) (x : ℝ) :
    HasDerivAt (fun t' => Y t' x) (-((expRef K₀ r s).u t (Y t x)) / (expRef K₀ r s).τ t (Y t x)) t := by
  have h1 := hX.sY.hasDerivAt_t ht x
  have h2 := hX.sX.chain ht h1
  rw [(hX.Xt t ht _).deriv, (hX.Xy t ht _).deriv] at h2
  have h3 : HasDerivAt (fun t' => X t' (Y t' x)) 0 t := by
    refine (hasDerivAt_const t x).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with t' ht' using hX.XY t' ht' x
  have h4 := h2.unique h3
  have hb := h.b_pos
  have hK := h.K_pos
  have hτ : 0 < (expRef K₀ r s).τ t (Y t x) := lt_of_lt_of_le (by positivity) (h.τ_bounds ht (Y t x)).1
  have h5 : deriv (fun t' => Y t' x) t = -((expRef K₀ r s).u t (Y t x)) / (expRef K₀ r s).τ t (Y t x) := by
    rw [eq_div_iff hτ.ne']; linarith
  rw [← h5]; exact h1

/-- The derivatives of the flow in `t` and `x`. -/
theorem XSol.derivs_x {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y) {t : ℝ} (ht : t > -δ)
    (x : ℝ) : ∃ τ u θ α β γ : ℝ, 0 < τ ∧ (expRef K₀ r s).τ t (Y t x) = τ ∧ (expRef K₀ r s).u t (Y t x) = u ∧
      (expRef K₀ r s).θ t (Y t x) = θ ∧
      HasDerivAt (fun t' => (expRef K₀ r s).τ t' (Y t' x)) (α - β * u / τ) t ∧
      HasDerivAt (fun t' => (expRef K₀ r s).u t' (Y t' x)) (-((γ * τ - θ * β) / τ ^ 2) - α * u / τ) t ∧
      HasDerivAt (fun t' => (expRef K₀ r s).θ t' (Y t' x)) (-(2 / 3) * (θ / τ) * α - γ * u / τ) t ∧
      HasDerivAt (fun x' => (expRef K₀ r s).τ t (Y t x')) (β / τ) x ∧
      HasDerivAt (fun x' => (expRef K₀ r s).u t (Y t x')) (α / τ) x ∧
      HasDerivAt (fun x' => (expRef K₀ r s).θ t (Y t x')) (γ / τ) x := by
  obtain ⟨d1, d2₀, d3₀, d4, d5, d6, d7⟩ := h.derivs ht (Y t x)
  have d2 := d2₀.differentiableAt.hasDerivAt
  have d3 := d3₀.differentiableAt.hasDerivAt
  have hb := h.b_pos
  have hK := h.K_pos
  have hτ : 0 < (expRef K₀ r s).τ t (Y t x) := lt_of_lt_of_le (by positivity) (h.τ_bounds ht (Y t x)).1
  have hp := (d3.fun_div d2 hτ.ne').unique (show HasDerivAt (fun y => (expRef K₀ r s).θ t y / (expRef K₀ r s).τ t y) _ _ from d6)
  have hYt := hX.Yt h ht x
  have hYx := hX.Yx t ht x
  have t1 := h.smooth_τ.chain ht hYt
  have t2 := h.smooth_u.chain ht hYt
  have t3 := h.smooth_θ.chain ht hYt
  rw [d4.deriv] at t1
  rw [d7.deriv, d1.deriv, ← hp] at t2
  rw [d5.deriv] at t3
  refine ⟨(expRef K₀ r s).τ t (Y t x), (expRef K₀ r s).u t (Y t x), (expRef K₀ r s).θ t (Y t x),
    (deriv (r t) (Y t x) + deriv (s t) (Y t x)) / 2, deriv ((expRef K₀ r s).τ t) (Y t x),
    deriv ((expRef K₀ r s).θ t) (Y t x), hτ, rfl, rfl, rfl, t1.congr_deriv ?_, t2.congr_deriv ?_, t3.congr_deriv ?_,
    (d2.comp x hYx).congr_deriv ?_, (d1.comp x hYx).congr_deriv ?_, (d3.comp x hYx).congr_deriv ?_⟩
  · ring
  · ring
  · simp only [Ref.pres]; ring
  · exact (div_eq_mul_inv _ _).symm
  · exact (div_eq_mul_inv _ _).symm
  · exact (div_eq_mul_inv _ _).symm

/-- The equations of Euler in conservation form. -/
theorem XSol.euler {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y) {t : ℝ} (ht : t > -δ)
    (x : ℝ) : let U := flowU K₀ r s Y
    ∃ f₁ f₂ f₃ : ℝ, HasDerivAt (fun t' => (U t' x).ρ) (-f₁) t ∧ HasDerivAt (fun x' => (U t x').ρ * (U t x').u) f₁ x ∧
      HasDerivAt (fun t' => (U t' x).ρ * (U t' x).u) (-f₂) t ∧
      HasDerivAt (fun x' => (U t x').ρ * (U t x').u ^ 2 + (U t x').ρ * (U t x').θ) f₂ x ∧
      HasDerivAt (fun t' => (U t' x).ρ * ((U t' x).u ^ 2 / 2 + 3 / 2 * (U t' x).θ)) (-f₃) t ∧
      HasDerivAt (fun x' => (U t x').ρ * (U t x').u * ((U t x').u ^ 2 / 2 + 5 / 2 * (U t x').θ)) f₃ x := by
  obtain ⟨τ, u, θ, α, β, γ, hτ, e1, e2, e3, t1, t2, t3, x1, x2, x3⟩ := hX.derivs_x h ht x
  have hne : (expRef K₀ r s).τ t (Y t x) ≠ 0 := by rw [e1]; exact hτ.ne'
  have r1 := t1.fun_inv hne
  have r2 := x1.fun_inv hne
  rw [e1] at r1 r2
  have hτ' := hτ.ne'
  simp only [flowU, Ref.state]
  have E1 := r2.fun_mul x2
  have E2 := (r2.fun_mul (x2.fun_pow 2)).fun_add (r2.fun_mul x3)
  have E3 := (r2.fun_mul x2).fun_mul (((x2.fun_pow 2).div_const 2).fun_add (x3.const_mul (5 / 2)))
  refine ⟨_, _, _, r1.congr_deriv ?_, E1, (r1.fun_mul t2).congr_deriv ?_, E2,
    (r1.fun_mul (((t2.fun_pow 2).div_const 2).fun_add (t3.const_mul (3 / 2)))).congr_deriv ?_, E3⟩
  · rw [e1, e2]; field_simp; ring
  · rw [e1, e2, e3]; push_cast; field_simp; ring
  · rw [e1, e2, e3]; push_cast; field_simp; ring

/-- The bounds for the states. -/
theorem stC_box (hK : 0 < K₀) (ha : 0 < a) {N : ℝ} (hN : 0 ≤ N) (hab : a ≤ b) : ∃ m M : ℝ, 0 < m ∧ 1 ≤ M ∧
    ∀ c ∈ Icc a b, ∀ u, |u| ≤ N → (stC K₀ c u).InBox m M ∧ m ≤ (K₀ * c ^ 3)⁻¹ ∧ (K₀ * c ^ 3)⁻¹ ≤ M := by
  have hb : 0 < b := ha.trans_le hab
  refine ⟨min (min (K₀ * a ^ 3) (K₀ * b ^ 3)⁻¹) (3 / 5 * a ^ 2), 1 + K₀ * b ^ 3 + (K₀ * a ^ 3)⁻¹ + 3 / 5 * b ^ 2 + N,
    by positivity, ?_, fun c hc u hu => ?_⟩
  · have : 0 ≤ K₀ * b ^ 3 + (K₀ * a ^ 3)⁻¹ + 3 / 5 * b ^ 2 := by positivity
    linarith
  · have hc0 : 0 < c := ha.trans_le hc.1
    have h1 := hc.1
    have h2 := hc.2
    have p1 : 0 ≤ K₀ * b ^ 3 := by positivity
    have p2 : 0 ≤ (K₀ * a ^ 3)⁻¹ := by positivity
    have p3 : 0 ≤ 3 / 5 * b ^ 2 := by positivity
    have q1 : K₀ * a ^ 3 ≤ K₀ * c ^ 3 := by gcongr
    have q2 : K₀ * c ^ 3 ≤ K₀ * b ^ 3 := by gcongr
    have q3 : 3 / 5 * a ^ 2 ≤ 3 / 5 * c ^ 2 := by gcongr
    have q4 : 3 / 5 * c ^ 2 ≤ 3 / 5 * b ^ 2 := by gcongr
    have q5 : (K₀ * b ^ 3)⁻¹ ≤ (K₀ * c ^ 3)⁻¹ := by gcongr
    have q6 : (K₀ * c ^ 3)⁻¹ ≤ (K₀ * a ^ 3)⁻¹ := by gcongr
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans q1
    · simp only [stC]; linarith
    · simp only [stC]; linarith
    · exact (min_le_right _ _).trans q3
    · simp only [stC]; linarith
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans q5
    · linarith

theorem ExpSol.rs_bounded (h : ExpSol F c₀ V K₀ a b L δ r s) : ∃ N : ℝ, 0 ≤ N ∧ (∀ t ≥ 0, ∀ y, |r t y| ≤ N ∧ |s t y| ≤ N) := by
  obtain ⟨A₁, h1, h2⟩ := flat_bounded (h.smooth_slice le_rfl) fun y hy => (h.flat y hy).1
  obtain ⟨A₂, h3, h4⟩ := flat_bounded (h.mirror.smooth_slice le_rfl) fun y hy => (h.mirror.flat y hy).1
  refine ⟨A₁ + A₂, by positivity, fun t ht y => ?_⟩
  obtain ⟨x₁, -, -, e₁, -⟩ := h.foot_r ht y
  obtain ⟨x₂, -, -, e₂, -⟩ := h.foot_s ht y
  have := (h4 (-x₂)).1
  simp only [neg_neg, abs_neg] at this
  rw [e₁, e₂]
  exact ⟨(h2 _).1.trans (by linarith), this.trans (by linarith)⟩

/-- The state is constant on the outer sides of the waves. -/
theorem ExpSol.state_right (h : ExpSol F c₀ V K₀ a b L δ r s) (e : Ends K₀ L r s A B) {t y : ℝ} (ht : 0 ≤ t)
    (hy : L + V * t ≤ y) : (expRef K₀ r s).state t y = B := by
  have h1 := mul_nonneg h.speed.pos.le ht
  have h2 := mul_nonneg h.speed.V_pos.le ht
  rw [expRef_state, h.right_r ht hy, h.right_s ht (by linarith), e.rB, e.sB]
  refine Eq.trans ?_ e.hB.symm
  congr 1 <;> ring

theorem ExpSol.state_left (h : ExpSol F c₀ V K₀ a b L δ r s) (e : Ends K₀ L r s A B) {t y : ℝ} (ht : 0 ≤ t)
    (hy : y ≤ -(L + V * t)) : (expRef K₀ r s).state t y = A := by
  have h1 := mul_nonneg h.speed.pos.le ht
  have h2 := mul_nonneg h.speed.V_pos.le ht
  rw [expRef_state, h.left_r ht (by linarith), h.left_s ht hy, e.rA, e.sA]
  refine Eq.trans ?_ e.hA.symm
  congr 1 <;> ring

theorem XSol.X_bound {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ≥ 0, ∀ y, |X t y| ≤ N * (t + |y|) := by
  obtain ⟨N, hN0, hN⟩ := h.rs_bounded
  have ha := h.a_pos
  have hK := h.K_pos
  have hb := h.b_pos
  have hI : 0 ≤ (K₀ * a ^ 3)⁻¹ := by positivity
  refine ⟨N + (K₀ * a ^ 3)⁻¹, by positivity, fun t ht y => ?_⟩
  have h1 : |X t 0 - X 0 0| ≤ N * |t - 0| :=
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => X t 0)
      (fun x hx => (hX.Xt x (h.neg_lt hx) 0).hasDerivWithinAt)
      (fun x hx => by
        have h2 := hN x hx 0
        simp only [expRef, Real.norm_eq_abs, abs_div]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_add_le (r x 0) (s x 0)
        linarith) (mem_Ici.2 le_rfl) (mem_Ici.2 ht)
  have h2 : |X t y - X t 0| ≤ (K₀ * a ^ 3)⁻¹ * |y - 0| :=
    (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := X t)
      (fun x _ => (hX.Xy t (h.neg_lt ht) x).hasDerivWithinAt)
      (fun x _ => by
        have h3 := h.τ_bounds (h.neg_lt ht) x
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) h3.1)]
        exact h3.2) (mem_univ _) (mem_univ _)
  rw [hX.base, sub_zero, sub_zero, abs_of_nonneg ht] at h1
  rw [sub_zero] at h2
  have h3 : |X t y| ≤ |X t y - X t 0| + |X t 0| := by
    have := abs_add_le (X t y - X t 0) (X t 0)
    rwa [sub_add_cancel] at this
  have h4 : 0 ≤ N * |y| := by positivity
  have h5 : 0 ≤ (K₀ * a ^ 3)⁻¹ * t := by positivity
  linarith

theorem XSol.strictMono {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y) {t : ℝ}
    (ht : t > -δ) : StrictMono (X t) := by
  have hb := h.b_pos
  have hK := h.K_pos
  exact strictMono_of_deriv_pos fun y => by
    rw [(hX.Xy t ht y).deriv]; exact lt_of_lt_of_le (by positivity) (h.τ_bounds ht y).1

/-- The flow is constant for large `|x|`. -/
theorem XSol.far {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y) (e : Ends K₀ L r s A B) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t ≥ 0, (∀ x ≥ N * (1 + t), flowU K₀ r s Y t x = B) ∧ ∀ x ≤ -(N * (1 + t)), flowU K₀ r s Y t x = A := by
  obtain ⟨N, hN0, hN⟩ := hX.X_bound h
  have hV := h.speed.V_pos.le
  have hL := h.L_nonneg
  refine ⟨N * (1 + L + V), by positivity, fun t ht => ?_⟩
  have h0 : 0 ≤ L + V * t := by positivity
  have hle : N * (t + |L + V * t|) ≤ N * (1 + L + V) * (1 + t) := by
    rw [abs_of_nonneg h0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hN0
    nlinarith [mul_nonneg hL ht, mul_nonneg hV ht]
  have hmono := hX.strictMono h (h.neg_lt ht)
  constructor
  · intro x hx
    refine h.state_right e ht ?_
    by_contra hcon
    have h1 := hmono (not_le.1 hcon)
    rw [hX.XY t (h.neg_lt ht)] at h1
    have h2 := (le_abs_self _).trans (hN t ht (L + V * t))
    linarith
  · intro x hx
    refine h.state_left e ht ?_
    by_contra hcon
    have h1 := hmono (not_le.1 hcon)
    rw [hX.XY t (h.neg_lt ht)] at h1
    have h2 := (neg_le_abs _).trans (hN t ht (-(L + V * t)))
    rw [abs_neg] at h2
    linarith

/-- The flow is a smooth flow on each time interval. -/
theorem XSol.isSmoothFlow {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y)
    (e : Ends K₀ L r s A B) {T : ℝ} (hT : 0 < T) : ∃ L' : ℝ, IsSmoothFlow T L' (flowU K₀ r s Y) := by
  obtain ⟨N, hN0, hN⟩ := hX.far h e
  have hsub : Icc 0 T ×ˢ (univ : Set ℝ) ⊆ Ioi (-δ) ×ˢ univ := prod_mono (fun t ht => h.neg_lt ht.1) Subset.rfl
  have hud := uniqueDiffOn_Icc hT
  have hb := h.b_pos
  have hK := h.K_pos
  have hτ : ∀ t > -δ, ∀ y, 0 < (expRef K₀ r s).τ t y := fun t ht y => lt_of_lt_of_le (by positivity) (h.τ_bounds ht y).1
  have hlarge : ∀ t ∈ Icc 0 T, N * (1 + t) ≤ N * (1 + T) := fun t ht =>
    mul_le_mul_of_nonneg_left (by linarith [ht.2]) hN0
  refine ⟨N * (1 + T), hT, ?_, ?_, ?_, fun t ht x => ⟨?_, ?_⟩, ⟨A, fun t ht x hx => ?_⟩, ⟨B, fun t ht x hx => ?_⟩, fun t ht x => ?_,
    fun t ht x => ?_, fun t ht x => ?_⟩
  · have h1 : SmO δ fun t x => ((expRef K₀ r s).τ t (Y t x))⁻¹ :=
      ContDiffOn.inv (h.smooth_τ.comp_Y hX.sY) fun q hq => (hτ q.1 hq.1 _).ne'
    exact (h1.mono hsub).of_le two_le_infty
  · exact (ContDiffOn.mono (h.smooth_u.comp_Y hX.sY) hsub).of_le two_le_infty
  · exact (ContDiffOn.mono (h.smooth_θ.comp_Y hX.sY) hsub).of_le two_le_infty
  · exact inv_pos.2 (hτ t (h.neg_lt ht.1) _)
  · have := h.a_pos.trans (h.rangeT t (h.neg_lt ht.1) (Y t x)).1
    simp only [flowU, Ref.state, expRef]
    positivity
  · exact (hN t ht.1).2 x (by linarith [hlarge t ht])
  · exact (hN t ht.1).1 x (by linarith [hlarge t ht])
  · obtain ⟨f₁, f₂, f₃, e1, e2, e3, e4, e5, e6⟩ := hX.euler h (h.neg_lt ht.1) x
    rw [e1.hasDerivWithinAt.derivWithin (hud t ht), e2.deriv]; ring
  · obtain ⟨f₁, f₂, f₃, e1, e2, e3, e4, e5, e6⟩ := hX.euler h (h.neg_lt ht.1) x
    rw [e3.hasDerivWithinAt.derivWithin (hud t ht), e4.deriv]; ring
  · obtain ⟨f₁, f₂, f₃, e1, e2, e3, e4, e5, e6⟩ := hX.euler h (h.neg_lt ht.1) x
    rw [e5.hasDerivWithinAt.derivWithin (hud t ht), e6.deriv]; ring

/-- The point with the mass coordinate `y` in the flow and in the centered wave. -/
theorem XSol.late_X {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y)
    (e : Ends K₀ L r s A B) {m K : ℝ} (hm : 0 < m) (hK1 : 1 ≤ K)
    (hbox : ∀ η, m / K ≤ (massWave A B η).ρ) (hboxG : ∀ t ≥ 0, ∀ y, m ≤ ((expRef K₀ r s).state t y).ρ)
    (hlip : ∀ η η', stateDist (massWave A B η) (massWave A B η') ≤ K * |η - η'|)
    (hl : ∀ η ≤ -K, massWave A B η = A) (hr : ∀ η ≥ K, massWave A B η = B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ sepTime c₀ L, ∀ y, |X t y - t * fanMap A B (y / t)| ≤ C := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h.late_state e
  set T := sepTime c₀ L with hT
  have hT1 : 1 ≤ T := h.sepTime_ge
  have hT0 : 0 ≤ T := by linarith
  have hV := h.speed.V_pos.le
  have hL := h.L_nonneg
  have hK0 : 0 < K := by linarith
  have hmK : 0 < m / K := by positivity
  set um : ℝ := (r 0 (-L) + s 0 L) / 2 with hum
  -- the point `y = 0`
  have hmid : ∀ t ≥ T, (expRef K₀ r s).u t 0 = um := by
    intro t ht
    have h1 := h.sepTime_mul ht
    simp only [expRef]
    rw [h.left_r (hT0.trans ht) (by linarith), h.right_s (hT0.trans ht) (by linarith)]
  have hw0 : (massWave A B 0).u = um := by
    rw [Ends.massWave_right h e le_rfl]
    have hz : ((0 : ℝ) / K₀) ^ (1 / 4 : ℝ) = 0 := by rw [zero_div]; exact Real.zero_rpow (by norm_num)
    have h2 := (h.a_pos.trans (h.range (-L) L).1).le
    have h3 := (h.a_pos.trans (h.range L L).1).le
    simp only [stC, max_self, hz]
    rw [min_eq_right h3, max_eq_left h2, hum]; ring
  have hX0 : ∀ t ≥ T, X t 0 = X T 0 + (t - T) * um := by
    intro t ht
    have h1 := constant_of_has_deriv_right_zero (f := fun t => X t 0 - (t - T) * um) (a := T) (b := t)
      (fun x hx => (((hX.Xt x (h.neg_lt (hT0.trans hx.1)) 0).fun_sub
        (((hasDerivAt_id x).sub_const T).mul_const um)).continuousAt).continuousWithinAt)
      (fun x hx => by
        have := ((hX.Xt x (h.neg_lt (hT0.trans hx.1)) 0).fun_sub
          (((hasDerivAt_id x).sub_const T).mul_const um)).hasDerivWithinAt (s := Ici x)
        rw [hmid x hx.1] at this
        exact this.congr_deriv (by ring)) t ⟨ht, le_rfl⟩
    simp only [sub_self, zero_mul, sub_zero] at h1
    linarith
  have hρc : Continuous fun η => ((massWave A B η).ρ)⁻¹ := by
    have h1 : LipschitzWith K.toNNReal fun η => (massWave A B η).ρ := by
      refine LipschitzWith.of_dist_le_mul fun η η' => ?_
      rw [Real.coe_toNNReal _ hK0.le, Real.dist_eq, Real.dist_eq]
      refine le_trans ?_ (hlip η η')
      unfold stateDist
      linarith [abs_nonneg ((massWave A B η).u - (massWave A B η').u), abs_nonneg ((massWave A B η).θ - (massWave A B η').θ)]
    exact h1.continuous.inv₀ fun η => (hmK.trans_le (hbox η)).ne'
  set N : ℝ := L + V + K with hN
  have hN0 : 0 ≤ N := by positivity
  set C₂ : ℝ := C₁ / (m * (m / K)) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨|X T 0| + T * |um| + C₂ * N, by positivity, fun t ht y => ?_⟩
  have ht1 : 1 ≤ t := hT1.trans ht
  have ht0 : 0 < t := by linarith
  have htδ := h.neg_lt ht0.le
  set D : ℝ → ℝ := fun y => X t y - t * fanMap A B (y / t) with hD
  have hDD : ∀ y, HasDerivAt D ((expRef K₀ r s).τ t y - ((massWave A B (y / t)).ρ)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fanMap A B) ((massWave A B (y / t)).ρ)⁻¹ (y / t) :=
      ((hρc.integral_hasStrictDerivAt 0 (y / t)).hasDerivAt).const_add _
    have h2 := (h1.comp y ((hasDerivAt_id y).div_const t)).const_mul t
    refine ((hX.Xy t htδ y).fun_sub h2).congr_deriv ?_
    field_simp
  have hτρ : ∀ y, (expRef K₀ r s).τ t y = (((expRef K₀ r s).state t y).ρ)⁻¹ := fun y => by
    simp only [Ref.state, inv_inv]
  have hbd : ∀ y, |(expRef K₀ r s).τ t y - ((massWave A B (y / t)).ρ)⁻¹| ≤ C₂ / t := by
    intro y
    have h1 := hC₁ t ht y
    have h2 : |((expRef K₀ r s).state t y).ρ - (massWave A B (y / t)).ρ| ≤ C₁ / t := by
      refine le_trans ?_ h1
      unfold stateDist
      linarith [abs_nonneg (((expRef K₀ r s).state t y).u - (massWave A B (y / t)).u),
        abs_nonneg (((expRef K₀ r s).state t y).θ - (massWave A B (y / t)).θ)]
    have h3 := hboxG t ht0.le y
    have h4 := hbox (y / t)
    have h5 : 0 < ((expRef K₀ r s).state t y).ρ := hm.trans_le h3
    have h6 : 0 < (massWave A B (y / t)).ρ := hmK.trans_le h4
    rw [hτρ, inv_sub_inv h5.ne' h6.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos h5 h6)]
    calc _ ≤ (C₁ / t) / (m * (m / K)) := by gcongr
      _ = _ := by rw [hC₂]; ring
  have hNt : L + V * t ≤ N * t := by
    rw [hN]; nlinarith [mul_nonneg hL (by linarith : 0 ≤ t - 1), mul_nonneg hK0.le ht0.le]
  have hKt : K ≤ N := by rw [hN]; linarith
  have hzr : ∀ y ≥ N * t, deriv D y = 0 := by
    intro y hy
    have h1 : y / t ≥ K := hKt.trans ((le_div_iff₀ ht0).2 hy)
    rw [(hDD y).deriv, hτρ, h.state_right e ht0.le (hNt.trans hy), hr _ h1, sub_self]
  have hzl : ∀ y ≤ -(N * t), deriv D y = 0 := by
    intro y hy
    have h1 : y / t ≤ -K := by
      rw [div_le_iff₀ ht0]
      have := mul_le_mul_of_nonneg_right hKt ht0.le
      linarith
    rw [(hDD y).deriv, hτρ, h.state_left e ht0.le (by linarith), hl _ h1, sub_self]
  have hNt0 : 0 ≤ N * t := by positivity
  have hinner : ∀ y ∈ Icc (-(N * t)) (N * t), |D y - D 0| ≤ C₂ * N := by
    intro y hy
    have h1 := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := D)
      (fun x _ => (hDD x).hasDerivWithinAt) (fun x _ => hbd x) (mem_univ 0) (mem_univ y)
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have h2 : |y| ≤ N * t := abs_le.2 hy
    calc C₂ / t * |y| ≤ C₂ / t * (N * t) := by gcongr
      _ = _ := by field_simp
  have hdiffD : Differentiable ℝ D := fun y => (hDD y).differentiableAt
  have hall : |D y - D 0| ≤ C₂ * N := by
    rcases le_total y (-(N * t)) with hy | hy
    · rw [flat_left hdiffD hzl y hy]; exact hinner _ ⟨le_rfl, by linarith⟩
    · rcases le_total y (N * t) with hy' | hy'
      · exact hinner y ⟨hy, hy'⟩
      · rw [flat_right hdiffD hzr y hy']; exact hinner _ ⟨by linarith, le_rfl⟩
  have hD0 : D 0 = X T 0 - T * um := by
    simp only [hD, zero_div]
    rw [hX0 t ht, fanMap, intervalIntegral.integral_same, hw0]; ring
  have h1 : |D 0| ≤ |X T 0| + T * |um| := by
    rw [hD0]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hT0]
  have h2 := abs_add_le (D y - D 0) (D 0)
  rw [sub_add_cancel] at h2
  change |D y| ≤ _
  linarith

/-- **The flow and the centered wave** for `t ≥ 1`. -/
theorem XSol.late {X Y : ℝ → ℝ → ℝ} (h : ExpSol F c₀ V K₀ a b L δ r s) (hX : XSol K₀ δ r s X Y)
    (e : Ends K₀ L r s A B) {m M : ℝ} (hm : 0 < m) (hM : 1 ≤ M) (hR : RarefactionConnected A B) (hA : A.InBox m M)
    (hB : B.InBox m M) (hAB : (midState A B).InBox m M) (hU : ∀ t ≥ 0, ∀ y, ((expRef K₀ r s).state t y).InBox m M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 1, ∀ x, stateDist (flowU K₀ r s Y t x) (centeredWave A B (x / t)) ≤ C / t ∧
      (C * t ≤ |x| → flowU K₀ r s Y t x = centeredWave A B (x / t)) := by
  obtain ⟨K, hK1, hK⟩ := centered_wave_props hm hM
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := hK A B hR hA hB hAB
  obtain ⟨C₁, hC₁0, hC₁⟩ := h.late_state e
  obtain ⟨C₂, hC₂0, hC₂⟩ := hX.late_X h e hm hK1 (fun η => (w2 η).1) (fun t ht y => (hU t ht y).1) w4 w6 w7
  obtain ⟨N, hN0, hN⟩ := hX.far h e
  set T := sepTime c₀ L with hT
  have hT1 : 1 ≤ T := h.sepTime_ge
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ M := by linarith
  set P : ℝ := 6 * (M + K * M) with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨C₁ + K * C₂ + P * T + K + 2 * N, by positivity, fun t ht x => ⟨?_, fun hx => ?_⟩⟩
  · have ht0 : 0 < t := by linarith
    have hx := hX.XY t (h.neg_lt ht0.le) x
    set y := Y t x with hy
    rcases le_total t T with htT | htT
    · have b1 := hU t ht0.le y
      have b2 := w3 (x / t)
      have b3 : 0 ≤ m / K := by positivity
      have h1 : stateDist (flowU K₀ r s Y t x) (centeredWave A B (x / t)) ≤ P := by
        change stateDist ((expRef K₀ r s).state t y) _ ≤ P
        unfold stateDist
        have g1 : ∀ p q : ℝ, |p| ≤ M → |q| ≤ K * M → |p - q| ≤ M + K * M := fun p q hp hq =>
          (abs_sub p q).trans (add_le_add hp hq)
        have i1 := g1 _ _ (abs_le.2 ⟨by linarith [b1.1], b1.2.1⟩) (abs_le.2 ⟨by linarith [b2.1, mul_nonneg hK0 hM0], b2.2.1⟩)
        have i2 := g1 _ _ b1.2.2.1 b2.2.2.1
        have i3 := g1 _ _ (abs_le.2 ⟨by linarith [b1.2.2.2.1], b1.2.2.2.2⟩)
          (abs_le.2 ⟨by linarith [b2.2.2.2.1, mul_nonneg hK0 hM0], b2.2.2.2.2⟩)
        have : 0 ≤ M + K * M := by positivity
        rw [hP]; linarith
      refine h1.trans ?_
      rw [le_div_iff₀ ht0]
      have h2 : P * t ≤ P * T := by gcongr
      have h3 : 0 ≤ C₁ + K * C₂ + K + 2 * N := by positivity
      linarith
    · have h1 := hC₁ t htT y
      have h2 := hC₂ t htT y
      rw [hx] at h2
      have h3 := w5 (fanMap A B (y / t)) (x / t)
      rw [w1] at h3
      have h4 : |fanMap A B (y / t) - x / t| ≤ C₂ / t := by
        have : fanMap A B (y / t) - x / t = -(x - t * fanMap A B (y / t)) / t := by field_simp; ring
        rw [this, abs_div, abs_neg, abs_of_pos ht0]
        gcongr
      calc _ ≤ C₁ / t + K * (C₂ / t) :=
            (stateDist_triangle _ (massWave A B (y / t)) _).trans (add_le_add h1 (h3.trans (by gcongr)))
        _ = (C₁ + K * C₂) / t := by ring
        _ ≤ _ := by
          have : 0 ≤ P * T + K + 2 * N := by positivity
          exact div_le_div_of_nonneg_right (by linarith) ht0.le
  · have ht0 : 0 < t := by linarith
    have h1 : K * t ≤ |x| := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ ht0.le) hx
      have : 0 ≤ C₁ + K * C₂ + P * T + 2 * N := by positivity
      linarith
    have h2 : N * (1 + t) ≤ |x| := by
      have h3 : N * (1 + t) ≤ 2 * N * t := by nlinarith
      refine (h3.trans (mul_le_mul_of_nonneg_right ?_ ht0.le)).trans hx
      have : 0 ≤ C₁ + K * C₂ + P * T + K := by positivity
      linarith
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at h1 h2
      rw [(hN t ht0.le).1 x h2, w9 _ ((le_div_iff₀ ht0).2 h1)]
    · rw [abs_of_nonpos hx0] at h1 h2
      rw [(hN t ht0.le).2 x (by linarith), w8 _ ((div_le_iff₀ ht0).2 (by linarith))]

end

end GasFollowsEuler.XFlow
