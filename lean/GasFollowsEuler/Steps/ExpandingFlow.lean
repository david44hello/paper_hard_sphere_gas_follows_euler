-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.DiagonalPast

public import GasFollowsEuler.Steps.BurgersX

public import GasFollowsEuler.Steps.CenteredWave

public import GasFollowsEuler.Steps.ExpandingFlowAuxH

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open XFlow

/-- An expanding flow `U` for all times, together with the flow `G` in the mass coordinate, and the bounds in Lemma 5.7. Here
`X(s, y)` is the point with the mass coordinate `y`. -/
structure IsExpandingFlow (L₀ m B : ℝ) (C : ℕ → ℝ) (S : ℝ → State) (U : ℝ → ℝ → State) (G : Ref) (X : ℝ → ℝ → ℝ) : Prop where
  init : U 0 = S
  flow : ∀ T > 0, ∃ L : ℝ, IsSmoothFlow T L U
  m_pos : 0 < m
  one_le_B : 1 ≤ B
  box : ∀ s ≥ 0, ∀ x, (U s x).InBox m B
  boxG : ∀ s ≥ 0, ∀ y, m ≤ G.τ s y ∧ G.τ s y ≤ B ∧ |G.u s y| ≤ B ∧ m ≤ G.θ s y ∧ G.θ s y ≤ B
  smooth_τ : ∀ s ≥ 0, ∀ y, ContDiffAt ℝ 2 (Function.uncurry G.τ) (s, y)
  smooth_u : ∀ s ≥ 0, ∀ y, ContDiffAt ℝ 2 (Function.uncurry G.u) (s, y)
  smooth_θ : ∀ s ≥ 0, ∀ y, ContDiffAt ℝ 2 (Function.uncurry G.θ) (s, y)
  base : X 0 0 = 0
  space : ∀ s ≥ 0, ∀ y, HasDerivAt (X s) (G.τ s y) y ∧ HasDerivWithinAt (fun s' => X s' y) (G.u s y) (Ici 0) s
  state : ∀ s ≥ 0, ∀ y, G.state s y = U s (X s y)
  mass : ∀ s ≥ 0, ∀ y, deriv (fun s' => G.τ s' y) s = G.a s y
  energy : ∀ s ≥ 0, ∀ y, deriv (fun s' => G.θ s' y) s = -(2 / 3) * G.pres s y * G.a s y
  momentum : ∀ s ≥ 0, ∀ y, G.r₀ s y = 0
  slope : ∀ s ≥ 0, ∀ y, 0 ≤ G.a s y ∧ G.a s y ≤ C 0 / (1 + s) ∧ |deriv (G.τ s) y| + |G.b s y| ≤ C 0 * G.a s y ∧
    (C 0 * (1 + s) ≤ |y| → G.a s y = 0)
  second : ∀ k ≥ 2, ∀ s ≥ 0, let d := fun y => G.a s y ^ 2 + Ref.second G.τ s y + Ref.second G.u s y + Ref.second G.θ s y
    (∀ y, d y ≤ C k * (1 + s) ^ (-(1 / 2) : ℝ)) ∧
      (∫⁻ y, ENNReal.ofReal (d y)) ≤ ENNReal.ofReal (C k * (1 + s) ^ (-1 + 1 / (k : ℝ)))
  conn : RarefactionConnected (S (-L₀)) (S L₀)
  boxM : (midState (S (-L₀)) (S L₀)).InBox m B
  late : ∀ s ≥ 1, ∀ x, stateDist (U s x) (centeredWave (S (-L₀)) (S L₀) (x / s)) ≤ C 0 / s ∧
    (C 0 * s ≤ |x| → U s x = centeredWave (S (-L₀)) (S L₀) (x / s))

/-- A smooth bounded speed that is `K₀ c⁴` on a given interval. -/
private theorem exists_speed {K₀ a b : ℝ} (hK : 0 < K₀) (ha : 0 < a) (hab : a < b) :
    ∃ (F : ℝ → ℝ) (c₀ V : ℝ), Speed F c₀ V ∧ ∀ c ∈ Ioo a b, F c = K₀ * c ^ 4 := by
  let χ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, (b - a) / 2 + a / 2, by linarith, by linarith⟩
  let ψ : ℝ → ℝ := fun c => χ c * c + (1 - χ c) * a
  have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (χ.contDiff.mul contDiff_id).add ((contDiff_const.sub χ.contDiff).mul contDiff_const)
  have hψ : ∀ c, a / 2 ≤ ψ c ∧ ψ c ≤ a + b := by
    intro c
    have h0 : 0 ≤ χ c := χ.nonneg
    have h1 : χ c ≤ 1 := χ.le_one
    by_cases hc : c ∈ Metric.ball ((a + b) / 2) ((b - a) / 2 + a / 2)
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc
      have h2 : a / 2 ≤ c := by linarith [hc.1]
      have h3 : c ≤ a + b := by linarith [hc.2]
      simp only [ψ]
      constructor
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h1) ha.le]
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1) (ha.trans hab).le]
    · have h2 : χ c = 0 := χ.zero_of_le_dist (not_lt.1 hc)
      simp only [ψ, h2]
      constructor <;> linarith
  refine ⟨fun c => K₀ * ψ c ^ 4, K₀ * (a / 2) ^ 4, K₀ * (a + b) ^ 4, ⟨contDiff_const.mul (hψs.pow 4), by positivity,
    fun c => ?_, fun c => ?_⟩, fun c hc => ?_⟩
  · have := (hψ c).1
    gcongr
  · have h1 := (hψ c).1
    have h2 := (hψ c).2
    have h3 : 0 ≤ ψ c := by linarith
    gcongr
  · have h1 : χ c = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> simp only [χ] <;> linarith [hc.1, hc.2])
    simp only [ψ, h1]
    ring

/-- On the isentrope the density is a multiple of the third power of the speed of sound. -/
private theorem exists_isentrope {L₀ : ℝ} {S : ℝ → State} (hS : IsExpandingDatum L₀ S) :
    ∃ K₀ > (0 : ℝ), ∀ x, 0 < (S x).sound ∧ S x = stC K₀ (S x).sound (S x).u := by
  obtain ⟨K, hK⟩ := hS.entropy
  have hK0 : 0 < K := by
    have h1 := hK 0
    have h2 := (hS.pos 0).2
    rw [h1] at h2
    exact pos_of_mul_pos_left h2 (Real.rpow_nonneg (hS.pos 0).1.le _)
  set κ : ℝ := Real.sqrt (5 / 3 * K) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 (by positivity)
  refine ⟨(κ ^ 3)⁻¹, by positivity, fun x => ?_⟩
  obtain ⟨hρ, hθ⟩ := hS.pos x
  have hc0 : 0 < (S x).sound := Real.sqrt_pos.2 (by positivity)
  have hc2 : (S x).sound ^ 2 = 5 / 3 * (S x).θ := Real.sq_sqrt (by positivity)
  have hc : (S x).sound = κ * (S x).ρ ^ (1 / 3 : ℝ) := by
    have h1 : 0 ≤ κ * (S x).ρ ^ (1 / 3 : ℝ) := by positivity
    refine (pow_left_inj₀ hc0.le h1 two_ne_zero).1 ?_
    rw [hc2, hK x, mul_pow, hκ, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
    ring
  have hc3 : (S x).sound ^ 3 = κ ^ 3 * (S x).ρ := by
    rw [hc, mul_pow, ← Real.rpow_natCast ((S x).ρ ^ (1 / 3 : ℝ)), ← Real.rpow_mul hρ.le]
    norm_num
  refine ⟨hc0, ?_⟩
  ext
  · simp only [stC]; rw [hc3]; field_simp
  · rfl
  · simp only [stC]; rw [hc2]; ring

/-- The point with a given mass coordinate at the time zero. -/
private theorem exists_initial_X {L₀ : ℝ} {S : ℝ → State} (hS : IsExpandingDatum L₀ S) :
    ∃ (X₀ : ℝ → ℝ) (L : ℝ), 0 ≤ L ∧ ContDiff ℝ (⊤ : ℕ∞) X₀ ∧ X₀ 0 = 0 ∧ Function.Surjective X₀ ∧
      (∀ y, HasDerivAt X₀ ((S (X₀ y)).ρ)⁻¹ y) ∧ (∀ y ≥ L, L₀ < X₀ y) ∧ ∀ y ≤ -L, X₀ y < -L₀ := by
  have hρc : Continuous fun x => (S x).ρ := hS.smooth_ρ.continuous
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_Icc (a := -L₀) (b := L₀)).exists_isMinOn
    ⟨0, by linarith [hS.L₀_nonneg], hS.L₀_nonneg⟩ hρc.continuousOn
  have hmin : ∀ x, (S x₀).ρ ≤ (S x).ρ := by
    intro x
    have hL := hS.L₀_nonneg
    rcases le_total x (-L₀) with h | h
    · rw [hS.left x h]; exact hx₀ (show -L₀ ∈ Icc (-L₀) L₀ from ⟨le_rfl, by linarith⟩)
    · rcases le_total x L₀ with h' | h'
      · exact hx₀ (show x ∈ Icc (-L₀) L₀ from ⟨h, h'⟩)
      · rw [hS.right x h']; exact hx₀ (show L₀ ∈ Icc (-L₀) L₀ from ⟨by linarith, le_rfl⟩)
  set Y₀ : ℝ → ℝ := fun x => ∫ x' in (0 : ℝ)..x, (S x').ρ with hY₀
  have hY₀D : ∀ x, HasDerivAt Y₀ (S x).ρ x := fun x => (hρc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hY₀s : ContDiff ℝ (⊤ : ℕ∞) Y₀ := by
    refine contDiff_infty_iff_deriv.2 ⟨fun x => (hY₀D x).differentiableAt, ?_⟩
    rw [show deriv Y₀ = fun x => (S x).ρ from funext fun x => (hY₀D x).deriv]
    exact hS.smooth_ρ
  have hsm : SmO 1 fun _ x => Y₀ x := (hY₀s.comp contDiff_snd).contDiffOn
  obtain ⟨Z, h1, h2, h3, h4⟩ := exists_inverse (δ := 1) (X := fun _ x => Y₀ x) (g := fun _ x => (S x).ρ) (hS.pos x₀).1 hsm
    (fun _ _ x => hY₀D x) (fun _ _ x => hmin x)
  have h0 : (0 : ℝ) > -1 := by norm_num
  have hmono : StrictMono Y₀ := strictMono_of_deriv_pos fun x => by rw [(hY₀D x).deriv]; exact (hS.pos x).1
  refine ⟨Z 0, |Y₀ L₀| + |Y₀ (-L₀)| + 1, by positivity, ?_, ?_, fun x => ⟨Y₀ x, h3 0 h0 x⟩, h4 0 h0, fun y hy => ?_,
    fun y hy => ?_⟩
  · have h5 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ => Function.uncurry Z (0, y)) univ :=
      ContDiffOn.comp (t := Ioi (-1) ×ˢ univ) h1 (by fun_prop) (fun y _ => ⟨h0, mem_univ _⟩)
    exact contDiffOn_univ.1 h5
  · have := h3 0 h0 0
    simpa [hY₀] using this
  · refine hmono.lt_iff_lt.1 ?_
    rw [h2 0 h0 y]
    linarith [le_abs_self (Y₀ L₀), abs_nonneg (Y₀ (-L₀))]
  · refine hmono.lt_iff_lt.1 ?_
    rw [h2 0 h0 y]
    linarith [neg_abs_le (Y₀ (-L₀)), abs_nonneg (Y₀ L₀)]

/-- The data `r₀`, `s₀` of an expanding flow and the solution for all times. -/
private theorem exists_expSol {L₀ : ℝ} {S : ℝ → State} (hS : IsExpandingDatum L₀ S) :
    ∃ (F : ℝ → ℝ) (c₀ V K₀ a b L δ : ℝ) (r s X₀ : ℝ → ℝ → ℝ), ExpSol F c₀ V K₀ a b L δ r s ∧
      Ends K₀ L r s (S (-L₀)) (S L₀) ∧ X₀ 0 0 = 0 ∧ Function.Surjective (X₀ 0) ∧
      (∀ y, HasDerivAt (X₀ 0) ((expRef K₀ r s).τ 0 y) y) ∧ ∀ y, (expRef K₀ r s).state 0 y = S (X₀ 0 y) := by
  obtain ⟨K₀, hK₀, hSK⟩ := exists_isentrope hS
  obtain ⟨X₀, L, hL0, hXs, hX0, hXsurj, hXD, hXr, hXl⟩ := exists_initial_X hS
  set p : ℝ → ℝ := fun x => (S x).u + 3 * (S x).sound with hp
  set q : ℝ → ℝ := fun x => (S x).u - 3 * (S x).sound with hq
  have hcs : ContDiff ℝ (⊤ : ℕ∞) fun x => (S x).sound :=
    ContDiff.sqrt (contDiff_const.mul hS.smooth_θ) fun x => (mul_pos (by norm_num) (hS.pos x).2).ne'
  have hps : ContDiff ℝ (⊤ : ℕ∞) p := hS.smooth_u.add (contDiff_const.mul hcs)
  have hqs : ContDiff ℝ (⊤ : ℕ∞) q := hS.smooth_u.sub (contDiff_const.mul hcs)
  have hflat : ∀ f : State → ℝ, ∀ x, L₀ < |x| → deriv (fun x => f (S x)) x = 0 := by
    intro f x hx
    rcases lt_abs.1 hx with h | h
    · have : (fun x => f (S x)) =ᶠ[𝓝 x] fun _ => f (S L₀) := by
        filter_upwards [isOpen_Ioi.mem_nhds h] with z hz
        rw [hS.right z (le_of_lt hz)]
      rw [this.deriv_eq]; simp
    · have : (fun x => f (S x)) =ᶠ[𝓝 x] fun _ => f (S (-L₀)) := by
        filter_upwards [isOpen_Iio.mem_nhds (show x < -L₀ by linarith)] with z hz
        rw [hS.left z (le_of_lt hz)]
      rw [this.deriv_eq]; simp
  have hpX : ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ y, deriv (fun y => f (X₀ y)) y = deriv f (X₀ y) * ((S (X₀ y)).ρ)⁻¹ :=
    fun hf y => (((hf.differentiable (by simp)) _).hasDerivAt.comp y (hXD y)).deriv
  have hXabs : ∀ y, L ≤ |y| → L₀ < |X₀ y| := by
    intro y hy
    rcases le_abs.1 hy with h | h
    · exact (hXr y h).trans_le (le_abs_self _)
    · exact lt_abs.2 (Or.inr (by linarith [hXl y (by linarith)]))
  have hd : RData (fun y => p (X₀ y)) (fun y => q (X₀ y)) L :=
    ⟨hps.comp hXs, hqs.comp hXs, fun y hy => by
      rw [hpX hps, hpX hqs, hflat (fun S => S.u + 3 * S.sound) _ (hXabs y hy),
        hflat (fun S => S.u - 3 * S.sound) _ (hXabs y hy)]
      simp⟩
  have hm : ∀ y, 0 ≤ deriv (fun y => p (X₀ y)) y ∧ 0 ≤ deriv (fun y => q (X₀ y)) y := by
    intro y
    rw [hpX hps, hpX hqs]
    have := inv_nonneg.2 (hS.pos (X₀ y)).1.le
    exact ⟨mul_nonneg hS.mono_plus.deriv_nonneg this, mul_nonneg hS.mono_minus.deriv_nonneg this⟩
  have hbd : ∀ {f : State → ℝ}, Monotone (fun x => f (S x)) → ∀ x, f (S (-L₀)) ≤ f (S x) ∧ f (S x) ≤ f (S L₀) := by
    intro f hf x
    have h0 := hS.L₀_nonneg
    constructor
    · have := hf (min_le_left x (-L₀))
      simp only at this
      rwa [hS.left _ (min_le_right _ _)] at this
    · have := hf (le_max_left x L₀)
      simp only at this
      rwa [hS.right _ (le_max_right _ _)] at this
  set mid : ℝ := (p (-L₀) - q L₀) / 6 with hmid
  set cm : ℝ := (p L₀ - q (-L₀)) / 6 with hcm
  have hmid0 : 0 < mid := by
    have := hS.noVacuum
    simp only [hmid, hp, hq]; linarith
  have hrange : ∀ x x', mid ≤ (p x - q x') / 6 ∧ (p x - q x') / 6 ≤ cm := by
    intro x x'
    have h1 := hbd (f := fun S => S.u + 3 * S.sound) hS.mono_plus x
    have h2 := hbd (f := fun S => S.u - 3 * S.sound) hS.mono_minus x'
    simp only [hmid, hcm, hp, hq]
    constructor <;> linarith
  have hmc : mid ≤ cm := (hrange 0 0).1.trans (hrange 0 0).2
  have hrange' : ∀ x x', (p x - q x') / 6 ∈ Ioo (mid / 2) (cm + 1) := fun x x' =>
    ⟨by linarith [(hrange x x').1], by linarith [(hrange x x').2]⟩
  obtain ⟨F, c₀, V, hF, hlaw⟩ := exists_speed hK₀ (a := mid / 2) (b := cm + 1) (by positivity) (by linarith)
  have hF' : ∀ c ∈ Ioo (mid / 2) (cm + 1), 0 ≤ deriv F c := by
    intro c hc
    have e1 : F =ᶠ[𝓝 c] fun c => K₀ * c ^ 4 := by
      filter_upwards [isOpen_Ioo.mem_nhds hc] with z hz using hlaw z hz
    rw [e1.deriv_eq, ((hasDerivAt_pow 4 c).const_mul K₀).deriv]
    have : 0 < c := by linarith [hc.1]
    positivity
  obtain ⟨δ, hδ, r, s, hr0, hs0, hsr, hss, heq, hval⟩ := diagonal_global_past hF.smooth hF.pos hF.lower hF.upper
    hd.smooth_r hd.smooth_s (monotone_of_deriv_nonneg (hd.smooth_r.differentiable (by simp)) fun y => (hm y).1)
    (monotone_of_deriv_nonneg (hd.smooth_s.differentiable (by simp)) fun y => (hm y).2) hd.flat
    fun y y' => hF' _ (hrange' _ _)
  have hsol : GSol F δ r s := ⟨hsr, hss, fun t ht y => (heq t ht y).1, fun t ht y => (heq t ht y).2⟩
  have hexp : ExpSol F c₀ V K₀ (mid / 2) (cm + 1) L δ r s := by
    refine ⟨hF, hsol, hδ, by positivity, hK₀, hL0, hlaw, fun y y' => ?_, fun y hy => ?_, fun y => ?_, fun t ht y => ?_⟩
    · rw [hr0, hs0]; exact hrange' _ _
    · rw [hr0, hs0]; exact hd.flat y hy
    · rw [hr0, hs0]; exact hm y
    · obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := hval t ht y
      rw [hx, hx']; exact hrange' _ _
  have hst : ∀ y, (expRef K₀ r s).state 0 y = S (X₀ y) := by
    intro y
    rw [expRef_state, hr0, hs0]
    refine Eq.trans ?_ (hSK (X₀ y)).2.symm
    simp only [hp, hq]
    congr 1 <;> ring
  refine ⟨F, c₀, V, K₀, mid / 2, cm + 1, L, δ, r, s, fun _ => X₀, hexp, ?_, hX0, hXsurj, fun y => ?_, hst⟩
  · have e1 : S (X₀ (-L)) = S (-L₀) := hS.left _ (hXl _ le_rfl).le
    have e2 : S (X₀ L) = S L₀ := hS.right _ (hXr _ le_rfl).le
    refine ⟨(hSK _).1, (hSK _).1, (hSK _).2, (hSK _).2, ?_, ?_, ?_, ?_⟩
    · rw [hr0]; simp only [hp, e1]
    · rw [hs0]; simp only [hq, e1]
    · rw [hr0]; simp only [hp, e2]
    · rw [hs0]; simp only [hq, e2]
  · refine (hXD y).congr_deriv ?_
    rw [← hst y]; simp only [Ref.state, inv_inv]

private theorem rarefactionConnected_of_datum {L₀ : ℝ} {S : ℝ → State} (hS : IsExpandingDatum L₀ S) :
    RarefactionConnected (S (-L₀)) (S L₀) := by
  have hL := hS.L₀_nonneg
  have h1 := hS.mono_plus (show -L₀ ≤ L₀ by linarith)
  have h2 := hS.mono_minus (show -L₀ ≤ L₀ by linarith)
  have h3 := hS.noVacuum
  simp only at h1 h2
  obtain ⟨K, hK⟩ := hS.entropy
  have hK' : ∀ x, (S x).θ * (S x).ρ ^ (-(2 / 3) : ℝ) = K := by
    intro x
    have hρ := (hS.pos x).1
    rw [hK x, mul_assoc, ← Real.rpow_add hρ]
    norm_num
  refine ⟨(hS.pos _).1, (hS.pos _).2, (hS.pos _).1, (hS.pos _).2, (hK' _).trans (hK' _).symm, ?_, ?_, ?_⟩ <;>
    unfold midSound <;> linarith

set_option maxHeartbeats 2000000 in
/-- **Lemma 5.7:** an expanding flow is smooth for all times, and it turns into rarefaction waves. -/
theorem expanding_flow_exists {L₀ : ℝ} {S : ℝ → State} (hS : IsExpandingDatum L₀ S) :
    ∃ (m B : ℝ) (C : ℕ → ℝ) (U : ℝ → ℝ → State) (G : Ref) (X : ℝ → ℝ → ℝ), IsExpandingFlow L₀ m B C S U G X := by
  obtain ⟨F, c₀, V, K₀, a, b, L, δ, r, s, X₀, h, e, hX00, hXsurj, hXD, hst⟩ := exists_expSol hS
  obtain ⟨X, Y, hX⟩ := h.exists_X
  have hconn := rarefactionConnected_of_datum hS
  have hK := h.K_pos
  have ha := h.a_pos
  have hb := h.b_pos
  have hab : a ≤ b := ((h.range 0 0).1.trans (h.range 0 0).2).le
  have hV := h.speed.V_pos.le
  have hL := h.L_nonneg
  -- the box
  obtain ⟨N, hN0, hN⟩ := h.rs_bounded
  obtain ⟨m, M, hm, hM, hbox⟩ := stC_box hK ha hN0 hab
  have huN : ∀ t ≥ 0, ∀ t' ≥ 0, ∀ y y', |(r t y + s t' y') / 2| ≤ N := by
    intro t ht t' ht' y y'
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le (r t y) (s t' y'), (hN t ht y).1, (hN t' ht' y').2]
  have hG : ∀ t ≥ 0, ∀ y, ((expRef K₀ r s).state t y).InBox m M ∧ m ≤ (expRef K₀ r s).τ t y ∧ (expRef K₀ r s).τ t y ≤ M := by
    intro t ht y
    have := hbox _ (Ioo_subset_Icc_self (h.range_t ht ht y y)) _ (huN t ht t ht y y)
    rw [expRef_state]
    exact this
  have hboxA : (S (-L₀)).InBox m M := by
    rw [← h.state_left e le_rfl (y := -(L + V * 0)) le_rfl]; exact (hG 0 le_rfl _).1
  have hboxB : (S L₀).InBox m M := by
    rw [← h.state_right e le_rfl (y := L + V * 0) le_rfl]; exact (hG 0 le_rfl _).1
  have hboxM : (midState (S (-L₀)) (S L₀)).InBox m M := by
    rw [midState, e.isentropic_eq, e.midSound_eq]
    refine (hbox _ (Ioo_subset_Icc_self (h.range (-L) L)) _ ?_).1
    have h1 := huN 0 le_rfl 0 le_rfl (-L) L
    have h2 : (S (-L₀)).u + 3 * ((S (-L₀)).sound - (r 0 (-L) - s 0 L) / 6) = (r 0 (-L) + s 0 L) / 2 := by
      have := e.rA; linarith
    rwa [h2]
  -- the time zero
  have hX0 : ∀ y, X 0 y = X₀ 0 y := by
    intro y
    have h1 : ∀ y, HasDerivAt (fun y => X 0 y - X₀ 0 y) 0 y := fun y =>
      ((hX.Xy 0 (h.neg_lt le_rfl) y).fun_sub (hXD y)).congr_deriv (by ring)
    have h2 := is_const_of_deriv_eq_zero (fun y => (h1 y).differentiableAt) (fun y => (h1 y).deriv) y 0
    simp only [hX.base, hX00, sub_zero] at h2
    linarith
  have hinit : flowU K₀ r s Y 0 = S := by
    funext x
    have h1 := hX.XY 0 (h.neg_lt le_rfl) x
    rw [hX0] at h1
    change (expRef K₀ r s).state 0 (Y 0 x) = S x
    rw [hst, h1]
  -- the bounds
  obtain ⟨C₁, hC₁0, hC₁, hC₁k⟩ := h.estimates
  obtain ⟨C₂, hC₂0, hC₂, hC₂k⟩ := h.mirror.estimates
  have hs1 : ∀ t, ∀ y, deriv (fun y => -s t (-y)) y = deriv (s t) (-y) := fun t y => deriv_neg_reflect (s t) y
  have hs2 : ∀ t, ∀ y, deriv (deriv fun y => -s t (-y)) y = -deriv (deriv (s t)) (-y) := by
    intro t y
    rw [show (deriv fun y => -s t (-y)) = fun y => deriv (s t) (-y) from funext (hs1 t), deriv_comp_neg]
  obtain ⟨B₀, hB₀0, hB₀⟩ := h.second_le
  obtain ⟨C₃, hC₃0, hC₃⟩ := hX.late h e hm hM hconn hboxA hboxB hboxM fun t ht y => (hG t ht y).1
  choose! D₁ hD₁0 hD₁ using hC₁k
  choose! D₂ hD₂0 hD₂ using hC₂k
  set P : ℝ := K₀ * (3 * b ^ 2) / (K₀ * a ^ 3) ^ 2 + 6 / 5 * b with hP
  have hP0 : 0 ≤ P := by positivity
  set C₀ : ℝ := C₁ + C₂ + C₃ + P + L + V with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨m, M, fun k => if k < 2 then C₀ else B₀ * (D₁ k + D₂ k), flowU K₀ r s Y, expRef K₀ r s, X, ?_⟩
  have hra : ∀ t ≥ 0, ∀ y, (expRef K₀ r s).a t y = (deriv (r t) y + deriv (s t) y) / 2 := fun t ht y =>
    (h.derivs (h.neg_lt ht) y).1.deriv
  refine
    { init := hinit
      flow := fun T hT => hX.isSmoothFlow h e hT
      m_pos := hm
      one_le_B := hM
      box := fun t ht x => (hG t ht _).1
      boxG := fun t ht y => ?_
      smooth_τ := fun t ht y => (h.smooth_τ.at (h.neg_lt ht) y).of_le two_le_infty
      smooth_u := fun t ht y => (h.smooth_u.at (h.neg_lt ht) y).of_le two_le_infty
      smooth_θ := fun t ht y => (h.smooth_θ.at (h.neg_lt ht) y).of_le two_le_infty
      base := hX.base
      space := fun t ht y => ⟨hX.Xy t (h.neg_lt ht) y, (hX.Xt t (h.neg_lt ht) y).hasDerivWithinAt⟩
      state := fun t ht y => ?_
      mass := fun t ht y => ?_
      energy := fun t ht y => ?_
      momentum := fun t ht y => ?_
      slope := fun t ht y => ?_
      second := fun k hk t ht => ?_
      conn := hconn
      boxM := hboxM
      late := fun t ht x => ?_ }
  · obtain ⟨⟨-, -, h3, h4, h5⟩, h1, h2⟩ := hG t ht y
    exact ⟨h1, h2, h3, h4, h5⟩
  · change _ = (expRef K₀ r s).state t (Y t (X t y))
    rw [hX.YX t (h.neg_lt ht)]
  · rw [hra t ht y]; exact (h.derivs (h.neg_lt ht) y).2.2.2.1.deriv
  · rw [hra t ht y]; exact (h.derivs (h.neg_lt ht) y).2.2.2.2.1.deriv
  · obtain ⟨-, -, -, -, -, h6, h7⟩ := h.derivs (h.neg_lt ht) y
    rw [Ref.r₀, h6.deriv, h7.deriv]; ring
  · have h1t : 0 < 1 + t := by linarith
    have p1 := h.slope_nonneg ht y
    have p2 := h.slope_nonneg_s ht y
    have p3 := hC₁ t ht y
    have p4 := hC₂ t ht (-y)
    rw [hs1, neg_neg] at p4
    obtain ⟨-, d2, d3, -, -, -, -⟩ := h.derivs (h.neg_lt ht) y
    have hc := h.range_t ht ht y y
    simp only [Nat.zero_lt_two, if_true]
    rw [hra t ht y, d2.deriv, Ref.b, d3.deriv]
    set c := (r t y - s t y) / 6 with hcdef
    have hc0 : 0 < c := ha.trans hc.1
    set α := deriv (r t) y
    set β := deriv (s t) y
    have hcy : |(α - β) / 6| ≤ (α + β) / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hαβ : 0 ≤ (α + β) / 2 := by positivity
    refine ⟨hαβ, ?_, ?_, fun hy => ?_⟩
    · rw [le_div_iff₀ h1t] at p3 p4 ⊢
      have : 0 ≤ C₃ + P + L + V := by positivity
      rw [hC₀]; nlinarith
    · have q1 : |-(K₀ * (3 * c ^ 2 * ((α - β) / 6))) / (K₀ * c ^ 3) ^ 2| ≤
          K₀ * (3 * b ^ 2) / (K₀ * a ^ 3) ^ 2 * ((α + β) / 2) := by
        have e1 : -(K₀ * (3 * c ^ 2 * ((α - β) / 6))) / (K₀ * c ^ 3) ^ 2 =
            -(K₀ * (3 * c ^ 2) / (K₀ * c ^ 3) ^ 2 * ((α - β) / 6)) := by ring
        rw [e1, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
        have := hc.1.le
        have := hc.2.le
        gcongr
      have q2 : |3 / 5 * (2 * c * ((α - β) / 6))| ≤ 6 / 5 * b * ((α + β) / 2) := by
        have e1 : 3 / 5 * (2 * c * ((α - β) / 6)) = 6 / 5 * c * ((α - β) / 6) := by ring
        rw [e1, abs_mul, abs_of_nonneg (by positivity)]
        have := hc.2.le
        gcongr
      calc _ ≤ P * ((α + β) / 2) := by rw [hP, add_mul]; exact add_le_add q1 q2
        _ ≤ C₀ * ((α + β) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hαβ
          have : 0 ≤ C₁ + C₂ + C₃ + L + V := by positivity
          rw [hC₀]; linarith
    · have hy' : L + V * t ≤ |y| := by
        refine le_trans ?_ hy
        have : 0 ≤ (C₁ + C₂ + C₃ + P) * (1 + t) := by positivity
        rw [hC₀]; nlinarith [mul_nonneg hL ht]
      have z1 := h.flat_t ht hy'
      have z2 := h.mirror.flat_t ht (y := -y) (by rwa [abs_neg])
      rw [hs1, neg_neg] at z2
      change (deriv (r t) y + deriv (s t) y) / 2 = 0
      rw [z1, z2]; ring
  · have h1t : 0 < 1 + t := by linarith
    have hk' : ¬ k < 2 := not_lt.2 hk
    simp only [hk', if_false]
    obtain ⟨g1, g2⟩ := hD₁ k hk t ht
    obtain ⟨g3, g4⟩ := hD₂ k hk t ht
    have g3' : ∀ y, |deriv (deriv (s t)) y| + deriv (s t) y ^ 2 ≤ D₂ k * (1 + t) ^ (-(1 / 2) : ℝ) := by
      intro y
      have := g3 (-y)
      rwa [hs1, hs2, neg_neg, abs_neg] at this
    have g4' : (∫⁻ y, ENNReal.ofReal (|deriv (deriv (s t)) y| + deriv (s t) y ^ 2)) ≤
        ENNReal.ofReal (D₂ k * (1 + t) ^ (-1 + 1 / (k : ℝ))) := by
      rw [← lintegral_neg_eq_self]
      refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) g4
      rw [hs1, hs2, abs_neg]
    constructor
    · intro y
      refine (hB₀ t ht y).trans ?_
      calc _ ≤ B₀ * (D₁ k * (1 + t) ^ (-(1 / 2) : ℝ) + D₂ k * (1 + t) ^ (-(1 / 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add (g1 y) (g3' y)) hB₀0
        _ = _ := by ring
    · have hp : 0 ≤ (1 + t) ^ (-1 + 1 / (k : ℝ)) := Real.rpow_nonneg h1t.le _
      have hmeas : Measurable fun y => ENNReal.ofReal (|deriv (deriv (s t)) y| + deriv (s t) y ^ 2) := by
        have hs : SmO δ s := h.sol.smooth_s
        have c1 := hs.dy.continuous_y (h.neg_lt ht)
        have c2 := hs.dy.dy.continuous_y (h.neg_lt ht)
        exact ENNReal.continuous_ofReal.measurable.comp (c2.abs.add (c1.pow 2)).measurable
      calc _ ≤ ∫⁻ y, ENNReal.ofReal B₀ * (ENNReal.ofReal (|deriv (deriv (r t)) y| + deriv (r t) y ^ 2) +
              ENNReal.ofReal (|deriv (deriv (s t)) y| + deriv (s t) y ^ 2)) := by
            refine lintegral_mono fun y => ?_
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hB₀0]
            exact ENNReal.ofReal_le_ofReal (hB₀ t ht y)
        _ = ENNReal.ofReal B₀ * ((∫⁻ y, ENNReal.ofReal (|deriv (deriv (r t)) y| + deriv (r t) y ^ 2)) +
              ∫⁻ y, ENNReal.ofReal (|deriv (deriv (s t)) y| + deriv (s t) y ^ 2)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hmeas]
        _ ≤ ENNReal.ofReal B₀ * (ENNReal.ofReal (D₁ k * (1 + t) ^ (-1 + 1 / (k : ℝ))) +
              ENNReal.ofReal (D₂ k * (1 + t) ^ (-1 + 1 / (k : ℝ)))) := by gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_add (mul_nonneg (hD₁0 k hk) hp) (mul_nonneg (hD₂0 k hk) hp), ← ENNReal.ofReal_mul hB₀0]
            congr 1; ring
  · have ht0 : 0 < t := by linarith
    simp only [Nat.zero_lt_two, if_true]
    obtain ⟨g1, g2⟩ := hC₃ t ht x
    have hle : C₃ ≤ C₀ := by
      have : 0 ≤ C₁ + C₂ + P + L + V := by positivity
      rw [hC₀]; linarith
    exact ⟨g1.trans (div_le_div_of_nonneg_right hle ht0.le), fun hx =>
      g2 ((mul_le_mul_of_nonneg_right hle ht0.le).trans hx)⟩

end GasFollowsEuler
