-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.EntropyBalanceAuxG

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): the correction with any radius of the cut-off

The lemmas of `EntropyBalanceAuxC` to `EntropyBalanceAuxE` for the correction whose cut-off radius is any measurable function of the
time, and with a weight that is integrable in the mass coordinate.
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation EntAux

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ} {w : ℝ → ℝ → ℝ} {ϱ : ℝ → ℝ}

/-- The correction with the radius `ϱ(t)` of the cut-off. -/
noncomputable def corR (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ϱ : ℝ → ℝ) (t y' : ℝ) (v : Vec3) : ℝ :=
  corrector χ₁ χ₄ (ϱ t) (F.a t y') (F.b t y') (F.θ t y') (F.u t y') v

/-- Its derivative `∂_t φ + V ∂_y φ`. -/
noncomputable def corRD (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ϱ : ℝ → ℝ) (t y' : ℝ) (V : Vec3 → ℝ) (v : Vec3) : ℝ :=
  deriv (fun s => corR F χ₁ χ₄ ϱ s y' v) t + V v * deriv (fun y'' => corR F χ₁ χ₄ ϱ t y'' v) y'

lemma corR_joint (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄)
    (hϱ : Measurable ϱ) :
    Measurable fun q : (ℝ × ℝ) × Vec3 => corR F χ₁ χ₄ ϱ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2 :=
  corrector_meas h₁ h₄ (hϱ.comp (pj_cont.measurable.comp (measurable_fst.comp measurable_fst)))
    ((a_gl h).comp measurable_fst) ((b_gl h).comp measurable_fst) ((θ_gl h).comp measurable_fst)
    ((u_gl h).comp measurable_fst) measurable_snd

noncomputable def corG (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ϱ : ℝ → ℝ) (t y' : ℝ) (v : Vec3) : ℝ :=
  corrector χ₁ χ₄ (ϱ t) (ext0 F (fun q => F.a q.1 q.2) (t, y')) (ext0 F (fun q => F.b q.1 q.2) (t, y'))
    (ext0 F (fun q => F.θ q.1 q.2) (t, y')) (ext0 F (fun q => F.u q.1 q.2) (t, y')) v

lemma corG_meas {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄) (hϱ : Measurable ϱ) :
    Measurable fun q : (ℝ × ℝ) × Vec3 => corG F χ₁ χ₄ ϱ q.1.1 q.1.2 q.2 := by
  refine corrector_meas h₁ h₄ (hϱ.comp measurable_fst.fst)
    ((ext0_meas fun q hq => ?_).comp measurable_fst) ((ext0_meas fun q hq => ?_).comp measurable_fst)
    ((ext0_meas fun q hq => ?_).comp measurable_fst) ((ext0_meas fun q hq => ?_).comp measurable_fst) measurable_snd
  · exact (slope_cont hq.1).1
  · exact (slope_cont hq.2).1
  · exact hq.2.continuousAt
  · exact hq.1.continuousAt

lemma corG_eq {χ₁ χ₄ : Vec3 → ℝ} {q : ℝ × ℝ} (hq : q ∈ smoothSet F) (v : Vec3) :
    corG F χ₁ χ₄ ϱ q.1 q.2 v = corR F χ₁ χ₄ ϱ q.1 q.2 v := by
  unfold corG corR
  rw [ext0_eq hq, ext0_eq hq, ext0_eq hq, ext0_eq hq]

lemma corG_ev {χ₁ χ₄ : Vec3 → ℝ} {q : ℝ × ℝ} (hq : q ∈ smoothSet F) (v : Vec3) :
    (fun q : ℝ × ℝ => corG F χ₁ χ₄ ϱ q.1 q.2 v) =ᶠ[𝓝 q] fun q => corR F χ₁ χ₄ ϱ q.1 q.2 v := by
  filter_upwards [(smoothSet_open F).mem_nhds hq] with q' hq'
  exact corG_eq hq' v

lemma corG_deriv {χ₁ χ₄ : Vec3 → ℝ} {t y' : ℝ} (hq : (t, y') ∈ smoothSet F) (v : Vec3) :
    deriv (fun s => corG F χ₁ χ₄ ϱ s y' v) t = deriv (fun s => corR F χ₁ χ₄ ϱ s y' v) t ∧
      deriv (fun y'' => corG F χ₁ χ₄ ϱ t y'' v) y' = deriv (fun y'' => corR F χ₁ χ₄ ϱ t y'' v) y' := by
  have h1 := corG_ev (χ₁ := χ₁) (χ₄ := χ₄) (ϱ := ϱ) hq v
  constructor
  · have h2 : Tendsto (fun s : ℝ => (s, y')) (𝓝 t) (𝓝 (t, y')) :=
      (by fun_prop : Continuous fun s : ℝ => (s, y')).tendsto t
    exact Filter.EventuallyEq.deriv_eq (h2.eventually h1)
  · have h2 : Tendsto (fun s : ℝ => (t, s)) (𝓝 y') (𝓝 (t, y')) :=
      (by fun_prop : Continuous fun s : ℝ => (t, s)).tendsto y'
    exact Filter.EventuallyEq.deriv_eq (h2.eventually h1)

/-- A derivative that exists on a measurable set is measurable there. -/
lemma deriv_param_meas {α : Type*} [MeasurableSpace α] {k : ℝ × α → ℝ} (hk : Measurable k) {s : α → ℝ}
    (hs : Measurable s) (hd : ∀ a, DifferentiableAt ℝ (fun q => k (q, a)) (s a)) :
    Measurable fun a => deriv (fun q => k (q, a)) (s a) := by
  have hlim : ∀ a, Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1))⁻¹ • (k (s a + 1 / ((n : ℝ) + 1), a) - k (s a, a)))) atTop
      (𝓝 (deriv (fun q => k (q, a)) (s a))) := by
    intro a
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hd a).hasDerivAt)
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).ne'
    exact h1.comp h2
  refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr hlim)
  have h1 : Measurable fun a => k (s a + 1 / ((n : ℝ) + 1), a) := hk.comp ((hs.add_const _).prodMk measurable_id)
  have h2 : Measurable fun a => k (s a, a) := hk.comp (hs.prodMk measurable_id)
  have h3 : Measurable fun a => (1 / ((n : ℝ) + 1))⁻¹ * (k (s a + 1 / ((n : ℝ) + 1), a) - k (s a, a)) :=
    measurable_const.mul (h1.sub h2)
  exact h3

lemma corG_dt_meas {α : Type*} [MeasurableSpace α] {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄)
    (hϱ : Measurable ϱ) {s₁ s₂ : α → ℝ} {v : α → Vec3} (hs₁ : Measurable s₁) (hs₂ : Measurable s₂) (hv : Measurable v)
    (hd : ∀ a, DifferentiableAt ℝ (fun s => corG F χ₁ χ₄ ϱ s (s₂ a) (v a)) (s₁ a)) :
    Measurable fun a => deriv (fun s => corG F χ₁ χ₄ ϱ s (s₂ a) (v a)) (s₁ a) := by
  have hm : Measurable fun b : ℝ × α => ((b.1, s₂ b.2), v b.2) :=
    (measurable_fst.prodMk (hs₂.comp measurable_snd)).prodMk (hv.comp measurable_snd)
  exact deriv_param_meas (k := fun b : ℝ × α => corG F χ₁ χ₄ ϱ b.1 (s₂ b.2) (v b.2))
    ((corG_meas (F := F) h₁ h₄ hϱ).comp hm) hs₁ hd

lemma corG_dy_meas {α : Type*} [MeasurableSpace α] {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄)
    (hϱ : Measurable ϱ) {s₁ s₂ : α → ℝ} {v : α → Vec3} (hs₁ : Measurable s₁) (hs₂ : Measurable s₂) (hv : Measurable v)
    (hd : ∀ a, DifferentiableAt ℝ (fun s => corG F χ₁ χ₄ ϱ (s₁ a) s (v a)) (s₂ a)) :
    Measurable fun a => deriv (fun s => corG F χ₁ χ₄ ϱ (s₁ a) s (v a)) (s₂ a) := by
  have hm : Measurable fun b : ℝ × α => ((s₁ b.2, b.1), v b.2) :=
    ((hs₁.comp measurable_snd).prodMk measurable_fst).prodMk (hv.comp measurable_snd)
  exact deriv_param_meas (k := fun b : ℝ × α => corG F χ₁ χ₄ ϱ (s₁ b.2) b.1 (v b.2))
    ((corG_meas (F := F) h₁ h₄ hϱ).comp hm) hs₂ hd

/-- The derivative of the correction along the flow of the gas is measurable. -/
lemma corRD_joint (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : Continuous χ₁) (h₄ : Continuous χ₄)
    (hϱ : Measurable ϱ) (hd : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3,
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => corR F χ₁ χ₄ ϱ q.1 q.2 v) (t, y')) :
    Measurable fun q : (ℝ × ℝ) × Vec3 => corRD F χ₁ χ₄ ϱ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2)
      (fun v => v 0 * dens (fun v => f q.1.1 (q.1.2, v)) - massFlux fun v => f q.1.1 (q.1.2, v)) q.2 := by
  have hs1 : Measurable fun q : (ℝ × ℝ) × Vec3 => pj t₀ T q.1.1 := pj_cont.measurable.comp measurable_fst.fst
  have hs2 : Measurable fun q : (ℝ × ℝ) × Vec3 => y (pj t₀ T q.1.1) q.1.2 := (y_cont h).measurable.comp measurable_fst
  have hcd : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3,
      DifferentiableAt ℝ (fun q : ℝ × ℝ => corG F χ₁ χ₄ ϱ q.1 q.2 v) (t, y') := fun t ht y' v =>
    ((hd t ht y' v).congr_of_eventuallyEq (corG_ev (mem_smoothSet h.ref ht y') v)).differentiableAt (by norm_num)
  have m1 := corG_dt_meas (F := F) h₁ h₄ hϱ hs1 hs2 measurable_snd fun q =>
    DifferentiableAt.comp (f := fun s : ℝ => (s, y (pj t₀ T q.1.1) q.1.2)) (pj t₀ T q.1.1)
      (hcd _ (pj_mem h.hT q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2) (by fun_prop)
  have m2 := corG_dy_meas (F := F) h₁ h₄ hϱ hs1 hs2 measurable_snd fun q =>
    DifferentiableAt.comp (f := fun s : ℝ => (pj t₀ T q.1.1, s)) (y (pj t₀ T q.1.1) q.1.2)
      (hcd _ (pj_mem h.hT q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2) (by fun_prop)
  have m3 : Measurable fun q : (ℝ × ℝ) × Vec3 => q.2 0 * dens (fun v => f q.1.1 (q.1.2, v)) -
      massFlux fun v => f q.1.1 (q.1.2, v) :=
    (snd0.mul ((dens_meas h.sol.meas).comp measurable_fst)).sub ((flux_joint h.sol.meas).comp measurable_fst)
  have m4 := m1.add (m3.mul m2)
  have he : (fun q : (ℝ × ℝ) × Vec3 => corRD F χ₁ χ₄ ϱ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2)
      (fun v => v 0 * dens (fun v => f q.1.1 (q.1.2, v)) - massFlux fun v => f q.1.1 (q.1.2, v)) q.2) =
      fun q : (ℝ × ℝ) × Vec3 => deriv (fun s => corG F χ₁ χ₄ ϱ s (y (pj t₀ T q.1.1) q.1.2) q.2) (pj t₀ T q.1.1) +
        (q.2 0 * dens (fun v => f q.1.1 (q.1.2, v)) - massFlux fun v => f q.1.1 (q.1.2, v)) *
          deriv (fun s => corG F χ₁ χ₄ ϱ (pj t₀ T q.1.1) s q.2) (y (pj t₀ T q.1.1) q.1.2) := by
    funext q
    have hq := mem_smoothSet h.ref (pj_mem h.hT q.1.1) (y (pj t₀ T q.1.1) q.1.2)
    have hq2 := corG_deriv (χ₁ := χ₁) (χ₄ := χ₄) (ϱ := ϱ) hq q.2
    unfold corRD
    rw [hq2.1, hq2.2]
  rw [he]
  exact m4

structure CBR (F : Ref) (w : ℝ → ℝ → ℝ) (t₀ T : ℝ) (χ₁ χ₄ : Vec3 → ℝ) (ϱ : ℝ → ℝ) (K : ℝ) : Prop where
  c₁ : Continuous χ₁
  c₄ : Continuous χ₄
  m : Measurable ϱ
  nonneg : 0 ≤ K
  w0 : ∀ t ∈ Icc t₀ T, ∀ y', 0 ≤ w t y'
  w1 : ∀ t ∈ Icc t₀ T, ∀ y', w t y' ≤ K
  diff : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, ContDiffAt ℝ 1 (fun q : ℝ × ℝ => corR F χ₁ χ₄ ϱ q.1 q.2 v) (t, y')
  b : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, |corR F χ₁ χ₄ ϱ t y' v| ≤ w t y'
  bt : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, |deriv (fun s => corR F χ₁ χ₄ ϱ s y' v) t| ≤ w t y'
  by' : ∀ t ∈ Icc t₀ T, ∀ y', ∀ v : Vec3, |deriv (fun y'' => corR F χ₁ χ₄ ϱ t y'' v) y'| ≤ w t y'

noncomputable def corTm (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ϱ : ℝ → ℝ) (t₀ T : ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (q : (ℝ × ℝ) × Vec3) : ℝ :=
  Q (fun w => f q.1.1 (q.1.2, w)) q.2 * corR F χ₁ χ₄ ϱ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2 +
    f q.1.1 (q.1.2, q.2) * corRD F χ₁ χ₄ ϱ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2)
      (fun v => v 0 * dens (fun v => f q.1.1 (q.1.2, v)) - massFlux fun v => f q.1.1 (q.1.2, v)) q.2

lemma corTm_meas (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ} (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K) :
    Measurable (corTm F χ₁ χ₄ ϱ t₀ T y f) :=
  ((Q_joint h.sol.meas).mul (corR_joint h hcb.c₁ hcb.c₄ hcb.m)).add
    ((f_joint h.sol.meas).mul (corRD_joint h hcb.c₁ hcb.c₄ hcb.m hcb.diff))

lemma corRD_bound {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ} (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K) {D d m : ℝ} (hd0 : 0 ≤ d)
    (hdD : d ≤ D) (hm : |m| ≤ D) {t : ℝ} (ht : t ∈ Icc t₀ T) (y' : ℝ) (v : Vec3) :
    |corRD F χ₁ χ₄ ϱ t y' (fun v => v 0 * d - m) v| ≤ w t y' * (1 + 2 * D) * ang v := by
  have hK := hcb.w0 t ht y'
  have hD0 : 0 ≤ D := hd0.trans hdD
  have hav := one_le_ang v
  have e1 : |v 0 * d - m| ≤ 2 * D * ang v := by
    calc _ ≤ |v 0 * d| + |m| := abs_sub _ _
      _ ≤ ang v * D + D * ang v := by
          rw [abs_mul, abs_of_nonneg hd0]
          exact add_le_add (mul_le_mul (abs_v0_le v) hdD hd0 (ang_pos v).le) (hm.trans (by nlinarith))
      _ = _ := by ring
  unfold corRD
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have e2 := mul_le_mul e1 (hcb.by' t ht y' v) (abs_nonneg _) (by positivity)
  have e3 := hcb.bt t ht y' v
  calc _ ≤ w t y' * ang v + 2 * D * ang v * w t y' := add_le_add (e3.trans (by nlinarith)) e2
    _ = _ := by ring

lemma s_corR (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ} (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K) (q x : ℝ) :
   Measurable fun v => corR F χ₁ χ₄ ϱ (pj t₀ T q) (y (pj t₀ T q) x) v :=
    (corR_joint h hcb.c₁ hcb.c₄ hcb.m).comp (measurable_prodMk_left (x := (q, x)))

lemma s_corRD (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ} (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K) (q x : ℝ) :
   Measurable fun v => corRD F χ₁ χ₄ ϱ (pj t₀ T q) (y (pj t₀ T q) x)
      (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v :=
    (corRD_joint h hcb.c₁ hcb.c₄ hcb.m hcb.diff).comp (measurable_prodMk_left (x := (q, x)))

lemma term_vel' (hp : 6 < p) (hW : 0 ≤ W) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K' ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → Measurable (Q g) → ∀ (k : ℝ) (φ ψ : Vec3 → ℝ), 0 ≤ k → Measurable φ →
      Measurable ψ → (∀ v, |φ v| ≤ k) → (∀ v, |ψ v| ≤ k * D * ang v) →
      (∫⁻ v, ENNReal.ofReal |Q g v * φ v|) + (∫⁻ v, ENNReal.ofReal |g v * ψ v|) ≤ ENNReal.ofReal (K' * k) ∧
      Integrable (fun v => Q g v * φ v) ∧ Integrable (fun v => g v * ψ v) := by
  obtain ⟨KQ, hKQ, hQ⟩ := Q_vel hp hW
  set D' : ℝ := W * angInt (p - 2) with hD'
  have hD0 : 0 ≤ D' := mul_nonneg hW (angInt_nonneg _)
  refine ⟨KQ + D * D', by positivity, fun g hg hQm k φ ψ hk hφ hψ hφb hψb => ?_⟩
  have i1 : (∫⁻ v, ENNReal.ofReal |Q g v * φ v|) ≤ ENNReal.ofReal (k * KQ) := by
    calc _ ≤ ∫⁻ v, ENNReal.ofReal k * ENNReal.ofReal |Q g v| := by
          refine lintegral_mono fun v => ?_
          rw [abs_mul, mul_comm, ← ENNReal.ofReal_mul hk]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hφb v) (abs_nonneg _))
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hk]
          exact mul_le_mul' le_rfl (hQ _ hg hQm)
  have i2 : (∫⁻ v, ENNReal.ofReal |g v * ψ v|) ≤ ENNReal.ofReal (k * D * D') := by
    calc _ ≤ ∫⁻ v, ENNReal.ofReal (k * D) * ENNReal.ofReal (ang v * g v) := by
          refine lintegral_mono fun v => ?_
          rw [abs_mul, abs_of_nonneg (hg.nonneg v), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          calc _ ≤ g v * (k * D * ang v) := mul_le_mul_of_nonneg_left (hψb v) (hg.nonneg v)
            _ = _ := by ring
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity : 0 ≤ k * D)]
          exact mul_le_mul' le_rfl (ang_vel hp hW hg)
  refine ⟨?_, ⟨(hQm.mul hφ).aestronglyMeasurable, ?_⟩, ⟨(hg.meas.mul hψ).aestronglyMeasurable, ?_⟩⟩
  · refine (add_le_add i1 i2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    exact i1.trans_lt ENNReal.ofReal_lt_top
  · rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    exact i2.trans_lt ENNReal.ofReal_lt_top

/-- The terms with the correction at one time and almost every `x`, with the weight. -/
lemma corTm_bound (h : Ctx c p W t₀ T x₀ F A r f f₀ y) :
    ∃ K' ≥ (0 : ℝ), ∀ {χ₁ χ₄ : Vec3 → ℝ} {w : ℝ → ℝ → ℝ} {ϱ : ℝ → ℝ} {K : ℝ}, CBR F w t₀ T χ₁ χ₄ ϱ K →
      ∀ q ∈ Icc t₀ T, ∀ᵐ x : ℝ,
      (∫⁻ v, ENNReal.ofReal |corTm F χ₁ χ₄ ϱ t₀ T y f ((q, x), v)|) ≤ ENNReal.ofReal (K' * w q (y q x)) ∧
      Integrable (fun v => Q (fun w => f q (x, w)) v * corR F χ₁ χ₄ ϱ q (y q x) v) ∧
      Integrable (fun v => f q (x, v) * corRD F χ₁ χ₄ ϱ q (y q x)
        (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v) := by
  have hW0 : 0 ≤ W := by linarith [h.hW]
  have hD0 : 0 ≤ W * angInt (p - 2) := mul_nonneg hW0 (angInt_nonneg _)
  obtain ⟨K', hK', hb⟩ := term_vel' h.hp hW0 (D := 1 + 2 * (W * angInt (p - 2))) (by positivity)
  refine ⟨K', hK', fun {χ₁ χ₄ w ϱ K} hcb q hq => ?_⟩
  filter_upwards [slice_adm h hq] with x hx
  have hpjq := pj_eq hq
  have hQm : Measurable (Q fun w => f q (x, w)) := s_Q h.sol.meas q x
  have hcm := s_corR h hcb q x
  have hdm := s_corRD h hcb q x
  rw [hpjq] at hcm hdm
  obtain ⟨-, hd0, hdD⟩ := adm_int h.hp hW0 hx
  have hfl := (adm_flux h.hp hW0 hx).2
  have h2 := hb (fun v => f q (x, v)) hx hQm (w q (y q x)) (fun v => corR F χ₁ χ₄ ϱ q (y q x) v)
    (fun v => corRD F χ₁ χ₄ ϱ q (y q x)
      (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v) (hcb.w0 q hq _) hcm hdm (hcb.b _ hq _)
    (corRD_bound hcb hd0 hdD hfl hq _)
  refine ⟨le_trans ?_ h2.1, h2.2⟩
  have hm1 : Measurable fun v => ENNReal.ofReal |Q (fun w => f q (x, w)) v * corR F χ₁ χ₄ ϱ q (y q x) v| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hQm.mul hcm))
  rw [← lintegral_add_left hm1]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  simp only [corTm, hpjq]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

/-- The integral `∫∫ χ f φ dv dx`. -/
noncomputable def corIn (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ϱ : ℝ → ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ∫ z : Phase, χ z.1 * (f t z * corR F χ₁ χ₄ ϱ t (y t z.1) z.2)

/-- The flux of `f φ` through the region where the cut-off function varies. -/
noncomputable def corFl (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ϱ : ℝ → ℝ) (t₀ T : ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (q : (ℝ × ℝ) × Vec3) : ℝ :=
  q.2 0 * deriv χ q.1.2 * (f q.1.1 (q.1.2, q.2) * corR F χ₁ χ₄ ϱ (pj t₀ T q.1.1) (y (pj t₀ T q.1.1) q.1.2) q.2)

lemma corFl_meas (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ} (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K)
    (χ : ℝ → ℝ) : Measurable (corFl F χ₁ χ₄ ϱ t₀ T y f χ) :=
  (snd0.mul ((measurable_deriv χ).comp measurable_fst.snd)).mul ((f_joint h.sol.meas).mul (corR_joint h hcb.c₁ hcb.c₄ hcb.m))

lemma corFl_vel (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ} (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K)
    {Cχ L : ℝ} {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) {q : ℝ} (hq : q ∈ Icc t₀ T) : ∀ᵐ x : ℝ,
      (∫⁻ v, ENNReal.ofReal |corFl F χ₁ χ₄ ϱ t₀ T y f χ ((q, x), v)|) ≤
        ENNReal.ofReal (Cχ / L * (W * angInt (p - 2))) * ENNReal.ofReal (w q (y q x)) ∧
      (∫⁻ v, ENNReal.ofReal |corFl F χ₁ χ₄ ϱ t₀ T y f χ ((q, x), v)|) ≤
        (Icc (-(2 * L)) (2 * L)).indicator (fun _ => ENNReal.ofReal (Cχ / L * (K * (W * angInt (p - 2))))) x := by
  have hW0 : 0 ≤ W := by linarith [h.hW]
  have hK := hcb.nonneg
  have hD0 : 0 ≤ W * angInt (p - 2) := mul_nonneg hW0 (angInt_nonneg _)
  have hCL : 0 ≤ Cχ / L := (abs_nonneg _).trans (hχ.deriv_le 0)
  filter_upwards [slice_adm h hq] with x hx
  have hv := ang_vel h.hp hW0 hx
  have key : ∀ a : ℝ, 0 ≤ a → (∀ v, |corR F χ₁ χ₄ ϱ q (y q x) v| ≤ a) →
      (∫⁻ v, ENNReal.ofReal |corFl F χ₁ χ₄ ϱ t₀ T y f χ ((q, x), v)|) ≤
        ENNReal.ofReal (|deriv χ x| * a) * ENNReal.ofReal (W * angInt (p - 2)) := by
    intro a ha hab
    have h0 : 0 ≤ |deriv χ x| * a := by positivity
    calc _ ≤ ∫⁻ v, ENNReal.ofReal (|deriv χ x| * a) * ENNReal.ofReal (ang v * f q (x, v)) := by
          refine lintegral_mono fun v => ?_
          rw [← ENNReal.ofReal_mul h0]
          apply ENNReal.ofReal_le_ofReal
          simp only [corFl, pj_eq hq]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hx.nonneg v)]
          have hfv := hx.nonneg v
          have hav := (ang_pos v).le
          calc |v 0| * |deriv χ x| * (f q (x, v) * |corR F χ₁ χ₄ ϱ q (y q x) v|) ≤
                ang v * |deriv χ x| * (f q (x, v) * a) := by
                have := abs_v0_le v
                have := hab v
                gcongr
            _ = _ := by ring
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
  constructor
  · have hA0 := hcb.w0 q hq (y q x)
    refine (key (w q (y q x)) hA0 (hcb.b q hq _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc _ = |deriv χ x| * ((W * angInt (p - 2)) * w q (y q x)) := by ring
      _ ≤ Cχ / L * ((W * angInt (p - 2)) * w q (y q x)) := by
          have := hχ.deriv_le x
          gcongr
      _ = _ := by ring
  · refine (key K hK (fun v => (hcb.b q hq _ v).trans (hcb.w1 q hq _))).trans ?_
    by_cases hxJ : x ∈ Icc (-(2 * L)) (2 * L)
    · rw [indicator_of_mem hxJ, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc _ = |deriv χ x| * (K * (W * angInt (p - 2))) := by ring
        _ ≤ _ := by
          have := hχ.deriv_le x
          gcongr
    · rw [hχ.deriv_zero x hxJ]; simp

/-- The balance of `∫∫ χ f φ dv dx`. -/
lemma corR_balance (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ} (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K)
    {Cχ L : ℝ} (hL : 1 ≤ L) {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    corIn F χ₁ χ₄ ϱ y f χ t - corIn F χ₁ χ₄ ϱ y f χ s =
      (∫ q, χ q.2 * (∫ v, corTm F χ₁ χ₄ ϱ t₀ T y f (q, v)) ∂((volume.restrict (Icc s t)).prod (volume : Measure ℝ))) +
      ∫ q, (∫ v, corFl F χ₁ χ₄ ϱ t₀ T y f χ (q, v)) ∂((volume.restrict (Icc s t)).prod (volume : Measure ℝ)) := by
  have hsub : ∀ q ∈ Icc s t, q ∈ Icc t₀ T := fun q hq => ⟨hs.trans hq.1, hq.2.trans ht⟩
  have hmem : ∀ q ∈ Icc t₀ T, ∀ y', (q, y') ∈ smoothSet F := fun q hq y' => mem_smoothSet h.ref hq y'
  have hK := hcb.nonneg
  have hang : ∀ v : Vec3, K ≤ K * ang v ^ 2 := fun v => by nlinarith [one_le_ang_sq v]
  have h1 := test_balance (k := corG F χ₁ χ₄ ϱ) h.hp h.hT h.sol h.coord hχ.smooth hχ.comp
    (corG_meas hcb.c₁ hcb.c₄ hcb.m)
    (fun q hq y' v => (hcb.diff q hq y' v).congr_of_eventuallyEq (corG_ev (hmem q hq y') v))
    (Ck := K) (fun q hq y' v => by
      have h2 := corG_deriv (χ₁ := χ₁) (χ₄ := χ₄) (ϱ := ϱ) (hmem q hq y') v
      rw [h2.1, h2.2, show corG F χ₁ χ₄ ϱ q y' v = _ from corG_eq (hmem q hq y') v]
      have hw := (hcb.w1 q hq y').trans (hang v)
      exact ⟨(hcb.b q hq y' v).trans hw, (hcb.bt q hq y' v).trans hw, (hcb.by' q hq y' v).trans hw⟩)
    hs hst ht
  have hl : ∀ q ∈ Icc t₀ T, (∫ z : Phase, χ z.1 * (f q z * corG F χ₁ χ₄ ϱ q (y q z.1) z.2)) =
      corIn F χ₁ χ₄ ϱ y f χ q := by
    intro q hq
    unfold corIn
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [show corG F χ₁ χ₄ ϱ q (y q z.1) z.2 = _ from corG_eq (hmem q hq (y q z.1)) z.2]
  rw [hl t ⟨hs.trans hst, ht⟩, hl s ⟨hs, hst.trans ht⟩] at h1
  rw [h1]
  obtain ⟨K₁, hK₁, hK₁b⟩ := corTm_bound h
  set K' : ℝ := K₁ * K with hK'd
  have hK' : 0 ≤ K' := mul_nonneg hK₁ hK
  have hK'b : ∀ q ∈ Icc t₀ T, ∀ᵐ x : ℝ,
      (∫⁻ v, ENNReal.ofReal |corTm F χ₁ χ₄ ϱ t₀ T y f ((q, x), v)|) ≤ ENNReal.ofReal K' := by
    intro q hq
    filter_upwards [hK₁b hcb q hq] with x hx
    exact hx.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hcb.w1 q hq _) hK₁))
  set H₂ : (ℝ × ℝ) × Vec3 → ℝ := fun q => χ q.1.2 * corTm F χ₁ χ₄ ϱ t₀ T y f q with hH₂
  have hH₂m : Measurable H₂ := (hχ.smooth.continuous.measurable.comp measurable_fst.snd).mul (corTm_meas h hcb)
  have t2 := tri (H := H₂) hH₂m (J := 2 * L) (K := K') hst hK' (fun q hq => by
    filter_upwards [hK'b q (hsub q hq)] with x hx
    by_cases hxJ : x ∈ Icc (-(2 * L)) (2 * L)
    · rw [indicator_of_mem hxJ]
      refine le_trans (lintegral_mono fun v => ?_) hx
      apply ENNReal.ofReal_le_ofReal
      simp only [hH₂]
      rw [abs_mul, abs_of_nonneg (hχ.nonneg x)]
      have := hχ.le_one x
      have := hχ.nonneg x
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ.le_one x)
    · simp [hH₂, hχ.eq_zero x hxJ])
  have hCL : 0 ≤ Cχ / L := (abs_nonneg _).trans (hχ.deriv_le 0)
  have hD0 : 0 ≤ W * angInt (p - 2) := mul_nonneg (by linarith [h.hW]) (angInt_nonneg _)
  have t3 := tri (H := corFl F χ₁ χ₄ ϱ t₀ T y f χ) (corFl_meas h hcb χ) (J := 2 * L)
    (K := Cχ / L * (K * (W * angInt (p - 2)))) hst (by positivity) (fun q hq => by
      filter_upwards [corFl_vel h hcb hχ (hsub q hq)] with x hx using hx.2)
  have hin : ∀ q ∈ Icc s t, (∫ z : Phase, (χ z.1 * (Q (fun w => f q (z.1, w)) z.2 * corG F χ₁ χ₄ ϱ q (y q z.1) z.2 +
            f q z * (deriv (fun s' => corG F χ₁ χ₄ ϱ s' (y q z.1) z.2) q +
              (z.2 0 * dens (fun v => f q (z.1, v)) - massFlux (fun v => f q (z.1, v))) *
                deriv (fun y' => corG F χ₁ χ₄ ϱ q y' z.2) (y q z.1))) +
          z.2 0 * deriv χ z.1 * (f q z * corG F χ₁ χ₄ ϱ q (y q z.1) z.2))) =
      (∫ x, ∫ v, H₂ ((q, x), v)) + ∫ x, ∫ v, corFl F χ₁ χ₄ ϱ t₀ T y f χ ((q, x), v) := by
    intro q hq
    have hqI := hsub q hq
    rw [← (t2.1 q hq).2, ← (t3.1 q hq).2, ← integral_add (t2.1 q hq).1 (t3.1 q hq).1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h2 := corG_deriv (χ₁ := χ₁) (χ₄ := χ₄) (ϱ := ϱ) (hmem q hqI (y q z.1)) z.2
    simp only
    rw [h2.1, h2.2, show corG F χ₁ χ₄ ϱ q (y q z.1) z.2 = _ from corG_eq (hmem q hqI (y q z.1)) z.2]
    simp only [hH₂, corTm, corFl, pj_eq hqI, corRD]
  rw [intervalIntegral.integral_congr (g := fun q => (∫ x, ∫ v, H₂ ((q, x), v)) +
    ∫ x, ∫ v, corFl F χ₁ χ₄ ϱ t₀ T y f χ ((q, x), v)) (fun q hq => hin q (by rwa [uIcc_of_le hst] at hq)),
    intervalIntegral.integral_add t2.2.2.2 t3.2.2.2, t2.2.2.1, t3.2.2.1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [hH₂]
  rw [integral_const_mul]

end TwoBal

end GasFollowsEuler
