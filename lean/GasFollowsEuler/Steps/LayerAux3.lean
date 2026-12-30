-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerAux2

@[expose] public section

/-! # Tools for Theorem 1.1: the theorem, from the estimates for the layer -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma ev_log2 {r K c : ℝ} (hr : 0 < r) (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, K * ((1 + Real.log x) * x ^ (-r)) ≤ c := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-r)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hr
  have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ r) atTop (𝓝 0) := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h3 := (h1.add h2).const_mul K
  rw [add_zero, mul_zero] at h3
  filter_upwards [h3.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with x hx hx0
  rw [Real.rpow_neg hx0.le] at hx ⊢
  have e : K * ((1 + Real.log x) * (x ^ r)⁻¹) = K * ((x ^ r)⁻¹ + Real.log x / x ^ r) := by ring
  rw [e]; exact hx.le

/-- What the estimates for the layer give for one value of `t₀ = 1/ε`. -/
structure LayerOut (p Λ α C δ : ℝ) (F : ℝ → Vec3 → ℝ) (φ : ℝ → ℝ → Vec3 → ℝ) (t₀ : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  sol : IsSolution 1 p 0 (Icc 0 (Λ * Real.log t₀)) f (fun z => F (z.1 / t₀) z.2)
  bdd : ∀ t ∈ Icc 0 (Λ * Real.log t₀), PB p C (f t)
  near : ∀ t ∈ Icc 0 (Λ * Real.log t₀), PB p δ (fun z => f t z - φ t (z.1 / t₀) z.2)
  last : PB p (C * t₀ ^ (-α)) (fun z => f (Λ * Real.log t₀) z - (gasState (F (z.1 / t₀))).gas z.2)
  ent : relEnt (f (Λ * Real.log t₀)) (fun z => (gasState (F (z.1 / t₀))).gas z.2) ≤ ENNReal.ofReal (C * t₀ ^ (-α))

/-- The solution of Theorem 1.1 for one value of `t₀ = 1/ε`: the layer, and then the solution near the flow. -/
structure WholeOut (p T Λ α C W D a Ce δ : ℝ) (F : ℝ → Vec3 → ℝ) (φ : ℝ → ℝ → Vec3 → ℝ) (U : ℝ → ℝ → State)
    (t₀ : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  sol : IsSolution t₀⁻¹ p 0 (Icc 0 T) f (fun z => F z.1 z.2)
  near : ∀ t, 0 ≤ t → t * t₀ ≤ Λ * Real.log t₀ → PB p δ (fun z => f t z - φ (t * t₀) z.1 z.2)
  late : ∃ (g : ℝ → Phase → ℝ) (d : Phase → ℝ),
    IsSolution 1 p (t₀ + Λ * Real.log t₀) (Icc (t₀ + Λ * Real.log t₀) ((1 + T) * t₀)) g d ∧
    (∀ t ∈ Icc (t₀ + Λ * Real.log t₀) ((1 + T) * t₀), PB p W (g t)) ∧ PB p C d ∧
    relEnt d (scaledFlowGas U t₀ (t₀ + Λ * Real.log t₀)) ≤ ENNReal.ofReal (D * t₀ ^ (-a)) ∧
    PB p (C * t₀ ^ (-α)) (fun z => d z - (U 0 (z.1 / t₀)).gas z.2) ∧
    ∀ t ≤ T, Λ * Real.log t₀ ≤ t * t₀ → f t =ᵐ[volume] fun z => g ((t + 1) * t₀) (z.1 * t₀, z.2)
  ent : ∀ t ≤ T, Λ * Real.log t₀ ≤ t * t₀ → relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal (Ce * (t₀⁻¹ * t₀ ^ (-a)))

lemma relEnt_congr {f g M : Phase → ℝ} (h : f =ᵐ[volume] g) : relEnt f M = relEnt g M := by
  unfold relEnt
  refine lintegral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

/-- The layer and the solution near the flow are joined. -/
lemma whole (H : CitedInputs) {p T L₀ : ℝ} {U : ℝ → ℝ → State} (hp : 6 < p) (hU : IsSmoothFlow T L₀ U) {F : ℝ → Vec3 → ℝ}
    (hFU : ∀ x, gasState (F x) = U 0 x) {φ : ℝ → ℝ → Vec3 → ℝ} {Λ α C : ℝ} (hΛ : 0 < Λ) (hα : α ∈ Ioo (0 : ℝ) 1) (hC : 1 ≤ C) :
    ∃ W ≥ (1 : ℝ), ∃ D ≥ (1 : ℝ), ∃ a ∈ Ioo (0 : ℝ) 1, ∃ Ce ≥ (1 : ℝ), ∃ ts ≥ (2 : ℝ), ∀ t₀ ≥ ts, ∀ δ fL, LayerOut p Λ α C δ F φ t₀ fL →
      ∃ f, WholeOut p T Λ α C W D a Ce δ F φ U t₀ f := by
  have hT := hU.T_pos
  obtain ⟨m, B, K, hm, hm1, hB, hK, hbox, hlip, hconst⟩ := flow_bounds hU
  obtain ⟨tsf, htsf, W, hW, Cf, hCf, α₂, hα₂, hex, _, _⟩ := scaled_flow H (P := C) (h := 1) hp hC zero_le_one hU
  obtain ⟨Cc, hCc, hchg⟩ := relEnt_change hm hB
  set X : ℝ := max L₀ 0 with hX
  have hX0 : 0 ≤ X := le_max_right _ _
  set a : ℝ := min α α₂ with ha
  have ha0 : 0 < a := lt_min hα.1 hα₂.1
  have ha1 : a < 1 := (min_le_left _ _).trans_lt hα.2
  set D : ℝ := Cc * C + 2 * Cc * K ^ 2 * Λ ^ 2 * X with hD
  have hD1 : 1 ≤ D := by
    have h1 : 0 ≤ 2 * Cc * K ^ 2 * Λ ^ 2 * X := by positivity
    have h2 : 1 ≤ Cc * C := by nlinarith
    linarith
  have hr : 0 < (1 - a) / 2 := by linarith
  have hev : ∀ᶠ t₀ : ℝ in atTop, 2 ≤ t₀ ∧ tsf ≤ t₀ ∧ 1 * ((1 + Real.log t₀) * t₀ ^ (-((1 - a) / 2))) ≤ 1 ∧ D * t₀ ^ (-a) ≤ 1 ∧
      (Λ * 2 / T) * ((1 + Real.log t₀) * t₀ ^ (-(1 : ℝ))) ≤ 1 := by
    have l1 := (tendsto_rpow_neg_atTop ha0).const_mul D
    rw [mul_zero] at l1
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop tsf, ev_log2 (K := 1) hr one_pos, l1.eventually (gt_mem_nhds one_pos),
      ev_log2 (K := Λ * 2 / T) one_pos one_pos] with x a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4.le, a5⟩
  obtain ⟨ts, hts⟩ := eventually_atTop.mp hev
  refine ⟨W, hW, D, hD1, a, ⟨ha0, ha1⟩, Cf * (D + 1), by nlinarith, max 2 ts, le_max_left _ _, ?_⟩
  intro t₀ ht₀ δ fL hL
  obtain ⟨c1, c2, c3, c4, c5⟩ := hts t₀ ((le_max_right _ _).trans ht₀)
  have ht0 : 0 < t₀ := by linarith
  have ht1 : 1 ≤ t₀ := by linarith
  set lg := Real.log t₀ with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg ht1
  have hpw : ∀ q : ℝ, 0 < t₀ ^ q := fun q => Real.rpow_pos_of_pos ht0 q
  set t₁ : ℝ := t₀ + Λ * lg with ht₁
  have hΛlg : 0 ≤ Λ * lg := by positivity
  have hs₁ : t₁ / t₀ - 1 = Λ * (lg / t₀) := by rw [ht₁]; field_simp; ring
  have hs₁T : Λ * (lg / t₀) ≤ T / 2 := by
    rw [Real.rpow_neg_one] at c5
    have l1 : (Λ * 2 / T) * (lg * t₀⁻¹) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) c5
      linarith
    have e : Λ * (lg / t₀) = (Λ * 2 / T * (lg * t₀⁻¹)) * (T / 2) := by field_simp
    rw [e]; exact mul_le_of_le_one_left (by positivity) l1
  have ht₁m : t₁ ∈ Icc t₀ ((1 + T / 2) * t₀) := by
    constructor
    · rw [ht₁]; linarith
    · have : t₁ = (1 + Λ * (lg / t₀)) * t₀ := by rw [ht₁]; field_simp
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have ht₁T : t₁ ≤ (1 + T) * t₀ := ht₁m.2.trans (mul_le_mul_of_nonneg_right (by linarith) ht0.le)
  have hs0 : (0 : ℝ) ≤ Λ * (lg / t₀) := by positivity
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hsT : Λ * (lg / t₀) ∈ Icc 0 T := ⟨hs0, by linarith⟩
  have hend : Λ * lg ∈ Icc 0 (Λ * lg) := right_mem_Icc.mpr hΛlg
  set d : Phase → ℝ := fL (Λ * lg) with hd
  have hdm : Measurable d := cur hL.sol.meas _
  have hd0 : ∀ z, 0 ≤ d z := hL.sol.nonneg _ hend
  have hdb : PB p C d := hL.bdd _ hend
  have hgas : ∀ z : Phase, (gasState (F (z.1 / t₀))).gas z.2 = (U 0 (z.1 / t₀)).gas z.2 := fun z => by rw [hFU]
  -- the entropy relative to the flow at the end of the layer
  have hmeas : ∀ s ∈ Icc 0 T, Measurable (fun z : Phase => (U s (z.1 / t₀)).gas z.2) := fun s hs =>
    flow_gas_meas (U := U s) (K := K) (fun x x' => by
      have := hlip s hs s hs x x'
      simpa using this) t₀
  have hlast := hL.last
  have hentL := hL.ent
  simp only [hgas] at hlast hentL
  have hlg2 : lg ^ 2 * (1 / t₀) ≤ t₀ ^ (-a) := by
    rw [one_mul] at c3
    have l1 : lg * t₀ ^ (-((1 - a) / 2)) ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith) (hpw _).le).trans c3
    have l2 : 0 ≤ lg * t₀ ^ (-((1 - a) / 2)) := by have := hpw (-((1 - a) / 2)); positivity
    have l3 : (lg * t₀ ^ (-((1 - a) / 2))) ^ 2 ≤ 1 := pow_le_one₀ l2 l1
    have e1 : (t₀ ^ (-((1 - a) / 2))) ^ 2 = t₀ ^ (-(1 - a)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    have e2 : 1 / t₀ = t₀ ^ (-(1 - a)) * t₀ ^ (-a) := by
      rw [← Real.rpow_add ht0, one_div, ← Real.rpow_neg_one]; congr 1; ring
    rw [mul_pow, e1] at l3
    rw [e2, ← mul_assoc]
    exact mul_le_of_le_one_left (hpw _).le l3
  have hent1 : relEnt d (scaledFlowGas U t₀ t₁) ≤ ENNReal.ofReal (D * t₀ ^ (-a)) := by
    have k1 := hchg (fun x => U 0 (x / t₀)) (fun x => U (Λ * (lg / t₀)) (x / t₀)) d (K * (Λ * (lg / t₀))) (X * t₀)
      (fun x => hbox 0 h0T _) (fun x => hbox _ hsT _) (hmeas 0 h0T) (hmeas _ hsT) hdm hd0 (by positivity)
      (fun x => by
        refine (hlip 0 h0T _ hsT (x / t₀) (x / t₀)).trans (le_of_eq ?_)
        rw [sub_self, abs_zero, add_zero, zero_sub, abs_neg, abs_of_nonneg hs0])
      (fun x hx => hconst 0 h0T _ hsT _ (by rw [abs_div, abs_of_pos ht0, le_div_iff₀ ht0]; exact hx))
    have e1 : scaledFlowGas U t₀ t₁ = fun z : Phase => (U (Λ * (lg / t₀)) (z.1 / t₀)).gas z.2 := by
      ext z; unfold scaledFlowGas; rw [hs₁]
    rw [e1]
    refine k1.trans ?_
    refine (add_le_add (mul_le_mul_right hentL _) le_rfl).trans ?_
    have hq := hpw (-α)
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k2 : t₀ ^ (-α) ≤ t₀ ^ (-a) := Real.rpow_le_rpow_of_exponent_le ht1 (neg_le_neg (min_le_left _ _))
    have k3 : Cc * (K * (Λ * (lg / t₀))) ^ 2 * (2 * (X * t₀)) = 2 * Cc * K ^ 2 * Λ ^ 2 * X * (lg ^ 2 * (1 / t₀)) := by field_simp
    rw [k3, hD, add_mul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hlg2 (by positivity))
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k2 (by linarith)) (by linarith)
  obtain ⟨g, hg, hgb⟩ := hex t₀ c2 t₁ ht₁m (D * t₀ ^ (-a)) ⟨by have := hpw (-a); positivity, c4⟩ d hdm hd0
    ((pb_iff (by linarith)).mpr hdb) hent1
  -- the joined solution
  have hsh := sol_tshift hL.sol t₀
  rw [zero_add, add_comm (Λ * lg) t₀] at hsh
  have e1 : t₁ - t₀ = Λ * lg := by rw [ht₁]; ring
  have hgl := solution_glue (g := g) hp ht₁m.1 ht₁T hsh (by
    rw [e1]; exact hg)
  set G : ℝ → Phase → ℝ := fun t => if t ≤ t₁ then fL (t - t₀) else g t with hG
  have hfsol : IsSolution t₀⁻¹ p 0 (Icc 0 T) (fun s z => G ((s + 1) * t₀) (z.1 * t₀, z.2)) (fun z => F z.1 z.2) := by
    refine (solution_scaling ht0 hT.le).mpr ?_
    have e2 : (fun (t : ℝ) (z : Phase) => G ((t / t₀ - 1 + 1) * t₀) (z.1 / t₀ * t₀, z.2)) = G := by
      ext t z
      rw [div_mul_cancel₀ _ ht0.ne', sub_add_cancel, div_mul_cancel₀ _ ht0.ne']
    dsimp only
    rw [e2]; exact hgl
  have hlate : ∀ t ≤ T, Λ * lg ≤ t * t₀ → (fun z : Phase => G ((t + 1) * t₀) (z.1 * t₀, z.2)) =ᵐ[volume] fun z => g ((t + 1) * t₀) (z.1 * t₀, z.2) := by
    intro t _ ht2
    have e3 : (t + 1) * t₀ = t₀ + t * t₀ := by ring
    rcases ht2.eq_or_lt with h1 | h1
    · have e4 : (t + 1) * t₀ = t₁ := by rw [e3, ← h1]
      rw [e4]
      have h2 := ae_scale hg.init ht0.ne'
      filter_upwards [h2] with z hz
      rw [hz, hG]; dsimp only; rw [if_pos le_rfl, e1]
    · have h2 : ¬ ((t + 1) * t₀ ≤ t₁) := by rw [e3, ht₁]; linarith
      refine Eventually.of_forall fun z => ?_
      rw [hG]; dsimp only; rw [if_neg h2]
  refine ⟨fun s z => G ((s + 1) * t₀) (z.1 * t₀, z.2), hfsol, ?_, ⟨g, d, hg, fun t ht => (pb_iff (by linarith)).mp (hgb t ht).1, hdb, hent1,
    hlast, hlate⟩, ?_⟩
  · intro t ht2 ht3
    have h1 : (t + 1) * t₀ ≤ t₁ := by rw [ht₁]; linarith
    have h2 := pb_scale ht0.ne' (hL.near (t * t₀) ⟨by positivity, ht3⟩)
    refine h2.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hG]; dsimp only
    rw [if_pos h1, mul_div_cancel_right₀ _ ht0.ne', show (t + 1) * t₀ - t₀ = t * t₀ by ring]
  · intro t htT ht2
    rw [relEnt_congr (hlate t htT ht2)]
    have hm : (t + 1) * t₀ ∈ Icc t₁ ((1 + T) * t₀) := by
      constructor
      · rw [ht₁]; linarith
      · exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
    have e2 : flowGas U t = fun z : Phase => scaledFlowGas U t₀ ((t + 1) * t₀) (z.1 * t₀, z.2) := by
      ext z; unfold flowGas scaledFlowGas
      rw [mul_div_cancel_right₀ _ ht0.ne', add_sub_cancel_right, mul_div_cancel_right₀ _ ht0.ne']
    rw [e2, relEnt_scale ht0]
    refine (mul_le_mul_right (hgb _ hm).2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k2 : t₀ ^ (-α₂) ≤ t₀ ^ (-a) := Real.rpow_le_rpow_of_exponent_le ht1 (neg_le_neg (min_le_right _ _))
    have k3 : 0 < t₀⁻¹ := by positivity
    calc _ ≤ t₀⁻¹ * (Cf * (D * t₀ ^ (-a) + t₀ ^ (-a))) := by gcongr
      _ = _ := by ring

/-- **Theorem 1.1**, from the estimates for the layer. -/
theorem thm_layer (H : CitedInputs) {p T L₀ : ℝ} (hp : 6 < p) {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {F : ℝ → Vec3 → ℝ}
    (hFU : ∀ x, gasState (F x) = U 0 x) {φ : ℝ → ℝ → Vec3 → ℝ} (hφm : Measurable fun q : (ℝ × ℝ) × Vec3 => φ q.1.1 q.1.2 q.2)
    {Cr lam : ℝ} (hCr : 0 ≤ Cr) (hlam : 0 < lam)
    (hdec : ∀ x, ∀ t ≥ 0, VB p (Cr * Real.exp (-lam * t)) (fun v => φ t x v - (gasState (F x)).gas v))
    {Λ α C : ℝ} (hΛ : 0 < Λ) (hα : α ∈ Ioo (0 : ℝ) 1) (hC : 1 ≤ C) {tL : ℝ} {δ : ℝ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hlay : ∀ t₀ ≥ tL, ∃ f, LayerOut p Λ α C (δ t₀) F φ t₀ f) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ f : ℝ → ℝ → Phase → ℝ,
      (∀ ε ∈ Ioc (0 : ℝ) ε₀, IsSolution ε p 0 (Icc 0 T) (f ε) (fun z => F z.1 z.2) ∧
        ∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) g (fun z => F z.1 z.2) → ∀ t ∈ Icc 0 T, g t =ᵐ[volume] f ε t) ∧
      Tendsto (fun ε => ⨆ t ∈ Icc 0 T,
        phaseNorm p (fun z => f ε t z - φ (t / ε) z.1 z.2 + flowGas U 0 z - flowGas U t z)) (𝓝[>] 0) (𝓝 0) ∧
      ∃ Λ > (0 : ℝ), ∃ a > (0 : ℝ), ∃ C : ℝ,
        (∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ t, Λ * ε * |Real.log ε| ≤ t → t ≤ T →
          relEnt (f ε t) (flowGas U t) ≤ ENNReal.ofReal (C * ε ^ (1 + a))) ∧
        Tendsto (fun ε => ⨆ t ∈ Icc (Λ * ε * |Real.log ε|) T, phaseNorm p (fun z => f ε t z - flowGas U t z))
          (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 ≤ p := by linarith
  have hT := hU.T_pos
  obtain ⟨m, B, K, hm, hm1, hB, hK, hbox, hlip, hconst⟩ := flow_bounds hU
  obtain ⟨Cg, hCg, hgl⟩ := gas_lip_p hp0 hm hB
  obtain ⟨W, hW, D, hD, a, ha, Ce, hCe, tw, htw, hwh⟩ := whole H (φ := φ) hp hU hFU hΛ hα hC
  have ha0 := ha.1
  set ts : ℝ := max tL tw with hts
  have hts2 : 2 ≤ ts := htw.trans (le_max_right _ _)
  have hall : ∀ t₀ : ℝ, ∃ f, ts ≤ t₀ → WholeOut p T Λ α C W D a Ce (δ t₀) F φ U t₀ f := by
    intro t₀
    by_cases h : ts ≤ t₀
    · obtain ⟨fL, hL⟩ := hlay t₀ ((le_max_left _ _).trans h)
      obtain ⟨f, hf⟩ := hwh t₀ ((le_max_right _ _).trans h) _ fL hL
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' h⟩
  choose fw hfw using hall
  set ε₀ : ℝ := 1 / ts with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  have hε₀1 : ε₀ < 1 := by rw [hε₀, div_lt_one (by linarith)]; linarith
  have hinv : ∀ ε ∈ Ioc (0 : ℝ) ε₀, ts ≤ ε⁻¹ := fun ε hε => by
    rw [le_inv_comm₀ (by linarith) hε.1, ← one_div]; exact hε.2
  have hlogε : ∀ ε ∈ Ioc (0 : ℝ) ε₀, Λ * Real.log ε⁻¹ = (Λ * ε * |Real.log ε|) * ε⁻¹ := fun ε hε => by
    have h1 : Real.log ε < 0 := Real.log_neg hε.1 (hε.2.trans_lt hε₀1)
    rw [Real.log_inv, abs_of_neg h1]
    have := hε.1.ne'
    field_simp
  have hlateIff : ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ t, Λ * ε * |Real.log ε| ≤ t → Λ * Real.log ε⁻¹ ≤ t * ε⁻¹ := fun ε hε t ht => by
    rw [hlogε ε hε]; exact mul_le_mul_of_nonneg_right ht (inv_pos.mpr hε.1).le
  -- eventually in `ε` from eventually in `t₀`
  have hback : ∀ {P : ℝ → Prop}, (∀ᶠ t₀ in atTop, P t₀) → ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) ε₀ ∧ P ε⁻¹ := by
    intro P hP
    have h1 := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) ε₀ := Ioc_mem_nhdsGT hε₀0
    exact h2.and (h1.eventually hP)
  -- the time after the layer
  have hC0 : 0 ≤ C := by linarith
  have hafter : ∀ κ > (0 : ℝ), ∀ᶠ t₀ : ℝ in atTop, ts ≤ t₀ → ∀ t ≤ T, Λ * Real.log t₀ ≤ t * t₀ →
      PB p κ (fun z => fw t₀ t z - flowGas U t z) := by
    intro κ hκ
    have l1 : Tendsto (fun t₀ : ℝ => D * t₀ ^ (-a)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop ha0).const_mul D
      rwa [mul_zero] at this
    have l2 : Tendsto (fun t₀ : ℝ => C * t₀ ^ (-α)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop hα.1).const_mul C
      rwa [mul_zero] at this
    obtain ⟨tk, htk, hk⟩ := after_layer H hp hC hU hΛ (by linarith : 0 ≤ W) l1 l2 κ hκ
    filter_upwards [eventually_ge_atTop tk] with t₀ ht₀ hts₀ t htT ht2
    obtain ⟨g, d, hg, hgb, hdb, hde, hdM, hfg⟩ := (hfw t₀ hts₀).late
    have ht0 : 0 < t₀ := by linarith
    have hmem : (t + 1) * t₀ ∈ Icc (t₀ + Λ * Real.log t₀) ((1 + T) * t₀) :=
      ⟨by linarith, mul_le_mul_of_nonneg_right (by linarith) ht0.le⟩
    have h1 := pb_scale ht0.ne' (hk t₀ ht₀ g d hg hgb hdb hde hdM _ hmem)
    refine h1.congr ?_
    filter_upwards [hfg t htT ht2] with z hz
    rw [hz]
    congr 1
    unfold flowGas scaledFlowGas
    rw [mul_div_cancel_right₀ _ ht0.ne', add_sub_cancel_right, mul_div_cancel_right₀ _ ht0.ne']
  refine ⟨ε₀, ⟨hε₀0, hε₀1⟩, fun ε => fw ε⁻¹, ?_, ?_, Λ, hΛ, a, ha0, Ce, ?_, ?_⟩
  · intro ε hε
    have h1 := (hfw ε⁻¹ (hinv ε hε)).sol
    refine ⟨by rwa [inv_inv] at h1, fun g hg => ?_⟩
    have h2 : IsSolution (ε⁻¹)⁻¹ p 0 (Icc 0 T) g (fun z => F z.1 z.2) := by rw [inv_inv]; exact hg
    exact uniq_eps hp (inv_pos.mpr hε.1) hT.le h1 h2
  · -- uniform convergence with the corrected layer
    refine tendsto_zero_of fun κ hκ => ?_
    have l1 : ∀ᶠ t₀ : ℝ in atTop, δ t₀ ≤ κ / 2 := (hδ.eventually (gt_mem_nhds (by positivity : 0 < κ / 2))).mono fun x hx => hx.le
    have l2 : ∀ᶠ t₀ : ℝ in atTop, (Cg * K * Λ) * ((1 + Real.log t₀) * t₀ ^ (-(1 : ℝ))) ≤ κ / 2 := ev_log2 one_pos (by positivity)
    have l3 : ∀ᶠ t₀ : ℝ in atTop, Cr * Real.exp (-lam * (Λ * Real.log t₀)) ≤ κ / 2 := by
      have h1 : Tendsto (fun t₀ : ℝ => Cr * Real.exp (-lam * (Λ * Real.log t₀))) atTop (𝓝 (Cr * 0)) := by
        refine (Real.tendsto_exp_atBot.comp ?_).const_mul Cr
        exact (Real.tendsto_log_atTop.const_mul_atTop hΛ).const_mul_atTop_of_neg (by linarith)
      rw [mul_zero] at h1
      exact (h1.eventually (gt_mem_nhds (by positivity : 0 < κ / 2))).mono fun x hx => hx.le
    filter_upwards [hback (l1.and (l2.and (l3.and (hafter (κ / 2) (by positivity)))))] with ε hε
    obtain ⟨hε, k1, k2, k3, k4⟩ := hε
    have htsε := hinv ε hε
    set t₀ := ε⁻¹ with ht₀
    have ht0 : 0 < t₀ := inv_pos.mpr hε.1
    have hout := hfw t₀ htsε
    refine iSup₂_le fun t ht => (pb_iff hκ.le).mpr ?_
    have hdiv : t / ε = t * t₀ := div_eq_mul_inv _ _
    rw [hdiv]
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    rcases le_total (t * t₀) (Λ * Real.log t₀) with h1 | h1
    · -- in the layer
      have h2 := hout.near t ht.1 h1
      have h3 : PB p (κ / 2) (fun z : Phase => flowGas U 0 z - flowGas U t z) := by
        refine Eventually.of_forall fun z => ?_
        refine (hgl (U 0 z.1) (U t z.1) (hbox _ h0T _) (hbox _ ht _) z.2).trans (mul_le_mul_of_nonneg_right ?_ (tp_pos p z.2).le)
        have k5 := hlip 0 h0T t ht z.1 z.1
        rw [sub_self, abs_zero, add_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at k5
        have k6 : t ≤ Λ * Real.log t₀ * t₀⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ ht0]; exact h1
        have k7 : 0 ≤ t₀⁻¹ := by positivity
        have hCK : 0 ≤ Cg * K := by positivity
        rw [Real.rpow_neg_one] at k2
        calc _ ≤ Cg * (K * t) := mul_le_mul_of_nonneg_left k5 (by linarith)
          _ = Cg * K * t := by ring
          _ ≤ Cg * K * (Λ * Real.log t₀ * t₀⁻¹) := mul_le_mul_of_nonneg_left k6 hCK
          _ ≤ Cg * K * Λ * ((1 + Real.log t₀) * t₀⁻¹) := by
            have : 0 ≤ Cg * K * Λ * t₀⁻¹ := by positivity
            linarith
          _ ≤ _ := k2
      refine ((h2.add h3).congr (Eventually.of_forall fun z => by ring)).mono (by linarith)
    · -- after the layer
      have h2 := k4 htsε t ht.2 h1
      have hφzm : Measurable (fun z : Phase => φ (t * t₀) z.1 z.2) :=
        hφm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have hU0m : Measurable (fun z : Phase => flowGas U 0 z) := by
        have h5 := flow_gas_meas (U := U 0) (K := K) (fun x x' => by
          have := hlip 0 h0T 0 h0T x x'
          simpa using this) 1
        simp only [div_one] at h5
        exact h5
      have h3 : PB p (κ / 2) (fun z : Phase => φ (t * t₀) z.1 z.2 - flowGas U 0 z) := by
        refine PB.of_slice (hφzm.sub hU0m) (Eventually.of_forall fun x => ?_)
        have h4 := hdec x (t * t₀) (by have := ht.1; positivity)
        rw [hFU x] at h4
        refine h4.mono (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCr) k3)
        nlinarith
      refine ((h2.sub h3).congr (Eventually.of_forall fun z => by ring)).mono (by linarith)
  · -- the entropy
    intro ε hε t ht1 ht2
    have h1 := (hfw ε⁻¹ (hinv ε hε)).ent t ht2 (hlateIff ε hε t ht1)
    refine h1.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [inv_inv, Real.rpow_add hε.1, Real.rpow_one, Real.inv_rpow hε.1.le, Real.rpow_neg hε.1.le, inv_inv]
  · refine tendsto_zero_of fun κ hκ => ?_
    filter_upwards [hback (hafter κ hκ)] with ε hε
    obtain ⟨hε, k4⟩ := hε
    refine iSup₂_le fun t ht => (pb_iff hκ.le).mpr ?_
    exact k4 (hinv ε hε) t ht.2 (hlateIff ε hε t ht.1)

end GasFollowsEuler.LayerAux
