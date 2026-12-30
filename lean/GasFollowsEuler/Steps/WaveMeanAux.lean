-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.Global

public import GasFollowsEuler.Steps.CenteredWave

public import GasFollowsEuler.Steps.StartAux

public import GasFollowsEuler.Steps.ExpandingMainAuxC

import Mathlib.MeasureTheory.Integral.DivergenceTheorem

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Tools for Proposition 5.5

The state of the centered wave at the mass coordinate of the gas is `massWave L R (y(t, x) / t)`. We compare the gas with this
state, and not with the smooth reference. The displacement `𝖹(t, x) = t Ξ(y(t, x) / t) - x` is at most `C (H (t + |x|))^{1/2}`,
if the entropy relative to this state is at most `H`.
-/

namespace GasFollowsEuler

namespace WMean

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open XMain (StateMeas)

open StartDat (stateDist_nonneg stateDist_comm stateDist_self)

/-! ### The wave: `Ξ - η Ξ' = u^R` -/

/-- The fourth root of `η / k`, cut off at `a` and `b`. -/
private noncomputable def cr (a b k η : ℝ) : ℝ := max a (min b ((max 0 η / k) ^ (1 / 4 : ℝ)))

private lemma cr_ge (a b k η : ℝ) : a ≤ cr a b k η := le_max_left _ _

private lemma cr_le {a b : ℝ} (hab : a ≤ b) (k η : ℝ) : cr a b k η ≤ b := max_le hab (min_le_left _ _)

private lemma root_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma cr_pow {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (η : ℝ) :
    cr a b k η ^ 4 = max (a ^ 4) (min (b ^ 4) (max 0 η / k)) := by
  have hx : 0 ≤ max 0 η / k := by positivity
  have hr := root_pow hx
  unfold cr
  set r := (max 0 η / k) ^ (1 / 4 : ℝ) with hrdef
  have hr0 : 0 ≤ r := by positivity
  rw [← hr]
  have hb : 0 < b := by linarith
  have e1 : min b r ^ 4 = min (b ^ 4) (r ^ 4) := by
    rcases le_total b r with h | h
    · rw [min_eq_left h, min_eq_left (by gcongr)]
    · rw [min_eq_right h, min_eq_right (by gcongr)]
  rw [← e1]
  have h0 : 0 ≤ min b r := le_min hb.le hr0
  rcases le_total a (min b r) with h | h
  · rw [max_eq_right h, max_eq_right (by gcongr)]
  · rw [max_eq_left h, max_eq_left (by gcongr)]

private lemma eq_of_pow4 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 4 = y ^ 4) : x = y :=
  (pow_left_inj₀ hx hy (by norm_num)).mp h

private lemma cr_low {a b k η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (h : η ≤ k * a ^ 4) : cr a b k η = a := by
  have h1 := cr_pow ha hab hk η
  have h2 : max 0 η / k ≤ a ^ 4 := by
    rw [div_le_iff₀ hk]; exact max_le (by positivity) (by linarith)
  rw [max_eq_left ((min_le_right _ _).trans h2)] at h1
  exact eq_of_pow4 (ha.le.trans (cr_ge _ _ _ _)) ha.le h1

private lemma cr_high {a b k η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (h : k * b ^ 4 ≤ η) : cr a b k η = b := by
  have h1 := cr_pow ha hab hk η
  have hb : 0 < b := by linarith
  have h2 : b ^ 4 ≤ max 0 η / k := by
    rw [le_div_iff₀ hk]; exact le_max_of_le_right (by linarith)
  rw [min_eq_left h2, max_eq_right (by gcongr)] at h1
  exact eq_of_pow4 (ha.le.trans (cr_ge _ _ _ _)) hb.le h1

private lemma cr_mid {a b k η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (h : k * a ^ 4 ≤ η) (h' : η ≤ k * b ^ 4) :
    k * cr a b k η ^ 4 = η := by
  have hη : 0 ≤ η := le_trans (by positivity) h
  rw [cr_pow ha hab hk η, max_eq_right hη, min_eq_right (by rw [div_le_iff₀ hk]; linarith),
    max_eq_right (by rw [le_div_iff₀ hk]; linarith)]
  field_simp

private lemma cr_continuous {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) : Continuous (cr a b k) := by
  unfold cr
  refine continuous_const.max (continuous_const.min ?_)
  exact ((continuous_const.max continuous_id).div_const k).rpow_const (fun _ => Or.inr (by norm_num))

private lemma cr_deriv {a b k η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (h1 : η ≠ k * a ^ 4) (h2 : η ≠ k * b ^ 4) :
    HasDerivAt (fun s => 3 * cr a b k s + s / (k * cr a b k s ^ 3)) ((k * cr a b k η ^ 3)⁻¹) η := by
  have hb : 0 < b := by linarith
  have hle : k * a ^ 4 ≤ k * b ^ 4 := by gcongr
  have hconst : ∀ c : ℝ, 0 < c → (∀ᶠ s in 𝓝 η, cr a b k s = c) →
      HasDerivAt (fun s => 3 * cr a b k s + s / (k * cr a b k s ^ 3)) ((k * cr a b k η ^ 3)⁻¹) η := by
    intro c hc hev
    rw [hev.self_of_nhds]
    have hd : HasDerivAt (fun s : ℝ => 3 * c + s / (k * c ^ 3)) ((k * c ^ 3)⁻¹) η := by
      have := ((hasDerivAt_id η).div_const (k * c ^ 3)).const_add (3 * c)
      simpa [one_div] using this
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    rw [hs]
  rcases lt_or_gt_of_ne h1 with h | h
  · refine hconst a ha ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    exact cr_low ha hab hk (le_of_lt hs)
  rcases lt_or_gt_of_ne h2 with h' | h'
  · have hη : 0 < η := lt_trans (by positivity) h
    have hη' : 0 < η / k := by positivity
    have hroot : ∀ s, k * a ^ 4 < s → s < k * b ^ 4 → cr a b k s = (s / k) ^ (1 / 4 : ℝ) := by
      intro s hs hs'
      have h0 : 0 < s := lt_trans (by positivity) hs
      have h3 := cr_mid ha hab hk hs.le hs'.le
      refine eq_of_pow4 (ha.le.trans (cr_ge _ _ _ _)) (by positivity) ?_
      rw [root_pow (by positivity)]
      field_simp
      linarith
    have hd : HasDerivAt (fun s : ℝ => 4 * (s / k) ^ (1 / 4 : ℝ)) ((k * cr a b k η ^ 3)⁻¹) η := by
      have h3 := (((hasDerivAt_id η).div_const k).rpow_const (p := (1 / 4 : ℝ)) (Or.inl hη'.ne')).const_mul 4
      refine h3.congr_deriv ?_
      have h4 := cr_mid ha hab hk h.le h'.le
      have h5 : 0 < cr a b k η := ha.trans_le (cr_ge _ _ _ _)
      simp only [id]
      rw [Real.rpow_sub_one hη'.ne', ← hroot η h h']
      set g := cr a b k η
      rw [← h4]
      field_simp
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with s hs
    have h4 := cr_mid ha hab hk hs.1.le hs.2.le
    have h5 : 0 < cr a b k s := ha.trans_le (cr_ge _ _ _ _)
    rw [← hroot s hs.1 hs.2]
    set g := cr a b k s
    rw [← h4]
    field_simp
    ring
  · refine hconst b hb ?_
    filter_upwards [Ioi_mem_nhds h'] with s hs
    exact cr_high ha hab hk (le_of_lt hs)

private lemma cr_integral {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (η : ℝ) :
    ∫ s in (0 : ℝ)..η, (k * cr a b k s ^ 3)⁻¹ = 3 * cr a b k η + η / (k * cr a b k η ^ 3) - 3 * a := by
  have hc := cr_continuous ha hab hk
  have hpos : ∀ s, k * cr a b k s ^ 3 ≠ 0 := fun s => by
    have := ha.trans_le (cr_ge a b k s); positivity
  have hcont : Continuous (fun s => (k * cr a b k s ^ 3)⁻¹) := (continuous_const.mul (hc.pow 3)).inv₀ hpos
  have h := integral_eq_of_hasDerivAt_off_countable
    (fun s => 3 * cr a b k s + s / (k * cr a b k s ^ 3)) (fun s => (k * cr a b k s ^ 3)⁻¹) (a := 0) (b := η)
    (s := {k * a ^ 4, k * b ^ 4}) (Set.toFinite _).countable
    (((hc.const_mul 3).add (continuous_id.div (continuous_const.mul (hc.pow 3)) hpos)).continuousOn)
    (fun x hx => cr_deriv ha hab hk (fun h => hx.2 (by simp [h])) (fun h => hx.2 (by simp [h])))
    (hcont.intervalIntegrable _ _)
  rw [h, cr_low (η := 0) ha hab hk (by positivity)]
  simp

/-- The state of the wave with the two speeds of sound. -/
private noncomputable def ws (L R : State) (c₁ c₃ : ℝ) : State :=
  isentropic L (c₁ + c₃ - midSound L R) (L.u + 3 * (L.sound - c₁) + 3 * (c₃ - midSound L R))

private lemma massWave_eq (L R : State) (η : ℝ) :
    massWave L R η = ws L R (cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η))
      (cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) η) := rfl

private lemma sound_pos {S : State} (h : 0 < S.θ) : 0 < S.sound := Real.sqrt_pos.mpr (by positivity)

private lemma fanMap_nonneg {L R : State} (h : RarefactionConnected L R) {η : ℝ} (hη : 0 ≤ η) :
    fanMap L R η = L.u + 3 * (L.sound - midSound L R) + (3 * cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) η +
      η / (L.ρ / L.sound ^ 3 * cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) η ^ 3) - 3 * midSound L R) := by
  have hc := sound_pos h.θL
  have hk : 0 < L.ρ / L.sound ^ 3 := by have := h.ρL; positivity
  have hm := h.noVacuum
  unfold fanMap
  rw [← cr_integral hm h.third hk η, massWave_eq]
  have h0 : cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-0) = midSound L R := cr_low hm h.first hk (by simp; positivity)
  have h0' : cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) 0 = midSound L R := cr_low hm h.third hk (by positivity)
  congr 1
  · rw [h0, h0']; simp [ws, isentropic]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hη] at hs
    have h1 : cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-s) = midSound L R :=
      cr_low hm h.first hk (le_trans (by linarith [hs.1]) (by positivity : (0 : ℝ) ≤ _))
    simp only [massWave_eq, h1, ws, isentropic, add_sub_cancel_left]
    congr 1
    field_simp

private lemma fanMap_nonpos {L R : State} (h : RarefactionConnected L R) {η : ℝ} (hη : η ≤ 0) :
    fanMap L R η = L.u + 3 * (L.sound - midSound L R) - (3 * cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η) +
      (-η) / (L.ρ / L.sound ^ 3 * cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η) ^ 3) - 3 * midSound L R) := by
  have hc := sound_pos h.θL
  have hk : 0 < L.ρ / L.sound ^ 3 := by have := h.ρL; positivity
  have hm := h.noVacuum
  unfold fanMap
  rw [← cr_integral hm h.first hk (-η), massWave_eq, sub_eq_add_neg]
  have h0 : cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-0) = midSound L R := cr_low hm h.first hk (by simp; positivity)
  have h0' : cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) 0 = midSound L R := cr_low hm h.third hk (by positivity)
  congr 1
  · rw [h0, h0']; simp [ws, isentropic]
  · have e := intervalIntegral.integral_comp_neg (a := 0) (b := η)
      (fun s => (L.ρ / L.sound ^ 3 * cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) s ^ 3)⁻¹)
    rw [neg_zero] at e
    rw [← intervalIntegral.integral_symm, ← e]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_ge hη] at hs
    have h1 : cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) s = midSound L R :=
      cr_low hm h.third hk (le_trans hs.2 (by positivity : (0 : ℝ) ≤ _))
    simp only [massWave_eq, h1, ws, isentropic, add_sub_cancel_right]
    congr 1
    field_simp

/-- `Ξ(η) = u^R(η) + η τ^R(η)`. -/
theorem fan_ident {L R : State} (h : RarefactionConnected L R) (η : ℝ) :
    fanMap L R η = (massWave L R η).u + η * ((massWave L R η).ρ)⁻¹ := by
  have hc := sound_pos h.θL
  have hk : 0 < L.ρ / L.sound ^ 3 := by have := h.ρL; positivity
  have hm := h.noVacuum
  have hρ := h.ρL
  have e : ∀ g : ℝ, L.ρ * (g / L.sound) ^ 3 = L.ρ / L.sound ^ 3 * g ^ 3 := fun g => by rw [div_pow]; ring
  rcases le_total 0 η with hη | hη
  · have h1 : cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η) = midSound L R :=
      cr_low hm h.first hk (le_trans (by linarith) (by positivity : (0 : ℝ) ≤ _))
    rw [fanMap_nonneg h hη, massWave_eq, h1]
    simp only [ws, isentropic, add_sub_cancel_left, e]
    rw [div_eq_mul_inv η]
    ring
  · have h1 : cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) η = midSound L R :=
      cr_low hm h.third hk (le_trans hη (by positivity : (0 : ℝ) ≤ _))
    rw [fanMap_nonpos h hη, massWave_eq, h1]
    simp only [ws, isentropic, add_sub_cancel_right, e]
    rw [div_eq_mul_inv (-η)]
    ring

/-- The properties of the centered wave in the mass coordinate, with constants that depend only on the box. -/
structure WP (m B K : ℝ) (L R : State) : Prop where
  m0 : 0 < m
  B1 : 1 ≤ B
  K1 : 1 ≤ K
  fan : ∀ η, centeredWave L R (fanMap L R η) = massWave L R η
  box : ∀ η, (massWave L R η).InBox m B
  cbox : ∀ ξ, (centeredWave L R ξ).InBox m B
  lip : ∀ η η', stateDist (massWave L R η) (massWave L R η') ≤ K * |η - η'|
  clip : ∀ ξ ξ', stateDist (centeredWave L R ξ) (centeredWave L R ξ') ≤ K * |ξ - ξ'|
  cL : ∀ ξ ≤ -K, centeredWave L R ξ = L
  cR : ∀ ξ ≥ K, centeredWave L R ξ = R
  ident : ∀ η, fanMap L R η = (massWave L R η).u + η * ((massWave L R η).ρ)⁻¹

theorem inBox_mono {m B m' B' : ℝ} (hm : m' ≤ m) (hB : B ≤ B') {S : State} (h : S.InBox m B) : S.InBox m' B' :=
  ⟨hm.trans h.1, h.2.1.trans hB, h.2.2.1.trans hB, hm.trans h.2.2.2.1, h.2.2.2.2.trans hB⟩

theorem exists_wp {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ K ≥ (1 : ℝ), ∀ m' B' : ℝ, 0 < m' → m' ≤ m / K → K * B ≤ B' → ∀ L R : State, RarefactionConnected L R →
      L.InBox m B → R.InBox m B → (midState L R).InBox m B → WP m' B' K L R := by
  obtain ⟨K, hK, h⟩ := centered_wave_props hm hB
  refine ⟨K, hK, fun m' B' hm' h1 h2 L R hLR hL hR hM => ?_⟩
  obtain ⟨w1, w2, w3, w4, w5, -, -, w8, w9⟩ := h L R hLR hL hR hM
  exact ⟨hm', by nlinarith, hK, w1, fun η => inBox_mono h1 h2 (w2 η), fun η => inBox_mono h1 h2 (w3 η), w4, w5, w8, w9,
    fan_ident hLR⟩

theorem continuous_of_lip {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x x', |g x - g x'| ≤ K * |x - x'|) :
    Continuous g := by
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x x' => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  exact h x x'

theorem continuous_states {W : ℝ → State} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x x', stateDist (W x) (W x') ≤ K * |x - x'|) :
    Continuous (fun x => (W x).ρ) ∧ Continuous (fun x => (W x).u) ∧ Continuous (fun x => (W x).θ) := by
  refine ⟨continuous_of_lip hK fun x x' => le_trans ?_ (h x x'), continuous_of_lip hK fun x x' => le_trans ?_ (h x x'),
    continuous_of_lip hK fun x x' => le_trans ?_ (h x x')⟩
  · unfold stateDist; linarith [abs_nonneg ((W x).u - (W x').u), abs_nonneg ((W x).θ - (W x').θ)]
  · unfold stateDist; linarith [abs_nonneg ((W x).ρ - (W x').ρ), abs_nonneg ((W x).θ - (W x').θ)]
  · unfold stateDist; linarith [abs_nonneg ((W x).ρ - (W x').ρ), abs_nonneg ((W x).u - (W x').u)]

theorem stateMeas_comp {V : ℝ → State} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x x', stateDist (V x) (V x') ≤ K * |x - x'|)
    {g : ℝ → ℝ} (hg : Continuous g) : StateMeas (fun x => V (g x)) := by
  obtain ⟨h1, h2, h3⟩ := continuous_states hK h
  exact ⟨(h1.comp hg).measurable, (h2.comp hg).measurable, (h3.comp hg).measurable⟩

section wave

variable {m B K : ℝ} {L R : State}

theorem WP.K0 (h : WP m B K L R) : 0 ≤ K := by linarith [h.K1]

theorem WP.ρ_pos (h : WP m B K L R) (η : ℝ) : 0 < (massWave L R η).ρ := h.m0.trans_le (h.box η).1

theorem WP.τ_le (h : WP m B K L R) (η : ℝ) : ((massWave L R η).ρ)⁻¹ ≤ m⁻¹ := inv_anti₀ h.m0 (h.box η).1

theorem WP.deriv (h : WP m B K L R) (η : ℝ) : HasDerivAt (fanMap L R) ((massWave L R η).ρ)⁻¹ η := by
  have hτc : Continuous (fun η => ((massWave L R η).ρ)⁻¹) :=
    (continuous_states h.K0 h.lip).1.inv₀ fun η => (h.ρ_pos η).ne'
  have := intervalIntegral.integral_hasDerivAt_right (hτc.intervalIntegrable 0 η)
    (hτc.stronglyMeasurableAtFilter _ _) hτc.continuousAt
  exact this.const_add _

/-- `∂_r (r Ξ(φ(r) / r)) = u^R + τ^R φ'`. -/
theorem WP.time_deriv (h : WP m B K L R) {φ : ℝ → ℝ} {β r : ℝ} (hr : 0 < r) (hφ : HasDerivAt φ β r) :
    HasDerivAt (fun r => r * fanMap L R (φ r / r))
      ((massWave L R (φ r / r)).u + ((massWave L R (φ r / r)).ρ)⁻¹ * β) r := by
  have h1 : HasDerivAt (fun r => φ r / r) ((β * r - φ r * 1) / r ^ 2) r := hφ.div (hasDerivAt_id' r) hr.ne'
  have h2 : HasDerivAt (fun r => fanMap L R (φ r / r))
      (((massWave L R (φ r / r)).ρ)⁻¹ * ((β * r - φ r * 1) / r ^ 2)) r :=
    HasDerivAt.comp (h₂ := fanMap L R) (h := fun r => φ r / r) r (h.deriv (φ r / r)) h1
  have h3 := (hasDerivAt_id' r).mul h2
  refine h3.congr_deriv ?_
  rw [h.ident (φ r / r)]
  field_simp
  ring

theorem WP.fan_lip (h : WP m B K L R) (η η' : ℝ) : |fanMap L R η - fanMap L R η'| ≤ m⁻¹ * |η - η'| := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fanMap L R)
    (f' := fun η => ((massWave L R η).ρ)⁻¹) (C := m⁻¹) (s := univ) (x := η') (y := η)
    (fun x _ => (h.deriv x).hasDerivWithinAt) (fun x _ => by
      rw [Real.norm_of_nonneg (inv_nonneg.2 (h.ρ_pos x).le)]; exact h.τ_le x) convex_univ (mem_univ _) (mem_univ _)
  simpa only [Real.norm_eq_abs] using h1

theorem WP.time_lip (h : WP m B K L R) (y : ℝ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    |r * fanMap L R (y / r) - r' * fanMap L R (y / r')| ≤ B * |r - r'| := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => r * fanMap L R (y / r))
    (f' := fun r => (massWave L R (y / r)).u + ((massWave L R (y / r)).ρ)⁻¹ * 0) (C := B) (s := Ioi 0) (x := r') (y := r)
    (fun x hx => (h.time_deriv (φ := fun _ => y) hx (hasDerivAt_const x y)).hasDerivWithinAt) (fun x _ => by
      rw [mul_zero, add_zero, Real.norm_eq_abs]; exact (h.box _).2.2.1) (convex_Ioi 0) hr' hr
  simpa only [Real.norm_eq_abs] using h1

/-- `|τ^R ρ - 1|` and `|u^R - τ^R ρ u|` are bounded by the weighted distance from the Maxwellian. -/
theorem WP.quot_le (h : WP m B K L R) (η : ℝ) {g : Vec3 → ℝ} (hg : Integrable g)
    (hg' : Integrable (fun v : Vec3 => v 0 * g v)) :
    ENNReal.ofReal |((massWave L R η).ρ)⁻¹ * dens g - 1| ≤
      ENNReal.ofReal m⁻¹ * (∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g v - (massWave L R η).gas v|)) ∧
    ENNReal.ofReal |(massWave L R η).u + ((massWave L R η).ρ)⁻¹ * -massFlux g| ≤
      ENNReal.ofReal m⁻¹ * (∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g v - (massWave L R η).gas v|)) := by
  obtain ⟨h1, h2⟩ := XMain.moment_diff h.m0 h.B1 (h.box η) hg hg'
  have hρ := h.ρ_pos η
  have hτ := h.τ_le η
  have hmi : 0 ≤ m⁻¹ := (inv_pos.2 h.m0).le
  have key : ∀ a b : ℝ, a = ((massWave L R η).ρ)⁻¹ * b → ENNReal.ofReal |a| ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal |b| := by
    intro a b hab
    rw [← ENNReal.ofReal_mul hmi, hab, abs_mul, abs_of_pos (inv_pos.2 hρ)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hτ (abs_nonneg _))
  constructor
  · refine (key _ (dens g - (massWave L R η).ρ) ?_).trans (by gcongr)
    field_simp
  · rw [abs_sub_comm] at h2
    refine (key _ ((massWave L R η).ρ * (massWave L R η).u - massFlux g) ?_).trans (by gcongr)
    field_simp
    ring

end wave

/-! ### The mean over an interval -/

/-- The distance in the norm of `L¹` over an interval of the length `ℓ` is at most `C (H (H + ℓ))^{1/2}`. -/
def YoungC (m B C : ℝ) : Prop :=
  ∀ (S : ℝ → State) (g : Phase → ℝ), StateMeas S → (∀ x, (S x).InBox m B) → Measurable g →
      (∀ z, 0 ≤ g z) → ∀ H : ℝ, 0 < H → relEnt g (fun z => (S z.1).gas z.2) ≤ ENNReal.ofReal H →
      ∀ a b : ℝ, a ≤ b → (∫⁻ x in Icc a b, ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g (x, v) - (S x).gas v|)) ≤
        ENNReal.ofReal (C * Real.sqrt (H * (H + (b - a))))

theorem young_scaled {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) : ∃ C ≥ (1 : ℝ), YoungC m B C := by
  obtain ⟨C, hC, h⟩ := change_reference hm hB
  refine ⟨2 * C, by linarith, fun S g hS hb hg hg0 H hH h1 a b hab => ?_⟩
  have hC0 : 0 < C := by linarith
  set l := b - a with hl
  have hl0 : 0 ≤ l := by linarith
  set N := Real.sqrt (H * (H + l)) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hNs : N ^ 2 = H * (H + l) := Real.sq_sqrt (by positivity)
  have hHN : H ≤ N := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hH.le hl0])
  set s := C⁻¹ * (H / N) with hs
  have hs0 : 0 < s := by positivity
  have hsC : s ≤ C⁻¹ := mul_le_of_le_one_right (by positivity) ((div_le_one hN0).2 hHN)
  rw [XMain.relEnt_eq hS hg] at h1
  set J := ∫⁻ x in Icc a b, ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g (x, v) - (S x).gas v|) with hJ
  have hsum : ENNReal.ofReal s * J ≤ ENNReal.ofReal (2 * H) := by
    calc ENNReal.ofReal s * J = ∫⁻ x in Icc a b, ENNReal.ofReal s *
          ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g (x, v) - (S x).gas v|) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in Icc a b, ((∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v))) +
            ENNReal.ofReal (C * s ^ 2)) := by
          refine lintegral_mono fun x => ?_
          have h3 := (h (S x) (S x) (fun v => g (x, v)) (hb x) (hb x) (hg.comp measurable_prodMk_left)
            (fun v => hg0 _)).2 s ⟨hs0.le, hsC⟩
          have h4 : ENNReal.ofReal s * (∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |g (x, v) - (S x).gas v|)) =
              ∫⁻ v, ENNReal.ofReal (s * ang v ^ 2 * |g (x, v) - (S x).gas v|) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun v => ?_
            rw [← ENNReal.ofReal_mul hs0.le, mul_assoc s]
          exact h4.trans_le h3
      _ ≤ (∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (g (x, v)) ((S x).gas v))) +
            ENNReal.ofReal (C * s ^ 2) * ENNReal.ofReal l := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
          gcongr
          exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal H + ENNReal.ofReal H := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          gcongr
          have h4 : C * s ^ 2 * l = C⁻¹ * (H * (l / (H + l))) := by
            rw [hs, mul_pow, div_pow, hNs]
            field_simp
          rw [h4]
          have h5 : l / (H + l) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have h6 : H * (l / (H + l)) ≤ H := mul_le_of_le_one_right hH.le h5
          exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hC)).trans h6
      _ = _ := by rw [← ENNReal.ofReal_add hH.le hH.le, two_mul]
  have h6 : ENNReal.ofReal s⁻¹ * ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hs0.ne', ENNReal.ofReal_one]
  calc J = ENNReal.ofReal s⁻¹ * (ENNReal.ofReal s * J) := by rw [← mul_assoc, h6, one_mul]
    _ ≤ ENNReal.ofReal s⁻¹ * ENNReal.ofReal (2 * H) := by gcongr
    _ = ENNReal.ofReal (s⁻¹ * (2 * H)) := (ENNReal.ofReal_mul (by positivity)).symm
    _ = _ := by
        congr 1
        rw [hs]
        field_simp

/-! ### The displacement -/

/-- A solution with its mass coordinate `y`, and the entropy relative to the state of the wave at `y(t, x) / t`. -/
structure GasData (p W H t₀ : ℝ) (L R : State) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ) : Prop where
  one_le : 1 ≤ t₀
  H1 : 1 ≤ H
  Hle : H ≤ t₀
  W0 : 0 ≤ W
  hp : 6 < p
  sol : IsSolution 1 p t₀ (Ici t₀) f f₀
  norm : ∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W
  coord : IsMassCoord t₀ (t₀ * (massWave L R 0).u) (Ici t₀) f y
  ent : ∀ t ≥ t₀, relEnt (f t) (fun z => (massWave L R (y t z.1 / t)).gas z.2) ≤ ENNReal.ofReal H

/-- The displacement `𝖹(t, x) = t Ξ(y(t, x) / t) - x`. -/
noncomputable def shiftZ (L R : State) (y : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := t * fanMap L R (y t x / t) - x

section shift

variable {m B K C p W H t₀ : ℝ} {L R : State} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

theorem GasData.pos (G : GasData p W H t₀ L R f f₀ y) {t : ℝ} (ht : t₀ ≤ t) : 0 < t := by linarith [G.one_le]

theorem GasData.y_cont (G : GasData p W H t₀ L R f f₀ y) {t : ℝ} (ht : t₀ ≤ t) : Continuous (y t) :=
  G.coord.cont.comp_continuous (f := fun x : ℝ => (t, x)) (by fun_prop) (fun _ => ⟨ht, mem_univ _⟩)

theorem GasData.y_lip (G : GasData p W H t₀ L R f f₀ y) (T : ℝ) (hT : t₀ ≤ T) : ∃ k : NNReal,
    ∀ t ∈ Icc t₀ T, ∀ t' ∈ Icc t₀ T, ∀ x x', |y t x - y t' x'| ≤ k * max |t - t'| |x - x'| := by
  obtain ⟨k, hk⟩ := massCoord_lipschitz G.hp W G.W0
  refine ⟨k, fun t ht t' ht' x x' => ?_⟩
  have h1 := (hk t₀ T _ f f₀ y hT (Global.isSolution_mono Icc_subset_Ici_self G.sol) (fun t ht => G.norm t ht.1)
    (Global.isMassCoord_mono Icc_subset_Ici_self G.coord)).dist_le_mul (t, x) ⟨ht, mem_univ _⟩ (t', x') ⟨ht', mem_univ _⟩
  simpa only [Function.uncurry, Real.dist_eq, Prod.dist_eq] using h1

theorem GasData.meas (G : GasData p W H t₀ L R f f₀ y) (t : ℝ) : Measurable (f t) :=
  G.sol.meas.comp measurable_prodMk_left

theorem GasData.state_meas (G : GasData p W H t₀ L R f f₀ y) (h : WP m B K L R) {t : ℝ} (ht : t₀ ≤ t) :
    StateMeas (fun x => massWave L R (y t x / t)) :=
  stateMeas_comp h.K0 h.lip ((G.y_cont ht).div_const t)

/-- The bound of the mean at one time. -/
theorem GasData.mean (G : GasData p W H t₀ L R f f₀ y) (h : WP m B K L R) (hY : YoungC m B C) {t : ℝ} (ht : t₀ ≤ t)
    {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ x in Icc a b, ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f t (x, v) - (massWave L R (y t x / t)).gas v|)) ≤
      ENNReal.ofReal (C * Real.sqrt (H * (H + (b - a)))) :=
  hY (fun x => massWave L R (y t x / t)) (f t) (G.state_meas h ht) (fun _ => h.box _) (G.meas t) (G.sol.nonneg t ht) H
    (by linarith [G.H1]) (G.ent t ht) a b hab

theorem GasData.shift_space (G : GasData p W H t₀ L R f f₀ y) (h : WP m B K L R) (hC : 1 ≤ C) (hY : YoungC m B C)
    {t : ℝ} (ht : t₀ ≤ t) (x x' : ℝ) :
    |shiftZ L R y t x - shiftZ L R y t x'| ≤ m⁻¹ * C * Real.sqrt (H * (H + |x - x'|)) := by
  have hm := h.m0
  have ht0 := G.pos ht
  obtain ⟨k, hk⟩ := G.y_lip t ht
  have hgood := XMain.slice_good G.hp G.W0 (G.meas t) (G.norm t ht)
  have hdm : Measurable fun x : ℝ => dens (fun v => f t (x, v)) :=
    (XMain.measurable_dens G.sol.meas).comp (measurable_prodMk_left (x := t))
  have hdi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => dens (fun v => f t (x, v))) volume a b := fun a b =>
    (intervalIntegrable_const (c := W * XMain.velConst)).mono_fun hdm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_of_ae hgood] with x hx
      have h1 := (abs_nonneg _).trans hx.2.2.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
      exact hx.2.2.1)
  have key : ∀ a b : ℝ, a ≤ b → |shiftZ L R y t b - shiftZ L R y t a| ≤
      m⁻¹ * C * Real.sqrt (H * (H + |b - a|)) := by
    intro a b hab
    have hlip : LipschitzOnWith (Real.toNNReal (m⁻¹ * k + 1)) (shiftZ L R y t) (Icc a b) := by
      refine LipschitzOnWith.of_dist_le_mul fun x _ x' _ => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
      have h1 := h.fan_lip (y t x / t) (y t x' / t)
      have h2 := hk t ⟨ht, le_rfl⟩ t ⟨ht, le_rfl⟩ x x'
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h2
      have h3 : shiftZ L R y t x - shiftZ L R y t x' =
          t * (fanMap L R (y t x / t) - fanMap L R (y t x' / t)) - (x - x') := by unfold shiftZ; ring
      rw [h3]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos ht0]
      have h4 : t * |fanMap L R (y t x / t) - fanMap L R (y t x' / t)| ≤ m⁻¹ * |y t x - y t x'| := by
        rw [← sub_div, abs_div, abs_of_pos ht0] at h1
        calc _ ≤ t * (m⁻¹ * (|y t x - y t x'| / t)) := by gcongr
          _ = _ := by field_simp
      calc _ ≤ m⁻¹ * (k * |x - x'|) + |x - x'| :=
            add_le_add (h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) le_rfl
        _ = _ := by ring
    have h1 := XMain.ac_abs_le (φ := y t) (β := fun x => dens (fun v => f t (x, v))) (ψ := shiftZ L R y t)
      (D := fun x => ((massWave L R (y t x / t)).ρ)⁻¹ * dens (fun v => f t (x, v)) - 1) hab hlip (hdi a b)
      (fun x _ => by linarith [G.coord.space t ht a x]) (fun x _ hx => by
        have h2 : HasDerivAt (fun x => fanMap L R (y t x / t))
            (((massWave L R (y t x / t)).ρ)⁻¹ * (dens (fun v => f t (x, v)) / t)) x :=
          HasDerivAt.comp (h₂ := fanMap L R) (h := fun x => y t x / t) x (h.deriv _) (hx.div_const t)
        have h3 := (h2.const_mul t).sub (hasDerivAt_id' x)
        have h4 : t * (((massWave L R (y t x / t)).ρ)⁻¹ * (dens (fun v => f t (x, v)) / t)) - 1 =
            ((massWave L R (y t x / t)).ρ)⁻¹ * dens (fun v => f t (x, v)) - 1 := by field_simp
        rw [h4] at h3
        exact h3)
    have h2 : ENNReal.ofReal |shiftZ L R y t b - shiftZ L R y t a| ≤
        ENNReal.ofReal (m⁻¹ * C * Real.sqrt (H * (H + |b - a|))) := by
      refine h1.trans ?_
      calc _ ≤ ∫⁻ x in Icc a b, ENNReal.ofReal m⁻¹ *
            ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f t (x, v) - (massWave L R (y t x / t)).gas v|) := by
            refine lintegral_mono_ae (ae_restrict_of_ae ?_)
            filter_upwards [hgood] with x hx
            exact (h.quot_le _ hx.1 hx.2.1).1
        _ = ENNReal.ofReal m⁻¹ * ∫⁻ x in Icc a b,
            ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f t (x, v) - (massWave L R (y t x / t)).gas v|) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (C * Real.sqrt (H * (H + (b - a)))) := by
            gcongr
            exact G.mean h hY ht hab
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), abs_of_nonneg (by linarith : 0 ≤ b - a), mul_assoc]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  rcases le_total x' x with hx | hx
  · exact key x' x hx
  · rw [abs_sub_comm, abs_sub_comm x x']; exact key x x' hx

/-- The displacement changes little in time at some point near `x₀`. -/
theorem GasData.shift_time (G : GasData p W H t₀ L R f f₀ y) (h : WP m B K L R) (hC : 1 ≤ C) (hY : YoungC m B C)
    {t : ℝ} (ht : t₀ ≤ t) (x₀ : ℝ) :
    ∃ x ∈ Icc x₀ (x₀ + t), |shiftZ L R y t x - shiftZ L R y t₀ x| ≤ m⁻¹ * C * Real.sqrt (H * (H + t)) := by
  have hm := h.m0
  have hB := h.B1
  have ht₀0 : 0 < t₀ := by linarith [G.one_le]
  have ht0 := G.pos ht
  have hH := G.H1
  obtain ⟨k, hk⟩ := G.y_lip t ht
  set A₁ := m⁻¹ * C * Real.sqrt (H * (H + t)) with hA₁
  have hA₁0 : 0 < A₁ := by
    have : 0 < Real.sqrt (H * (H + t)) := Real.sqrt_pos.2 (by positivity)
    positivity
  -- the times are cut off, so that the functions are measurable
  set σ : ℝ → ℝ := fun r => max t₀ r with hσ
  have hσm : ∀ r, t₀ ≤ σ r := fun r => le_max_left _ _
  have hσe : ∀ r ≥ t₀, σ r = r := fun r hr => max_eq_right hr
  have hσc : Continuous σ := by simp only [hσ]; fun_prop
  have hyc : Continuous fun q : ℝ × ℝ => y (σ q.1) q.2 :=
    G.coord.cont.comp_continuous (f := fun q : ℝ × ℝ => (σ q.1, q.2)) (by fun_prop) (fun q => ⟨hσm _, mem_univ _⟩)
  have hψ : Continuous fun q : ℝ × ℝ => y (σ q.1) q.2 / σ q.1 :=
    hyc.div (hσc.comp continuous_fst) fun q => (G.pos (hσm q.1)).ne'
  obtain ⟨c1, c2, c3⟩ := continuous_states h.K0 h.lip
  have hgas : Measurable fun q : (ℝ × ℝ) × Vec3 => (massWave L R (y (σ q.1.1) q.1.2 / σ q.1.1)).gas q.2 := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => (massWave L R (y (σ q.1.1) q.1.2 / σ q.1.1)).ρ :=
      (c1.comp hψ).measurable.comp measurable_fst
    have h2 : Measurable fun q : (ℝ × ℝ) × Vec3 => (massWave L R (y (σ q.1.1) q.1.2 / σ q.1.1)).u :=
      (c2.comp hψ).measurable.comp measurable_fst
    have h3 : Measurable fun q : (ℝ × ℝ) × Vec3 => (massWave L R (y (σ q.1.1) q.1.2 / σ q.1.1)).θ :=
      (c3.comp hψ).measurable.comp measurable_fst
    have h4 : Measurable fun q : (ℝ × ℝ) × Vec3 =>
        ‖q.2 - (massWave L R (y (σ q.1.1) q.1.2 / σ q.1.1)).u • e1‖ ^ 2 :=
      ((measurable_snd.sub (h2.smul_const e1)).norm).pow_const 2
    exact (h1.mul (((h3.const_mul _).pow_const _))).mul ((h4.neg.div (h3.const_mul _)).exp)
  set J : ℝ → ℝ → ℝ≥0∞ := fun r x => ∫⁻ v, ENNReal.ofReal (ang v ^ 2 * |f r (x, v) -
    (massWave L R (y (σ r) x / σ r)).gas v|) with hJ
  have hJm : Measurable (Function.uncurry J) := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2) :=
      G.sol.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => (q.1.1, (q.1.2, q.2)))
    have h2 : Measurable fun q : (ℝ × ℝ) × Vec3 => ang q.2 ^ 2 := by unfold ang angR; fun_prop
    exact (h2.mul (continuous_abs.measurable.comp (h1.sub hgas))).ennreal_ofReal.lintegral_prod_right'
  -- the bound at almost all points
  have hpt : ∀ᵐ x : ℝ, ENNReal.ofReal |shiftZ L R y t x - shiftZ L R y t₀ x| ≤
      ∫⁻ r in Icc t₀ t, ENNReal.ofReal m⁻¹ * J r x := by
    filter_upwards [XMain.ae_swap (t₀ := t₀) (T := t) G.W0 G.sol.meas (fun r hr => G.norm r hr.1), G.coord.time]
      with x hx hxt
    have hgood : ∀ᵐ r ∂volume.restrict (Icc t₀ t), Integrable (fun v => f r (x, v)) ∧
        Integrable (fun v : Vec3 => v 0 * f r (x, v)) ∧ |massFlux (fun v => f r (x, v))| ≤ W * XMain.velConst := by
      filter_upwards [hx] with r hr
      obtain ⟨h1, h2, -, h3⟩ := XMain.vel_bounds G.hp G.W0
        (G.sol.meas.comp (by fun_prop : Measurable fun v : Vec3 => (r, ((x, v) : Phase)))) hr
      exact ⟨h1, h2, h3⟩
    have hmm : Measurable fun r : ℝ => massFlux (fun v => f r (x, v)) :=
      (XMain.measurable_massFlux G.sol.meas).comp (measurable_prodMk_right (y := x))
    have hmi : IntervalIntegrable (fun r : ℝ => massFlux (fun v => f r (x, v))) volume t₀ t := by
      refine (intervalIntegrable_const (c := W * XMain.velConst)).mono_fun hmm.aestronglyMeasurable ?_
      rw [uIoc_of_le ht]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hgood] with r hr
      have h1 := (abs_nonneg _).trans hr.2.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
      exact hr.2.2
    have hlip : LipschitzOnWith (Real.toNNReal (m⁻¹ * k + B)) (fun r => r * fanMap L R (y r x / r)) (Icc t₀ t) := by
      refine LipschitzOnWith.of_dist_le_mul fun r hr r' hr' => ?_
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
      have hr0 := G.pos hr.1
      have h1 := h.fan_lip (y r x / r) (y r' x / r)
      have h2 := h.time_lip (y r' x) hr0 (G.pos hr'.1)
      have h3 := hk r hr r' hr' x x
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h3
      rw [← sub_div, abs_div, abs_of_pos hr0] at h1
      calc _ ≤ |r * fanMap L R (y r x / r) - r * fanMap L R (y r' x / r)| +
            |r * fanMap L R (y r' x / r) - r' * fanMap L R (y r' x / r')| := abs_sub_le _ _ _
        _ ≤ r * (m⁻¹ * (|y r x - y r' x| / r)) + B * |r - r'| := by
            refine add_le_add ?_ h2
            rw [← mul_sub, abs_mul, abs_of_pos hr0]
            gcongr
        _ = m⁻¹ * |y r x - y r' x| + B * |r - r'| := by field_simp
        _ ≤ m⁻¹ * (k * |r - r'|) + B * |r - r'| := by gcongr
        _ = _ := by ring
    have h1 := XMain.ac_abs_le (φ := fun r => y r x) (β := fun r => -massFlux (fun v => f r (x, v)))
      (ψ := fun r => r * fanMap L R (y r x / r))
      (D := fun r => (massWave L R (y r x / r)).u + ((massWave L R (y r x / r)).ρ)⁻¹ * -massFlux (fun v => f r (x, v)))
      ht hlip hmi.neg
      (fun r hr => by
        have h2 := hxt r hr.1
        rw [intervalIntegral.integral_neg]
        linarith)
      (fun r hr hd => h.time_deriv (ht₀0.trans hr.1) hd)
    have h2 : shiftZ L R y t x - shiftZ L R y t₀ x =
        t * fanMap L R (y t x / t) - t₀ * fanMap L R (y t₀ x / t₀) := by unfold shiftZ; ring
    rw [h2]
    refine h1.trans (lintegral_mono_ae ?_)
    filter_upwards [hgood, ae_restrict_mem measurableSet_Icc] with r hr hrI
    simp only [hJ, hσe r hrI.1]
    exact (h.quot_le _ hr.1 hr.2.1).2
  -- the integral over the points
  have hint : ∫⁻ x in Icc x₀ (x₀ + t), ENNReal.ofReal |shiftZ L R y t x - shiftZ L R y t₀ x| ≤
      ENNReal.ofReal (A₁ * (t - t₀)) := by
    calc _ ≤ ∫⁻ x in Icc x₀ (x₀ + t), ∫⁻ r in Icc t₀ t, ENNReal.ofReal m⁻¹ * J r x :=
          lintegral_mono_ae (ae_restrict_of_ae hpt)
      _ = ∫⁻ r in Icc t₀ t, ∫⁻ x in Icc x₀ (x₀ + t), ENNReal.ofReal m⁻¹ * J r x :=
          lintegral_lintegral_swap ((hJm.comp measurable_swap).const_mul _).aemeasurable
      _ ≤ ∫⁻ _r in Icc t₀ t, ENNReal.ofReal A₁ := by
          refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have h1 := G.mean h hY hr.1 (a := x₀) (b := x₀ + t) (by linarith)
          rw [add_sub_cancel_left] at h1
          simp only [hJ, hσe r hr.1]
          calc _ ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (C * Real.sqrt (H * (H + t))) := by gcongr
            _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), hA₁, mul_assoc]
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hA₁0.le]
  by_contra hno
  push Not at hno
  have h1 : ENNReal.ofReal (A₁ * t) ≤ ENNReal.ofReal (A₁ * (t - t₀)) := by
    refine le_trans ?_ hint
    calc _ = ∫⁻ _x in Icc x₀ (x₀ + t), ENNReal.ofReal A₁ := by
          rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left, ← ENNReal.ofReal_mul hA₁0.le]
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun x hx => ENNReal.ofReal_le_ofReal (hno x hx).le
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA₁0.le (by linarith))] at h1
  nlinarith

/-- The displacement is at most `C (H (t + |x|))^{1/2}`. -/
theorem GasData.shift_bound (G : GasData p W H t₀ L R f f₀ y) (h : WP m B K L R) (hC : 1 ≤ C) (hY : YoungC m B C)
    {t : ℝ} (ht : t₀ ≤ t) (x : ℝ) :
    |shiftZ L R y t x| ≤ 3 * (m⁻¹ * C) * Real.sqrt (B + 2) * Real.sqrt (H * (t + |x|)) := by
  have hm := h.m0
  have hB := h.B1
  have ht₀0 : 0 < t₀ := by linarith [G.one_le]
  have ht0 := G.pos ht
  have hH := G.H1
  have hHt : H ≤ t := G.Hle.trans ht
  set x₀ := t₀ * (massWave L R 0).u with hx₀
  have hx₀b : |x₀| ≤ B * t := by
    rw [hx₀, abs_mul, abs_of_pos ht₀0, mul_comm]
    have := (h.box 0).2.2.1
    gcongr
  obtain ⟨x₁, hx₁, h1⟩ := G.shift_time h hC hY ht x₀
  have h2 := G.shift_space h hC hY ht x x₁
  have h3 := G.shift_space h hC hY le_rfl x₁ x₀
  have h4 : shiftZ L R y t₀ x₀ = 0 := by
    unfold shiftZ
    rw [G.coord.base, zero_div, h.ident, zero_mul, add_zero, sub_self]
  rw [h4, sub_zero, abs_of_nonneg (by linarith [hx₁.1] : 0 ≤ x₁ - x₀)] at h3
  have hx0 := abs_nonneg x
  have hq : Real.sqrt (B + 2) * Real.sqrt (H * (t + |x|)) = Real.sqrt (H * ((B + 2) * (t + |x|))) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  rw [mul_assoc _ (Real.sqrt (B + 2)), hq]
  set q := Real.sqrt (H * ((B + 2) * (t + |x|))) with hqd
  have h0 := abs_le.1 hx₀b
  have hBx : 0 ≤ B * |x| := by positivity
  have hBt : t ≤ B * t := by nlinarith
  have hx₁b : |x₁| ≤ B * t + t := abs_le.2 ⟨by linarith [hx₁.1, h0.1], by linarith [hx₁.2, h0.2]⟩
  have q1 : Real.sqrt (H * (H + |x - x₁|)) ≤ q := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have := abs_sub x x₁
    nlinarith
  have q2 : Real.sqrt (H * (H + t)) ≤ q := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by linarith))
    nlinarith
  have q3 : Real.sqrt (H * (H + (x₁ - x₀))) ≤ q := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by linarith))
    nlinarith [hx₁.2]
  have h5 : shiftZ L R y t x = (shiftZ L R y t x - shiftZ L R y t x₁) +
      (shiftZ L R y t x₁ - shiftZ L R y t₀ x₁) + shiftZ L R y t₀ x₁ := by ring
  have hA : 0 ≤ m⁻¹ * C := by positivity
  rw [h5]
  refine (abs_add_three _ _ _).trans ?_
  calc _ ≤ m⁻¹ * C * q + m⁻¹ * C * q + m⁻¹ * C * q :=
        add_le_add (add_le_add (h2.trans (by gcongr)) (h1.trans (by gcongr))) (h3.trans (by gcongr))
    _ = _ := by ring

end shift

/-! ### From the mass coordinate to the place -/

section compare

variable {m B K C p W H t₀ : ℝ} {L R : State} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

/-- The constant in the bound for the displacement. -/
noncomputable def shiftC (m B C : ℝ) : ℝ := 3 * (m⁻¹ * C) * Real.sqrt (B + 2)

/-- Outside of `|x| ≤ farC t` both points are on the same side of the wave. -/
noncomputable def farC (m B K C : ℝ) : ℝ := 1 + 8 * shiftC m B C ^ 2 + 2 * K

/-- The state of the wave at the mass coordinate of the gas is close to the one at the place, in `L²(dx)`. -/
theorem GasData.dist_int (G : GasData p W H t₀ L R f f₀ y) (h : WP m B K L R) (hC : 1 ≤ C) (hY : YoungC m B C)
    {t : ℝ} (ht : t₀ ≤ t) :
    (∫⁻ x, ENNReal.ofReal (stateDist (massWave L R (y t x / t)) (centeredWave L R (x / t)) ^ 2)) ≤
      ENNReal.ofReal (2 * farC m B K C * (1 + farC m B K C) * K ^ 2 * shiftC m B C ^ 2 * H) := by
  have hK := h.K1
  have ht0 := G.pos ht
  have hH := G.H1
  have hHt : H ≤ t := G.Hle.trans ht
  set A := shiftC m B C with hA
  set A₃ := farC m B K C with hA₃
  have hA₃e : A₃ = 1 + 8 * A ^ 2 + 2 * K := rfl
  have hA0 : 0 ≤ A ^ 2 := sq_nonneg A
  have hA₃0 : 0 < A₃ := by rw [hA₃e]; linarith
  have hZ : ∀ x, shiftZ L R y t x ^ 2 ≤ A ^ 2 * (H * (t + |x|)) := by
    intro x
    have h1 := G.shift_bound h hC hY ht x
    have h2 : 0 ≤ H * (t + |x|) := by positivity
    calc shiftZ L R y t x ^ 2 = |shiftZ L R y t x| ^ 2 := (sq_abs _).symm
      _ ≤ (A * Real.sqrt (H * (t + |x|))) ^ 2 := by gcongr; exact h1
      _ = _ := by rw [mul_pow, Real.sq_sqrt h2]
  have hfan : ∀ x, fanMap L R (y t x / t) = (x + shiftZ L R y t x) / t := by
    intro x
    unfold shiftZ
    field_simp
    ring
  have hpt : ∀ x, ENNReal.ofReal (stateDist (massWave L R (y t x / t)) (centeredWave L R (x / t)) ^ 2) ≤
      (Icc (-(A₃ * t)) (A₃ * t)).indicator (fun _ => ENNReal.ofReal (K ^ 2 * A ^ 2 * H * (1 + A₃) / t)) x := by
    intro x
    rw [← h.fan, hfan]
    have hz := hZ x
    set Z := shiftZ L R y t x with hZd
    by_cases hx : x ∈ Icc (-(A₃ * t)) (A₃ * t)
    · rw [indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := h.clip ((x + Z) / t) (x / t)
      have e : (x + Z) / t - x / t = Z / t := by ring
      rw [e] at h1
      have h3 := stateDist_nonneg (centeredWave L R ((x + Z) / t)) (centeredWave L R (x / t))
      have hxb : |x| ≤ A₃ * t := abs_le.2 hx
      calc _ ≤ (K * |Z / t|) ^ 2 := by gcongr
        _ = K ^ 2 * Z ^ 2 / t ^ 2 := by rw [mul_pow, sq_abs]; ring
        _ ≤ K ^ 2 * (A ^ 2 * (H * (t + A₃ * t))) / t ^ 2 := by
            gcongr
            exact hz.trans (by gcongr)
        _ = _ := by field_simp
    · rw [indicator_of_notMem hx]
      have hxb : A₃ * t < |x| := by
        by_contra hcon
        exact hx (abs_le.1 (not_lt.1 hcon))
      have hx0 : 0 < |x| := lt_trans (by positivity) hxb
      have h1 : |Z| ≤ |x| / 2 := by
        refine abs_le_of_sq_le_sq ?_ (by positivity)
        have h2 : 8 * A ^ 2 * t ≤ |x| := by
          have : 8 * A ^ 2 * t ≤ A₃ * t := by gcongr; rw [hA₃e]; linarith
          linarith
        have h3 : t ≤ |x| := by
          have : 1 * t ≤ A₃ * t := by gcongr; rw [hA₃e]; linarith
          linarith
        calc Z ^ 2 ≤ A ^ 2 * (H * (t + |x|)) := hz
          _ ≤ A ^ 2 * (t * (|x| + |x|)) := by gcongr
          _ = (8 * A ^ 2 * t) * |x| / 4 := by ring
          _ ≤ |x| * |x| / 4 := by gcongr
          _ = _ := by ring
      have h2 := abs_le.1 h1
      have hKt : 2 * K * t ≤ A₃ * t := by gcongr; rw [hA₃e]; linarith
      have hKt0 : 0 ≤ K * t := by positivity
      have e : centeredWave L R ((x + Z) / t) = centeredWave L R (x / t) := by
        rcases le_total 0 x with hs | hs
        · rw [abs_of_nonneg hs] at hxb h2
          rw [h.cR _ ((le_div_iff₀ ht0).2 (by linarith)), h.cR _ ((le_div_iff₀ ht0).2 (by linarith))]
        · rw [abs_of_nonpos hs] at hxb h2
          rw [h.cL _ ((div_le_iff₀ ht0).2 (by linarith)), h.cL _ ((div_le_iff₀ ht0).2 (by linarith))]
      rw [e, stateDist_self]
      simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

end compare

/-! ### From the smooth reference to the wave -/

theorem integrable_gas {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) : Integrable S.gas := by
  refine Integrable.of_integral_ne_zero ?_
  have h : ∫ v, S.gas v = S.ρ := XMain.dens_gas hθ
  rw [h]
  exact hρ.ne'

/-- A bound for the density: `s |ρ - ρ_M| ≤ ∫ h[g | M] dv + C s²`. -/
theorem young_dens {C : ℝ} (hC : 1 ≤ C) {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) {g : Vec3 → ℝ} (hg : Measurable g)
    (hY : ∀ s ∈ Icc (0 : ℝ) C⁻¹, (∫⁻ v, ENNReal.ofReal (s * ang v ^ 2 * |g v - S.gas v|)) ≤
        (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) + ENNReal.ofReal (C * s ^ 2))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) C⁻¹) :
    ENNReal.ofReal (s * |dens g - S.ρ|) ≤
      (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) + ENNReal.ofReal (C * s ^ 2) := by
  have hC0 : 0 < C := by linarith
  have hC' : 0 < C⁻¹ := by positivity
  have hgas := integrable_gas hρ hθ
  by_cases hE : (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) = ⊤
  · rw [hE]; simp
  have hle : ∀ s ∈ Icc (0 : ℝ) C⁻¹, (∫⁻ v, ENNReal.ofReal (s * |g v - S.gas v|)) ≤
      (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) + ENNReal.ofReal (C * s ^ 2) := by
    intro s hs
    refine le_trans (lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_) (hY s hs)
    have h1 : 1 ≤ ang v ^ 2 := one_le_pow₀ (one_le_ang v)
    have h2 := hs.1
    calc s * |g v - S.gas v| = s * 1 * |g v - S.gas v| := by ring
      _ ≤ _ := by gcongr
  have hint0 : Integrable (fun v => C⁻¹ * (g v - S.gas v)) := by
    refine ⟨((hg.aestronglyMeasurable).sub hgas.aestronglyMeasurable).const_mul _, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (hle C⁻¹ ⟨hC'.le, le_rfl⟩))
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hE, ENNReal.ofReal_lt_top⟩)
    refine lintegral_congr fun v => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hC']
  have hint : Integrable (fun v => g v - S.gas v) := by
    refine (hint0.const_mul C).congr (Eventually.of_forall fun v => ?_)
    simp only
    field_simp
  have hgi : Integrable g := by
    refine (hint.add hgas).congr (Eventually.of_forall fun v => ?_)
    simp
  have h1 : dens g - S.ρ = ∫ v, (g v - S.gas v) := by
    rw [integral_sub hgi hgas, ← XMain.dens_gas hθ]; rfl
  refine le_trans ?_ (hle s hs)
  have hs0 := hs.1
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.abs.const_mul s) (Eventually.of_forall fun v => by positivity),
    integral_const_mul, h1]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr
  exact abs_integral_le_integral_abs

/-- The entropy relative to the reference, without the weight. -/
theorem relEnt_le_weightedEnt {c : RefConst} (hc : c.Good) {t₀ T t : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ}
    (hF : IsRef c t₀ T F A r) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (ht : t ∈ Icc t₀ T) :
    relEnt (f t) (fun z => (F.state t (y t z.1)).gas z.2) ≤ ENNReal.ofReal c.m⁻¹ * weightedEnt F y f t := by
  have hm := hc.m_pos
  unfold relEnt weightedEnt
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  beta_reduce
  rw [← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (relDensity (f t z) (refGas F y t z)) ≤ _
  set k := relDensity (f t z) (refGas F y t z)
  rcases le_total k 0 with hk | hk
  · rw [ENNReal.ofReal_of_nonpos hk]
    exact bot_le
  · refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (hF.box_θ t ht (y t z.1)).1
    calc k = c.m⁻¹ * (c.m * k) := by field_simp
      _ ≤ c.m⁻¹ * (F.θ t (y t z.1) * k) := by gcongr

/-- **The reference drops out:** the entropy relative to the state of the wave at `y(t, x) / t` is at most `C₁ H₂`. -/
theorem gasData_of_tracks {c : RefConst} (hc : c.Good) {m B K : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (hK : 1 ≤ K) :
    ∃ m' B' K₀ C₁ : ℝ, 0 < m' ∧ 1 ≤ B' ∧ 1 ≤ K₀ ∧ 1 ≤ C₁ ∧
      ∀ (p W H₂ t₀ : ℝ) (L R : State) (F : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        6 < p → 1 ≤ H₂ → C₁ * H₂ ≤ t₀ → TracksWave c m B K p W H₂ t₀ L R F y f f₀ →
          WP m' B' K₀ L R ∧ GasData p (max W 0) (C₁ * H₂) t₀ L R f f₀ y := by
  obtain ⟨K₀, hK₀, hwp⟩ := exists_wp hm hB
  have hK₀p : 0 < K₀ := by linarith
  have hcm := hc.m_pos
  have hcB : 0 < c.B := by linarith [hc.one_le_B]
  obtain ⟨m', hm'⟩ : ∃ m', m' = min (m / K₀) (min c.m c.B⁻¹) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = max (K₀ * B) (max c.B c.m⁻¹) := ⟨_, rfl⟩
  have hm'0 : 0 < m' := by rw [hm']; positivity
  have hB'1 : 1 ≤ B' := by rw [hB']; exact le_max_of_le_left (by nlinarith)
  have a1 : m' ≤ m / K₀ := by rw [hm']; exact min_le_left _ _
  have a2 : m' ≤ c.m := by rw [hm']; exact (min_le_right _ _).trans (min_le_left _ _)
  have a3 : m' ≤ c.B⁻¹ := by rw [hm']; exact (min_le_right _ _).trans (min_le_right _ _)
  have a4 : K₀ * B ≤ B' := by rw [hB']; exact le_max_left _ _
  have a5 : c.B ≤ B' := by rw [hB']; exact (le_max_left _ _).trans (le_max_right _ _)
  have a6 : c.m⁻¹ ≤ B' := by rw [hB']; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hchange⟩ := change_reference hm'0 hB'1
  obtain ⟨Cc, hCc, hrel⟩ := XMain.relEnt_change hm'0 hB'1
  have hC0 : 0 < C := by linarith
  have hCc0 : 0 < Cc := by linarith
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = min m' 1 := ⟨_, rfl⟩
  have hr0 : 0 < r₀ := by rw [hr₀]; positivity
  have hr1 : r₀ ≤ 1 := by rw [hr₀]; exact min_le_right _ _
  have hrm : r₀ ≤ m' := by rw [hr₀]; exact min_le_left _ _
  have hK0 : 0 < K := by linarith
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = Cc * c.m⁻¹ + Cc * (2 / r₀ * K + 16 * C * K ^ 2 / r₀ ^ 2 * c.m⁻¹) + 1 := ⟨_, rfl⟩
  have hC₁1 : 1 ≤ C₁ := by
    have : 0 ≤ Cc * c.m⁻¹ + Cc * (2 / r₀ * K + 16 * C * K ^ 2 / r₀ ^ 2 * c.m⁻¹) := by positivity
    linarith
  refine ⟨m', B', K₀, C₁, hm'0, hB'1, hK₀, hC₁1, ?_⟩
  intro p W H₂ t₀ L R F y f f₀ hp hH₂ ht₀ hT
  have w := hwp m' B' hm'0 a1 a4 L R hT.conn hT.boxL hT.boxR hT.boxM
  refine ⟨w, ⟨hT.t₀_ge, one_le_mul_of_one_le_of_one_le hC₁1 hH₂, ht₀, le_max_right _ _, hp, hT.sol,
    fun t ht => (hT.norm t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), hT.coord, ?_⟩⟩
  intro t ht
  obtain ⟨r, hF'⟩ := hT.ref
  have hF := hF' t ht
  obtain ⟨d, hdm, hd1, hd2, hd3, -⟩ := hT.near
  have htI : t ∈ Icc t₀ t := ⟨ht, le_rfl⟩
  have ht1 : 1 ≤ t := hT.t₀_ge.trans ht
  have hyc : Continuous (y t) := hT.coord.cont.comp_continuous (f := fun x : ℝ => (t, x)) (by fun_prop)
    (fun _ => ⟨ht, mem_univ _⟩)
  have hfm : Measurable (f t) := hT.sol.meas.comp measurable_prodMk_left
  have hf0 : ∀ z, 0 ≤ f t z := hT.sol.nonneg t ht
  -- the state of the reference
  have hcomp : ∀ k : ℝ → ℝ → ℝ, (∀ y', ContDiffAt ℝ 2 (Function.uncurry k) (t, y')) → Continuous fun x => k t (y t x) :=
    fun k hk => continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := Function.uncurry k) (f := fun x => (t, y t x)) (hk _).continuousAt
        (by fun_prop : Continuous fun x => (t, y t x)).continuousAt
  have hτc := hcomp F.τ (hF.smooth_τ t htI)
  have huc := hcomp F.u (hF.smooth_u t htI)
  have hθc := hcomp F.θ (hF.smooth_θ t htI)
  have hρc : Continuous fun x => (F.state t (y t x)).ρ :=
    hτc.inv₀ fun x => (hcm.trans_le (hF.box_τ t htI (y t x)).1).ne'
  have hS : StateMeas (fun x => F.state t (y t x)) := ⟨hρc.measurable, huc.measurable, hθc.measurable⟩
  have hbox : ∀ y', (F.state t y').InBox m' B' := by
    intro y'
    obtain ⟨t1, t2⟩ := hF.box_τ t htI y'
    obtain ⟨t3, t4⟩ := hF.box_θ t htI y'
    refine ⟨a3.trans ?_, le_trans ?_ a6, (hF.box_u t htI y').trans a5, a2.trans t3, t4.trans a5⟩
    · exact inv_anti₀ (hcm.trans_le t1) t2
    · exact inv_anti₀ hcm t1
  have hS' : StateMeas (fun x => massWave L R (y t x / t)) := stateMeas_comp w.K0 w.lip (hyc.div_const t)
  -- the entropy relative to the reference
  have hh₁ : 0 ≤ c.m⁻¹ * H₂ := by positivity
  have hent : relEnt (f t) (fun z => (F.state t (y t z.1)).gas z.2) ≤ ENNReal.ofReal (c.m⁻¹ * H₂) := by
    refine (relEnt_le_weightedEnt hc hF y f htI).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact hT.ent t ht
  have hent' := hent
  rw [XMain.relEnt_eq hS hfm] at hent'
  have hfx : ∀ x, Measurable (fun v => f t (x, v)) := fun x => hfm.comp measurable_prodMk_left
  have HS : StartDat C r₀ (c.m⁻¹ * H₂) (c.m⁻¹ * H₂ + 1) 0 (fun x => dens (fun v => f t (x, v)))
      (fun x => (F.state t (y t x)).ρ)
      (fun x => ∫⁻ v, ENNReal.ofReal (relDensity (f t (x, v)) ((F.state t (y t x)).gas v))) (fun x => y t x - y t 0) :=
    { C1 := hC
      r0 := hr0
      r1 := hr1
      h0 := hh₁
      ht := le_rfl
      ρm := (XMain.measurable_dens hT.sol.meas).comp (measurable_prodMk_left (x := t))
      ρ0 := fun x => integral_nonneg fun v => hf0 _
      cR := hρc
      Rge := fun x => hrm.trans (hbox _).1
      Em := Measurable.lintegral_prod_right' (f := fun z : Phase =>
        ENNReal.ofReal (relDensity (f t z) ((F.state t (y t z.1)).gas z.2)))
        (XMain.relDensity_meas hfm (XMain.gas_field_meas hS)).ennreal_ofReal
      Eint := hent'
      young := fun x s hs => young_dens hC (hm'0.trans_le (hbox _).1) (hm'0.trans_le (hbox _).2.2.2.1) (hfx x)
        (hchange _ (F.state t (y t x)) _ (hbox (y t x)) (hbox (y t x)) (hfx x) fun v => hf0 _).2 hs
      y0 := sub_self _
      ysp := fun x x' => by rw [sub_sub_sub_cancel_right]; exact hT.coord.space t ht x x' }
  have hdK : ∀ y', d t y' ≤ K := fun y' => by
    refine (hd2 t ht y').trans ?_
    have : t ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    nlinarith
  have hdi := HS.ref_part hK (D := fun y' => d t (y' + y t 0)) (fun y' => (stateDist_nonneg _ _).trans (hd1 t ht _))
    (fun y' => hdK _) (by
      rw [lintegral_add_right_eq_self (fun y' => ENNReal.ofReal (d t y' ^ 2)) (y t 0)]
      exact hd3 t ht)
  simp only [sub_add_cancel] at hdi
  have hdist : (∫⁻ x, ENNReal.ofReal (stateDist (F.state t (y t x)) (massWave L R (y t x / t)) ^ 2)) ≤
      ENNReal.ofReal (2 / r₀ * K + 16 * C * K ^ 2 / r₀ ^ 2 * (c.m⁻¹ * H₂)) := by
    refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) hdi
    have h1 := hd1 t ht (y t x)
    have h2 := stateDist_nonneg (F.state t (y t x)) (massWave L R (y t x / t))
    gcongr
  refine (hrel (fun x => F.state t (y t x)) (fun x => massWave L R (y t x / t)) (f t) hS hS' (fun x => hbox (y t x))
    (fun x => w.box (y t x / t)) hfm hf0 (c.m⁻¹ * H₂) (2 / r₀ * K + 16 * C * K ^ 2 / r₀ ^ 2 * (c.m⁻¹ * H₂)) hh₁
    (by positivity) hent hdist).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have q1 : Cc * (2 / r₀ * K) ≤ Cc * (2 / r₀ * K) * H₂ := le_mul_of_one_le_right (by positivity) hH₂
  rw [hC₁]
  nlinarith

end WMean

end GasFollowsEuler
