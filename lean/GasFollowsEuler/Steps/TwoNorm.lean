-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.NormBound

public import GasFollowsEuler.Steps.Loss

public import GasFollowsEuler.Steps.StripAuxC

import Mathlib.Tactic

@[expose] public section

/-!
# The norm, with separate bounds for the entropy and for the entropy production (Lemma 11.1)

In `norm_bound` (Proposition 4.3) the number `κ` depends on `H₁`, which bounds the entropy and also the entropy production. In Section
11 the bound for the entropy production depends on `κ`. So `κ` must depend only on the bound for the entropy.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The hypotheses of Lemma 11.1: `EntropyHyp` with a bound `He` for the entropy and another one, `Hd + κ |I|`, for the entropy production
in a time interval `I`. -/
structure EntropyHyp₂ (m B He Hd κ t₀ T : ℝ) (f : ℝ → Phase → ℝ) (S : ℝ → ℝ → State) : Prop where
  meas : Measurable (fun q : ℝ × Phase => (S q.1 q.2.1).gas q.2.2)
  box : ∀ t ∈ Icc t₀ T, ∀ x, (S t x).InBox m B
  ent : ∀ t ∈ Icc t₀ T, relEnt (f t) (fun z => (S t z.1).gas z.2) ≤ ENNReal.ofReal He
  prod : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → totalProd f s t ≤ ENNReal.ofReal (Hd + κ * (t - s))

open StripTools

/-! ### The setting -/

private theorem tail_measurable (B lam : ℝ) : Measurable (tailGauss B lam) := by unfold tailGauss; fun_prop

private theorem tail_nonneg (B lam : ℝ) (v : Vec3) : 0 ≤ tailGauss B lam v := by unfold tailGauss; positivity

private theorem tail_cons (B lam : ℝ) (v w : Vec3) (σ : Sphere2) :
    tailGauss B lam (vPost v w σ.1) * tailGauss B lam (wPost v w σ.1) = tailGauss B lam v * tailGauss B lam w := by
  have h := norm_sq_vPost_add_wPost v w σ
  unfold tailGauss
  simp only [← Real.exp_add]
  congr 1
  have h2 : ‖vPost v w σ.1‖ ^ 2 / (8 * B) + ‖wPost v w σ.1‖ ^ 2 / (8 * B) = ‖v‖ ^ 2 / (8 * B) + ‖w‖ ^ 2 / (8 * B) := by
    rw [← add_div, ← add_div, h]
  linarith

private theorem tail_moment {B : ℝ} (hB : 1 ≤ B) (lam : ℝ) : gM (tailGauss B lam) ≠ ⊤ := by
  set a : ℝ := 1 / (8 * B) with ha
  have ha0 : 0 < a := by positivity
  have h1 : ∀ v : Vec3, ang v * (2 * tailGauss B lam v) ≤ 2 * Real.exp lam * (1 + 2 / a) * Real.exp (-(a / 2) * ‖v‖ ^ 2) := by
    intro v
    have h2 : ang v ≤ 1 + ‖v‖ ^ 2 := by
      have h3 := ang_sq v
      have h4 := one_le_ang v
      nlinarith
    have h5 : 1 + ‖v‖ ^ 2 ≤ (1 + 2 / a) * Real.exp (a / 2 * ‖v‖ ^ 2) := by
      have h6 := Real.add_one_le_exp (a / 2 * ‖v‖ ^ 2)
      calc 1 + ‖v‖ ^ 2 ≤ (1 + 2 / a) * (a / 2 * ‖v‖ ^ 2 + 1) := by
            have h7 : (1 + 2 / a) * (a / 2 * ‖v‖ ^ 2 + 1) = 1 + ‖v‖ ^ 2 + (a / 2 * ‖v‖ ^ 2 + 2 / a) := by
              field_simp; ring
            rw [h7]; have : 0 ≤ a / 2 * ‖v‖ ^ 2 + 2 / a := by positivity
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
    have h8 : tailGauss B lam v = Real.exp lam * (Real.exp (-(a / 2) * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2)) := by
      unfold tailGauss
      rw [← Real.exp_add (-(a / 2) * ‖v‖ ^ 2)]; congr 2; rw [ha]; ring
    have h9 : Real.exp (a / 2 * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    rw [h8]
    calc ang v * (2 * (Real.exp lam * (Real.exp (-(a / 2) * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2)))) ≤
        ((1 + 2 / a) * Real.exp (a / 2 * ‖v‖ ^ 2)) *
          (2 * (Real.exp lam * (Real.exp (-(a / 2) * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2)))) :=
          mul_le_mul_of_nonneg_right (h2.trans h5) (by positivity)
      _ = 2 * Real.exp lam * (1 + 2 / a) * Real.exp (-(a / 2) * ‖v‖ ^ 2) *
          (Real.exp (a / 2 * ‖v‖ ^ 2) * Real.exp (-(a / 2) * ‖v‖ ^ 2)) := by ring
      _ = _ := by rw [h9, mul_one]
  have hint : Integrable (fun v : Vec3 => 2 * Real.exp lam * (1 + 2 / a) * Real.exp (-(a / 2) * ‖v‖ ^ 2)) volume :=
    (integrable_exp_neg_mul_sq_vec3 (by positivity : 0 < a / 2)).const_mul _
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∫ v : Vec3, 2 * Real.exp lam * (1 + 2 / a) *
    Real.exp (-(a / 2) * ‖v‖ ^ 2))) ENNReal.ofReal_ne_top ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun v => by positivity)]
  exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (h1 v)

/-- For every solution with the hypotheses on the entropy the constants of the setting are the same. -/
private theorem ctx_split {p m B He : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hHe : 1 ≤ He) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ g : Vec3 → ℝ, ∀ (Hd κ t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State),
      t₀ ≤ T → IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp₂ m B He Hd κ t₀ T f S →
        ∃ H' : ℝ, Ctx g C H' p t₀ T f f₀ := by
  obtain ⟨ℓ, -, C, hC, hgas⟩ := gas_in_interval hm hB hHe
  refine ⟨C, hC, tailGauss B C, fun Hd κ t₀ T f f₀ S hT hsol hent => ⟨max 1 (Hd + |κ| * (T - t₀)), ?_⟩⟩
  refine ⟨tail_measurable B C, tail_nonneg B C, tail_cons B C, tail_moment hB C, hp, hT, hsol, hC, le_max_left _ _, ?_, ?_⟩
  · intro r hr
    have hfm : Measurable (f r) := hsol.meas.comp measurable_prodMk_left
    have h1 := (hgas (f r) (S r) hfm (hsol.nonneg r hr) (hent.meas.comp measurable_prodMk_left) (hent.box r hr)
      (hent.ent r hr)).2.2 C le_rfl
    refine le_trans ?_ h1
    have hang : Measurable ang := measurable_ang
    have hgm := tail_measurable B C
    have hm2 : Measurable fun z : Phase => ENNReal.ofReal ((C + ‖z.2‖ ^ 2) * max (f r z - tailGauss B C z.2) 0) := by
      fun_prop
    rw [Measure.volume_eq_prod, lintegral_prod _ hm2.aemeasurable]
    refine lintegral_mono fun x => lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
    rw [ang_sq]; linarith
  · intro s t hs hst htT
    refine (hent.prod s t hs hst htT).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : κ * (t - s) ≤ |κ| * (T - t₀) :=
      mul_le_mul (le_abs_self κ) (by linarith) (by linarith) (abs_nonneg κ)
    linarith [le_max_right 1 (Hd + |κ| * (T - t₀))]

/-! ### Integrals over a strip -/

/-- The integral over the strip. -/
private noncomputable def overStrip (ℓ t₀ s t a b : ℝ) (Φ : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ q in Icc s t, ∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), Φ (q, x)

private theorem strip_measurable (ℓ t₀ a b : ℝ) {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun q : ℝ => ∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), Φ (q, x) := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Icc (a + b * (q.1 - t₀)) (a + b * (q.1 - t₀) + 2 * ℓ)} :=
    (measurableSet_le (by fun_prop : Measurable fun q : ℝ × ℝ => a + b * (q.1 - t₀)) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop : Measurable fun q : ℝ × ℝ => a + b * (q.1 - t₀) + 2 * ℓ))
  have h1 := (hΦ.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have h2 : (fun q : ℝ => ∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), Φ (q, x)) = fun q : ℝ =>
      ∫⁻ x, {q : ℝ × ℝ | q.2 ∈ Icc (a + b * (q.1 - t₀)) (a + b * (q.1 - t₀) + 2 * ℓ)}.indicator Φ (q, x) := by
    ext q
    rw [← lintegral_indicator measurableSet_Icc]
    rfl
  rw [h2]; exact h1

private theorem overStrip_lin (ℓ t₀ s t a b : ℝ) {Φ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ≥0∞} {α β : ℝ≥0∞} (hα : α ≠ ⊤) (hβ : β ≠ ⊤)
    (h₁ : Measurable Ψ₁) (h : ∀ q, q.1 ∈ Icc s t → Φ q ≤ α * Ψ₁ q + β * Ψ₂ q) :
    overStrip ℓ t₀ s t a b Φ ≤ α * overStrip ℓ t₀ s t a b Ψ₁ + β * overStrip ℓ t₀ s t a b Ψ₂ := by
  unfold overStrip
  calc _ ≤ ∫⁻ q in Icc s t, (α * (∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), Ψ₁ (q, x)) +
        β * ∫⁻ x in Icc (a + b * (q - t₀)) (a + b * (q - t₀) + 2 * ℓ), Ψ₂ (q, x)) := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun q hq => ?_)
        beta_reduce
        rw [← lintegral_const_mul' _ _ hα, ← lintegral_const_mul' _ _ hβ,
          ← lintegral_add_left (f := fun x => α * Ψ₁ (q, x)) (by fun_prop)]
        exact lintegral_mono fun x => h (q, x) hq
    _ = _ := by
        rw [lintegral_add_left ((strip_measurable ℓ t₀ a b h₁).const_mul α), lintegral_const_mul' _ _ hα,
          lintegral_const_mul' _ _ hβ]

private theorem overStrip_le (ℓ t₀ s t a b : ℝ) {Φ : ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ) :
    overStrip ℓ t₀ s t a b Φ ≤ ∫⁻ q, Φ q ∂(slab s t) := by
  rw [slab_eq hΦ]
  exact lintegral_mono fun q => setLIntegral_le_lintegral _ _

private theorem overStrip_const (ℓ t₀ s t a b : ℝ) (hℓ : 0 ≤ ℓ) (k : ℝ≥0∞) :
    overStrip ℓ t₀ s t a b (fun _ => k) = k * ENNReal.ofReal (2 * ℓ * (t - s)) := by
  unfold overStrip
  simp only [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left]
  rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- The parts with a Gaussian factor contribute at most a constant times the length of the time interval. -/
private theorem overStrip_split {g : Vec3 → ℝ} {C H₁ p t₀ T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (c : Ctx g C H₁ p t₀ T f f₀) {ℓ s t : ℝ} (hℓ : 1 ≤ ℓ) (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) (a b : ℝ)
    {Φ Ψ : ℝ × ℝ → ℝ≥0∞} (hΨ : Measurable Ψ)
    (h : ∀ q, q.1 ∈ Icc s t → Φ q ≤ Ψ q + 4 * (exMass g (sl f q) * gM g) + 2 * gM g ^ 2) :
    overStrip ℓ t₀ s t a b Φ ≤ (∫⁻ q, Ψ q ∂(slab s t)) +
      ENNReal.ofReal ((4 * C * (gM g).toReal + 4 * (gM g).toReal ^ 2 * ℓ) * (t - s)) := by
  have hC := c.hC
  have hδ : 0 ≤ t - s := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hG4 : 4 * gM g ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) c.gfin
  have hG2 : 2 * gM g ^ 2 ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top c.gfin)
  have m1 : Measurable fun q => exMass g (sl f q) := meas_exMass c.hg c.slices'
  have h1 := overStrip_lin ℓ t₀ s t a b (Φ := Φ) (Ψ₁ := Ψ)
    (Ψ₂ := fun q => 4 * gM g * exMass g (sl f q) + 2 * gM g ^ 2 * 1) ENNReal.one_ne_top ENNReal.one_ne_top hΨ
    (fun q hq => (h q hq).trans (le_of_eq (by ring)))
  have h2 := overStrip_lin ℓ t₀ s t a b (Φ := fun q => 4 * gM g * exMass g (sl f q) + 2 * gM g ^ 2 * 1)
    (Ψ₁ := fun q => exMass g (sl f q)) (Ψ₂ := fun _ => 1) hG4 hG2 m1 (fun q _ => le_rfl)
  rw [overStrip_const ℓ t₀ s t a b hℓ0, one_mul] at h2
  rw [one_mul, one_mul] at h1
  have h3 := (overStrip_le ℓ t₀ s t a b m1).trans (c.exMass_slab hs hst htT)
  refine h1.trans (add_le_add (overStrip_le ℓ t₀ s t a b hΨ) (h2.trans ?_))
  set Γ := (gM g).toReal with hΓ
  have hΓ0 : 0 ≤ Γ := ENNReal.toReal_nonneg
  have hGΓ : gM g = ENNReal.ofReal Γ := (ENNReal.ofReal_toReal c.gfin).symm
  calc _ ≤ 4 * gM g * ENNReal.ofReal (C * (t - s)) + 2 * gM g ^ 2 * ENNReal.ofReal (2 * ℓ * (t - s)) := by gcongr
    _ = ENNReal.ofReal (4 * Γ * (C * (t - s))) + ENNReal.ofReal (2 * Γ ^ 2 * (2 * ℓ * (t - s))) := by
        rw [hGΓ, ENNReal.ofReal_mul (p := 4 * Γ) (by positivity), ENNReal.ofReal_mul (p := 4) (by norm_num),
          ENNReal.ofReal_mul (p := 2 * Γ ^ 2) (by positivity), ENNReal.ofReal_mul (p := 2) (q := Γ ^ 2) (by norm_num),
          ENNReal.ofReal_pow hΓ0, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private theorem opt {S N D : ℝ} (hN : 0 < N) (hD : 0 ≤ D) (h : ∀ lam > 0, S ≤ lam / 2 * N + 2 / lam * D) :
    S ≤ 2 * Real.sqrt (N * D) := by
  rcases hD.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, Real.sqrt_zero, mul_zero]
    by_contra hS
    push Not at hS
    have h1 := h (S / N) (by positivity)
    rw [← h0, mul_zero, add_zero] at h1
    have h2 : S / N / 2 * N = S / 2 := by field_simp
    linarith
  · have hr : 0 < Real.sqrt (N * D) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (N * D) ^ 2 = N * D := Real.sq_sqrt (by positivity)
    have h1 := h (2 * Real.sqrt (N * D) / N) (by positivity)
    have h2 : 2 * Real.sqrt (N * D) / N / 2 * N = Real.sqrt (N * D) := by field_simp
    have h3 : 2 / (2 * Real.sqrt (N * D) / N) * D = Real.sqrt (N * D) := by
      field_simp; linarith
    linarith

private theorem stripColl_eq (ℓ t₀ : ℝ) (f : ℝ → Phase → ℝ) (s t a b : ℝ) :
    stripColl ℓ t₀ f s t a b = overStrip ℓ t₀ s t a b (fun q => collN (sl f q)) := rfl

private theorem stripImbalance_eq (ℓ t₀ : ℝ) (f : ℝ → Phase → ℝ) (s t a b : ℝ) :
    stripImbalance ℓ t₀ f s t a b = overStrip ℓ t₀ s t a b (fun q => imb (sl f q)) := rfl

private theorem solve_split {C δ Γ D K A J : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ) (hΓ : 0 ≤ Γ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (r1 : A ≤ 2 * K + 2 * J + 16 * (C * δ * Γ)) (r2 : J ≤ C * C + 2 * (C * K))
    (r3 : ∀ lam > 0, K ≤ lam / 2 * (A + 8 * (C * δ * Γ)) + 2 / lam * D) :
    A ≤ ((2 + 4 * C) * (2 * C ^ 2 + 24 * C * Γ) + 2 * C ^ 2 + 16 * C * Γ) * (1 + δ) + 4 * (2 + 4 * C) ^ 2 * D := by
  set M := 2 + 4 * C with hM
  have hM1 : 6 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  set E := C * δ * Γ with hE
  have hE0 : 0 ≤ E := by positivity
  have h1 : A ≤ M * K + 2 * C ^ 2 + 16 * E := by rw [hM]; nlinarith
  have h2 := r3 M⁻¹ (by positivity)
  have h3 : M * K ≤ 1 / 2 * (A + 8 * E) + 2 * M ^ 2 * D := by
    have h4 := mul_le_mul_of_nonneg_left h2 hM0.le
    have h5 : M * (M⁻¹ / 2 * (A + 8 * E) + 2 / M⁻¹ * D) = 1 / 2 * (A + 8 * E) + 2 * M ^ 2 * D := by field_simp
    rwa [h5] at h4
  have h6 : M * K ≤ 2 * C ^ 2 + 24 * E + 4 * M ^ 2 * D := by linarith
  have h7 : A ≤ 4 * C ^ 2 + 40 * E + 4 * M ^ 2 * D := by linarith
  have h8 : 40 * E ≤ (M * (24 * C * Γ) + 16 * C * Γ) * δ := by
    have h9 : 0 ≤ C * δ * Γ := hE0
    have h10 : (M * (24 * C * Γ) + 16 * C * Γ) * δ = (24 * M + 16) * E := by rw [hE]; ring
    rw [h10]; exact mul_le_mul_of_nonneg_right (by linarith) hE0
  have h11 : 4 * C ^ 2 ≤ M * (2 * C ^ 2) := by nlinarith [sq_nonneg C]
  have h12 : 0 ≤ M * (2 * C ^ 2) * δ := by positivity
  have h13 : 0 ≤ M * (24 * C * Γ) + 16 * C * Γ := by positivity
  have h14 : 0 ≤ 2 * C ^ 2 * (1 + δ) := by positivity
  have h15 : (M * (2 * C ^ 2 + 24 * C * Γ) + 2 * C ^ 2 + 16 * C * Γ) * (1 + δ) =
      M * (2 * C ^ 2) + M * (2 * C ^ 2) * δ + (M * (24 * C * Γ) + 16 * C * Γ) + (M * (24 * C * Γ) + 16 * C * Γ) * δ +
        2 * C ^ 2 * (1 + δ) := by ring
  rw [h15]; linarith

/-- The bounds for the mass and for the collisions of the part above `2 g`, with the production of the entropy as a separate term. -/
private theorem global_split {g : Vec3 → ℝ} {C H₁ p t₀ T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (c : Ctx g C H₁ p t₀ T f f₀) {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    Ctx.qA g f s t ≤ ENNReal.ofReal (((2 + 4 * C) * (2 * C ^ 2 + 24 * C * (gM g).toReal) + 2 * C ^ 2 + 16 * C * (gM g).toReal) *
      (1 + (t - s)) + 4 * (2 + 4 * C) ^ 2 * (totalProd f s t).toReal) := by
  have hC := c.hC
  have hδ : 0 ≤ t - s := by linarith
  have hgf := c.gfin
  have hAf := c.qA_finite hs hst htT
  have hD := c.prod s t hs hst htT
  have hDf : totalProd f s t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD
  have hEf : ENNReal.ofReal (C * (t - s)) * gM g ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgf
  have hR : ∀ lam > (0 : ℝ), ENNReal.ofReal (lam / 2) * (Ctx.qA g f s t + 8 * (ENNReal.ofReal (C * (t - s)) * gM g)) ≠ ⊤ :=
    fun lam _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hAf, ENNReal.mul_ne_top (by norm_num) hEf⟩)
  have hR2 : ∀ lam > (0 : ℝ), ENNReal.ofReal (2 / lam) * totalProd f s t ≠ ⊤ := fun lam _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDf
  have hKf : Ctx.qK g f s t ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hR 1 one_pos, hR2 1 one_pos⟩) (c.qK_le hs hst htT one_pos)
  have hJ := c.qJ_le (ε := 0) le_rfl hs hst htT (m := ENNReal.ofReal C) (fun r hr x =>
    (lintegral_mono fun y => indicator_le_self _ _ y).trans (c.top_mass' ⟨hs.trans hr.1, hr.2.trans htT⟩))
  rw [zero_mul, zero_mul, ENNReal.ofReal_zero, add_zero] at hJ
  have hCC : ENNReal.ofReal C * ENNReal.ofReal C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hCK' : 2 * (ENNReal.ofReal C * Ctx.qK g f s t) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKf)
  have hJf : Ctx.qJ g f s t ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hCC, hCK'⟩) hJ
  have hC0 : 0 ≤ C := by linarith
  have hCδ : 0 ≤ C * (t - s) := by positivity
  have r1 : (Ctx.qA g f s t).toReal ≤ 2 * (Ctx.qK g f s t).toReal + 2 * (Ctx.qJ g f s t).toReal + 16 * (C * (t - s) * (gM g).toReal) := by
    have h2K : 2 * Ctx.qK g f s t ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hKf
    have h2J : 2 * Ctx.qJ g f s t ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hJf
    have h16 : 16 * (ENNReal.ofReal (C * (t - s)) * gM g) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hEf
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h2K, h2J⟩, h16⟩) (c.qA_le hs hst htT)
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h2K, h2J⟩) h16, ENNReal.toReal_add h2K h2J, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCδ] at h
    simpa using h
  have r2 : (Ctx.qJ g f s t).toReal ≤ C * C + 2 * (C * (Ctx.qK g f s t).toReal) := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hCC, hCK'⟩) hJ
    rw [ENNReal.toReal_add hCC hCK', ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC0] at h
    simpa using h
  have r3 : ∀ lam > 0, (Ctx.qK g f s t).toReal ≤ lam / 2 * ((Ctx.qA g f s t).toReal + 8 * (C * (t - s) * (gM g).toReal)) +
      2 / lam * (totalProd f s t).toReal := by
    intro lam hlam
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hR lam hlam, hR2 lam hlam⟩) (c.qK_le hs hst htT hlam)
    rw [ENNReal.toReal_add (hR lam hlam) (hR2 lam hlam), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add hAf (ENNReal.mul_ne_top (by norm_num) hEf), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hCδ, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
    simpa using h
  rw [← ENNReal.ofReal_toReal hAf]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD0 : 0 ≤ (totalProd f s t).toReal := ENNReal.toReal_nonneg
  have hK0 : 0 ≤ (Ctx.qK g f s t).toReal := ENNReal.toReal_nonneg
  have hG0 : 0 ≤ (gM g).toReal := ENNReal.toReal_nonneg
  generalize (totalProd f s t).toReal = D at *
  generalize (Ctx.qK g f s t).toReal = K at *
  generalize (Ctx.qA g f s t).toReal = A at *
  generalize (Ctx.qJ g f s t).toReal = J at *
  generalize (gM g).toReal = Γ at *
  generalize t - s = δ at *
  exact solve_split hC hδ hG0 hD0 hK0 r1 r2 r3

/-- The two inequalities for a strip in the proof of Lemma 11.1, in place of `strip_bounds` of Part I. The constant depends on the bound
`He` for the entropy, but not on `Hd`. The entropy production occurs in one more term on each right side. -/
theorem strip_bounds_split {p m B He ℓ : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hHe : 1 ≤ He) (hℓ : 1 ≤ ℓ) :
    ∃ C ≥ (1 : ℝ), ∀ (Hd κ t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State), t₀ ≤ T →
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp₂ m B He Hd κ t₀ T f S →
        ∀ s t a b, t₀ ≤ s → s ≤ t → t ≤ T →
          stripColl ℓ t₀ f s t a b ≤ ENNReal.ofReal (C * (1 + (t - s))) + ENNReal.ofReal C * totalProd f s t ∧
          stripImbalance ℓ t₀ f s t a b ≤
            ENNReal.ofReal C * ((ENNReal.ofReal (1 + (t - s)) * totalProd f s t) ^ (1 / 2 : ℝ) + totalProd f s t) := by
  obtain ⟨C, hC, g, hctx⟩ := ctx_split hp hm hB hHe
  set Γ := (gM g).toReal with hΓ
  have hΓ0 : 0 ≤ Γ := ENNReal.toReal_nonneg
  set M := 2 + 4 * C with hM
  set CA := M * (2 * C ^ 2 + 24 * C * Γ) + 2 * C ^ 2 + 16 * C * Γ with hCA
  set C₁ := CA + (4 * C * Γ + 4 * Γ ^ 2 * ℓ) with hC₁
  have hC0 : 0 ≤ C := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hM1 : 6 ≤ M := by linarith
  have hG0 : 0 ≤ 4 * C * Γ + 4 * Γ ^ 2 * ℓ := by positivity
  have hCA1 : 1 ≤ CA := by
    have h1 : 0 ≤ M * (2 * C ^ 2 + 24 * C * Γ) := by positivity
    have h2 : 0 ≤ 16 * C * Γ := by positivity
    nlinarith
  have hC₁1 : 1 ≤ C₁ := by linarith
  have hsq := Real.sqrt_nonneg C₁
  have hM2 : 6 * M ≤ M ^ 2 := by nlinarith
  refine ⟨C₁ + 2 * Real.sqrt C₁ + 4 * M ^ 2, by nlinarith, fun Hd κ t₀ T f f₀ S hT hsol hent s t a b hs hst htT => ?_⟩
  obtain ⟨H', c⟩ := hctx Hd κ t₀ T f f₀ S hT hsol hent
  have hδ : 0 ≤ t - s := by linarith
  have hmem : ∀ r ∈ Icc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1, hr.2.trans htT⟩
  have hDf : totalProd f s t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hent.prod s t hs hst htT)
  have hglob := global_split c hs hst htT
  set D := (totalProd f s t).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDe : totalProd f s t = ENNReal.ofReal D := (ENNReal.ofReal_toReal hDf).symm
  have hN : stripColl ℓ t₀ f s t a b ≤ ENNReal.ofReal (C₁ * (1 + (t - s)) + 4 * M ^ 2 * D) := by
    rw [stripColl_eq]
    refine (overStrip_split c hℓ hs hst htT a b (Ψ := fun q => collN (pos g (sl f q)))
      (meas_collN (meas_pos c.hg c.slices')) (fun q hq => collN_le c.hg (c.slice_meas q.1 q.2) c.hg0
        (fun v => c.sol.nonneg q.1 (hmem q.1 hq) _))).trans ?_
    refine (add_le_add hglob le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hC₁]; nlinarith
  constructor
  · refine hN.trans ?_
    rw [hDe, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    · exact mul_le_mul_of_nonneg_right (by linarith) hD0
  have hI : ∀ lam > (0 : ℝ), stripImbalance ℓ t₀ f s t a b ≤
      ENNReal.ofReal (lam / 2 * (C₁ * (1 + (t - s)) + 4 * M ^ 2 * D) + 2 / lam * D) := by
    intro lam hlam
    rw [stripImbalance_eq]
    refine (overStrip_lin ℓ t₀ s t a b (Ψ₁ := fun q => collN (sl f q)) (Ψ₂ := fun q => entProd (sl f q))
      (α := ENNReal.ofReal (lam / 2)) (β := ENNReal.ofReal (2 / lam)) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (meas_collN c.slices') (fun q hq => imb_le (c.slice_meas q.1 q.2)
        (fun v => c.sol.nonneg q.1 (hmem q.1 hq) _) hlam)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := lam / 2) (by positivity),
      ENNReal.ofReal_mul (p := 2 / lam) (by positivity), ← hDe]
    have h1 := (overStrip_le ℓ t₀ s t a b (meas_entProd c.slices')).trans (c.entProd_slab s t).le
    exact add_le_add (mul_le_mul_right hN _) (mul_le_mul_right h1 _)
  have hIf : stripImbalance ℓ t₀ f s t a b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hI 1 one_pos)
  have hopt := opt (S := (stripImbalance ℓ t₀ f s t a b).toReal) (N := C₁ * (1 + (t - s)) + 4 * M ^ 2 * D) (D := D)
    (by positivity) hD0 (fun lam hlam => ENNReal.toReal_le_of_le_ofReal (by positivity) (hI lam hlam))
  rw [hDe, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) hD0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_toReal hIf]
  refine ENNReal.ofReal_le_ofReal (hopt.trans ?_)
  have h1 := Real.sqrt_nonneg ((1 + (t - s)) * D)
  have h2 : Real.sqrt ((C₁ * (1 + (t - s)) + 4 * M ^ 2 * D) * D) ≤
      Real.sqrt C₁ * Real.sqrt ((1 + (t - s)) * D) + 2 * M * D := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : Real.sqrt (C₁ * ((1 + (t - s)) * D)) ^ 2 = C₁ * ((1 + (t - s)) * D) := Real.sq_sqrt (by positivity)
    have h4 : 0 ≤ Real.sqrt (C₁ * ((1 + (t - s)) * D)) * (2 * M * D) := by positivity
    nlinarith
  have h5 : 0 ≤ (C₁ + 4 * M ^ 2) * Real.sqrt ((1 + (t - s)) * D) := by positivity
  have h6 : 0 ≤ (C₁ + 2 * Real.sqrt C₁) * D := by positivity
  have h7 : 4 * M * D ≤ 4 * M ^ 2 * D := mul_le_mul_of_nonneg_right (by nlinarith) hD0
  nlinarith

/-! ### The gas with bounded velocities -/

/-- `k` for `|v| ≤ R`, and zero for larger velocities. -/
private noncomputable def cut (R : ℝ) (k : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ := if ‖z.2‖ ≤ R then k r z else 0

private theorem cut_measurable (R : ℝ) {k : ℝ → Phase → ℝ} (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (cut R k)) :=
  Measurable.ite (measurableSet_le (by fun_prop : Measurable fun q : ℝ × Phase => ‖q.2.2‖) measurable_const) hk
    measurable_const

/-- The source `Q(f, f)`. -/
private noncomputable def src (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) : ℝ := Q (fun u => f r (z.1, u)) z.2

private theorem cut_mild {p t₀ T R : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hsol : IsSolution 1 p t₀ (Icc t₀ T) f f₀) :
    ∀ᵐ z : Phase ∂volume, ∀ t ∈ Icc t₀ T,
      IntervalIntegrable (fun s => cut R (src f) s (z.1 + (s - t₀) * z.2 0, z.2)) volume t₀ t ∧
      cut R f t (z.1 + (t - t₀) * z.2 0, z.2) =
        cut R f t₀ z + ∫ s in t₀..t, cut R (src f) s (z.1 + (s - t₀) * z.2 0, z.2) := by
  filter_upwards [hsol.mild] with z hz t ht
  by_cases h : ‖z.2‖ ≤ R
  · simp only [cut, h, ite_true]
    refine ⟨(hz t ht).1, ?_⟩
    rw [(hz t ht).2, inv_one, one_mul]; rfl
  · simp only [cut, h, ite_false, intervalIntegral.integral_zero, add_zero]
    exact ⟨intervalIntegrable_const, trivial⟩

/-- The mean speed of the gas with bounded velocities relative to the path. -/
private theorem mean_lower {ℓ C R κ : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) (hκ : κ ∈ Ioo (0 : ℝ) 1) {k : Phase → ℝ}
    (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z) (x b : ℝ)
    (h₁ : ENNReal.ofReal C⁻¹ ≤ ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (k z))
    (h₂ : (∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ {v : Vec3 | R < ‖v‖ ∨ |v 0 - b| < κ}, ENNReal.ofReal (k z)) ≤
      ENNReal.ofReal (C⁻¹ / 2)) :
    ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R) * (C⁻¹ / 2)) ≤
      ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3), ENNReal.ofReal (|z.2 0 - b| * if ‖z.2‖ ≤ R then k z else 0) := by
  have hκ0 := hκ.1
  have hCi : 0 < C⁻¹ := by positivity
  set bad : Set Vec3 := {v : Vec3 | R < ‖v‖ ∨ |v 0 - b| < κ} with hbad
  set good : Set Vec3 := {v : Vec3 | ‖v‖ ≤ R ∧ κ ≤ |v 0 - b|} with hgood
  have hgm : MeasurableSet good :=
    (measurableSet_le (by fun_prop : Measurable fun v : Vec3 => ‖v‖) measurable_const).inter
      (measurableSet_le measurable_const (by fun_prop : Measurable fun v : Vec3 => |v 0 - b|))
  have hun : Icc x (x + 2 * ℓ) ×ˢ (univ : Set Vec3) ⊆ Icc x (x + 2 * ℓ) ×ˢ good ∪ Icc x (x + 2 * ℓ) ×ˢ bad := by
    rintro ⟨y, v⟩ ⟨hy, -⟩
    by_cases h : v ∈ bad
    · exact Or.inr ⟨hy, h⟩
    · refine Or.inl ⟨hy, ?_⟩
      simp only [hbad, mem_ofPred_eq, not_or, not_lt] at h
      exact h
  have h3 : ENNReal.ofReal (C⁻¹ / 2) ≤ ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (k z) := by
    have h4 : ENNReal.ofReal (C⁻¹ / 2) + ENNReal.ofReal (C⁻¹ / 2) ≤
        (∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (k z)) + ENNReal.ofReal (C⁻¹ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact (h₁.trans (lintegral_mono_set hun)).trans ((lintegral_union_le _ _ _).trans (add_le_add le_rfl h₂))
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h4
  have hsp : ∀ v ∈ good, κ * (1 + |b|) / (1 + 2 * R) ≤ |v 0 - b| := by
    rintro v ⟨hv1, hv2⟩
    have hv0 : |v 0| ≤ R := le_trans (by simpa using PiLp.norm_apply_le v 0) hv1
    rw [div_le_iff₀ (by linarith)]
    by_cases hb : |b| ≤ 2 * R
    · exact mul_le_mul hv2 (by linarith) (by positivity) (abs_nonneg _)
    · push Not at hb
      have h5 : |b| / 2 ≤ |v 0 - b| := by
        have h6 : |b| ≤ |v 0 - b| + |v 0| := by
          have h7 := abs_sub_abs_le_abs_sub b (v 0)
          rw [abs_sub_comm] at h7; linarith
        linarith
      have h8 : κ * (1 + |b|) ≤ 1 * (1 + |b|) := mul_le_mul_of_nonneg_right hκ.2.le (by positivity)
      have h9 : |b| / 2 * (1 + 2 * R) ≤ |v 0 - b| * (1 + 2 * R) := mul_le_mul_of_nonneg_right h5 (by linarith)
      nlinarith [abs_nonneg b]
  calc ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R) * (C⁻¹ / 2)) =
        ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R)) * ENNReal.ofReal (C⁻¹ / 2) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R)) * ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (k z) := by
        gcongr
    _ = ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (κ * (1 + |b|) / (1 + 2 * R) * k z) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ z in Icc x (x + 2 * ℓ) ×ˢ good, ENNReal.ofReal (|z.2 0 - b| * if ‖z.2‖ ≤ R then k z else 0) := by
        refine lintegral_mono_ae ((ae_restrict_mem (measurableSet_Icc.prod hgm)).mono fun z hz => ?_)
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ite_eq_left hz.2.1]
        exact mul_le_mul_of_nonneg_right (hsp z.2 hz.2) (hk0 z)
    _ ≤ _ := lintegral_mono_set (prod_mono le_rfl (subset_univ _))

private theorem cut_abs_le (R : ℝ) (f : ℝ → Phase → ℝ) (r x : ℝ) (v : Vec3) :
    |cut R (src f) r (x, v)| ≤ |Q (fun u => f r (x, u)) v| := by
  unfold cut
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

private theorem src_measurable {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (src f)) := meas_Q hf

private theorem slice_abs_measurable {k : ℝ → Phase → ℝ} (hk : Measurable (Function.uncurry k)) (r : ℝ) :
    Measurable fun z : Phase => ENNReal.ofReal |k r z| := by
  have h1 : Measurable (k r) := hk.comp measurable_prodMk_left
  fun_prop

private theorem cut_src_measurable (R : ℝ) {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (r : ℝ) :
    Measurable fun z : Phase => ENNReal.ofReal |cut R (src f) r z| :=
  slice_abs_measurable (k := cut R (src f)) (cut_measurable R (src_measurable hf)) r

private theorem lintegral_strip_prod (I : Set ℝ) {h : Phase → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z in I ×ˢ (univ : Set Vec3), h z = ∫⁻ x in I, ∫⁻ v : Vec3, h (x, v) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hh.aemeasurable]

private theorem src_slice {p t₀ T W R : ℝ} (hp : 6 < p) (hW0 : 0 ≤ W) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hsol : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {r : ℝ} (hr : r ∈ Icc t₀ T) (hW : phaseNorm p (f r) ≤ ENNReal.ofReal W)
    (I : Set ℝ) :
    ∫⁻ z in I ×ˢ (univ : Set Vec3), ENNReal.ofReal |cut R (src f) r z| ≤ ∫⁻ x in I, imb (fun v => f r (x, v)) := by
  rw [lintegral_strip_prod I (cut_src_measurable R hsol.meas r)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_slice hW)] with x hx
  have hfx : Measurable fun v : Vec3 => f r (x, v) :=
    hsol.meas.comp (by fun_prop : Measurable fun v : Vec3 => ((r, (x, v)) : ℝ × Phase))
  have h1 := abs_Q_le hp hfx (fun v => hsol.nonneg r hr _) hW0 hx
  exact lintegral_mono_ae (h1.mono fun v hv => (ENNReal.ofReal_le_ofReal (cut_abs_le R f r x v)).trans hv)

/-- The source in the strip is at most the imbalance of the collisions. -/
private theorem src_strip {p t₀ T ℓ R : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hsol : IsSolution 1 p t₀ (Icc t₀ T) f f₀) {s t : ℝ} (hs : t₀ ≤ s) (htT : t ≤ T) (a b : ℝ) :
    ∫⁻ r in Icc s t, ∫⁻ z in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal |cut R (src f) r z| ≤ stripImbalance ℓ t₀ f s t a b := by
  obtain ⟨W, hW⟩ := hsol.bounded T ⟨hT, le_rfl⟩
  have h1 : stripImbalance ℓ t₀ f s t a b = ∫⁻ r in Icc s t,
      ∫⁻ x in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ), imb (fun v => f r (x, v)) := rfl
  rw [h1]
  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
  have hr' : r ∈ Icc t₀ T := ⟨hs.trans hr.1, hr.2.trans htT⟩
  exact src_slice hp (le_max_right W 0) hsol hr' ((hW r hr').trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _

/-! ### The collision frequency along the free paths -/

/-- `∫ ⟨w⟩ f dw` at `(t, x)`. -/
private noncomputable def angMass (f : ℝ → Phase → ℝ) (r x : ℝ) : ℝ≥0∞ := ∫⁻ w : Vec3, ENNReal.ofReal (ang w * f r (x, w))

private theorem angMass_measurable {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun q : ℝ × ℝ => angMass f q.1 q.2 := by
  have hang : Measurable ang := measurable_ang
  have h1 : Measurable fun q : (ℝ × ℝ) × Vec3 => f q.1.1 (q.1.2, q.2) :=
    hf.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × Vec3 => ((q.1.1, (q.1.2, q.2)) : ℝ × Phase))
  have h2 : Measurable fun q : (ℝ × ℝ) × Vec3 => ENNReal.ofReal (ang q.2 * f q.1.1 (q.1.2, q.2)) := by fun_prop
  exact h2.lintegral_prod_right' (ν := (volume : Measure Vec3))

/-- Along almost every free path the density of the gas is bounded for almost every time. -/
private theorem angMass_path {p t₀ T : ℝ} (hp : 6 < p) (hT : t₀ ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hsol : IsSolution 1 p t₀ (Icc t₀ T) f f₀) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ᵐ z : Phase ∂volume, ∀ᵐ r ∂(volume.restrict (Icc t₀ T)),
      angMass f r (z.1 + (r - t₀) * z.2 0) ≤ ENNReal.ofReal N := by
  obtain ⟨W, hW⟩ := hsol.bounded T ⟨hT, le_rfl⟩
  set I : ℝ≥0∞ := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 1))) with hI
  have hIf : I ≠ ⊤ := (lintegral_ang_rpow_neg_lt_top (by linarith)).ne
  have hW0 : 0 ≤ max W 0 := le_max_right _ _
  refine ⟨max W 0 * I.toReal, mul_nonneg hW0 ENNReal.toReal_nonneg, ?_⟩
  have hN : ENNReal.ofReal (max W 0 * I.toReal) = ENNReal.ofReal (max W 0) * I := by
    rw [ENNReal.ofReal_mul hW0, ENNReal.ofReal_toReal hIf]
  rw [hN]
  have h1 : ∀ᵐ r ∂(volume.restrict (Icc t₀ T)), ∀ᵐ z : Phase ∂volume,
      angMass f r (z.1 + (r - t₀) * z.2 0) ≤ ENNReal.ofReal (max W 0) * I := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_
    have h2 : ∀ᵐ x : ℝ ∂volume, angMass f r x ≤ ENNReal.ofReal (max W 0) * I := by
      filter_upwards [ae_slice (W := max W 0) ((hW r hr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))] with x hx
      exact ang_decay (fun v => hsol.nonneg r hr _) hW0 hx
    have h3 : ∀ᵐ z : Phase ∂volume, angMass f r z.1 ≤ ENNReal.ofReal (max W 0) * I :=
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure Vec3))).ae h2
    exact (FluxTools.shift_mp (r - t₀)).quasiMeasurePreserving.ae h3
  refine (Measure.ae_ae_comm ?_).mp h1
  have h4 : Measurable fun q : ℝ × Phase => angMass f q.1 (q.2.1 + (q.1 - t₀) * q.2.2 0) :=
    (angMass_measurable hsol.meas).comp (by fun_prop :
      Measurable fun q : ℝ × Phase => (q.1, q.2.1 + (q.1 - t₀) * q.2.2 0))
  exact measurableSet_le h4 measurable_const

/-- The integral of the collision frequency is the one in the extended sense. -/
private theorem nu_integral {t₀ T N : ℝ} {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f))
    (hf0 : ∀ r ∈ Icc t₀ T, ∀ z, 0 ≤ f r z) {z : Phase}
    (hz : ∀ᵐ r ∂(volume.restrict (Icc t₀ T)), angMass f r (z.1 + (r - t₀) * z.2 0) ≤ ENNReal.ofReal N)
    {s t : ℝ} (hs : t₀ ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    0 ≤ ∫ q in s..t, nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2 ∧
    ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) =
      ENNReal.ofReal (∫ q in s..t, nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2) := by
  set ν : ℝ → ℝ := fun q => nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2 with hν
  have hm0 : Measurable fun q : ℝ × Vec3 => ‖z.2 - q.2‖ * f q.1 (z.1 + (q.1 - t₀) * z.2 0, q.2) :=
    (by fun_prop : Measurable fun q : ℝ × Vec3 => ‖z.2 - q.2‖).mul (hf.comp (by fun_prop :
      Measurable fun q : ℝ × Vec3 => ((q.1, (z.1 + (q.1 - t₀) * z.2 0, q.2)) : ℝ × Phase)))
  have hνm : Measurable ν := hm0.stronglyMeasurable.integral_prod_right'.measurable
  have hsub : Icc s t ⊆ Icc t₀ T := Icc_subset_Icc hs htT
  have hB : 0 ≤ 2 * ang z.2 := by have := ang_pos z.2; positivity
  have hae : ∀ᵐ r ∂(volume.restrict (Icc s t)), 0 ≤ ν r ∧ ν r ≤ 2 * ang z.2 * max N 0 ∧
      ∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) = ENNReal.ofReal (ν r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_mono (Measure.restrict_mono hsub le_rfl) hz] with r hr hrz
    have hr0 := hf0 r (hsub hr)
    have hms : Measurable fun w : Vec3 => ‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w) :=
      (by fun_prop : Measurable fun w : Vec3 => ‖z.2 - w‖).mul (hf.comp (by fun_prop :
        Measurable fun w : Vec3 => ((r, (z.1 + (r - t₀) * z.2 0, w)) : ℝ × Phase)))
    have h0 : ∀ w : Vec3, 0 ≤ ‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w) := fun w => mul_nonneg (norm_nonneg _) (hr0 _)
    have h1 : ∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) ≤
        ENNReal.ofReal (2 * ang z.2 * max N 0) := by
      calc _ ≤ ∫⁻ w : Vec3, ENNReal.ofReal (2 * ang z.2) * ENNReal.ofReal (ang w * f r (z.1 + (r - t₀) * z.2 0, w)) := by
            refine lintegral_mono fun w => ?_
            rw [← ENNReal.ofReal_mul hB]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (norm_sub_le_two_ang_mul z.2 w) (hr0 _)
        _ = ENNReal.ofReal (2 * ang z.2) * angMass f r (z.1 + (r - t₀) * z.2 0) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 * ang z.2) * ENNReal.ofReal (max N 0) := by
            gcongr
            exact hrz.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        _ = _ := (ENNReal.ofReal_mul hB).symm
    have h2 : ν r = (∫⁻ w : Vec3, ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w))).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hms.aestronglyMeasurable
    refine ⟨h2 ▸ ENNReal.toReal_nonneg, ?_, ?_⟩
    · rw [h2]; exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hB (le_max_right _ _)) h1
    · rw [h2, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)]
  have hint : Integrable ν (volume.restrict (Icc s t)) := by
    have hc : Integrable (fun _ : ℝ => 2 * ang z.2 * max N 0) (volume.restrict (Icc s t)) :=
      integrableOn_const (measure_Icc_lt_top.ne)
    refine hc.mono' hνm.aestronglyMeasurable (hae.mono fun r hr => ?_)
    rw [Real.norm_of_nonneg hr.1]; exact hr.2.1
  have heq : ∫ q in s..t, ν q = ∫ q in Icc s t, ν q := by
    rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc]
  rw [heq]
  refine ⟨integral_nonneg_of_ae (hae.mono fun r hr => hr.1), ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun r hr => hr.1)]
  exact lintegral_congr_ae (hae.mono fun r hr => hr.2.2)

/-- The relative speed is at least a part of its first component. -/
private theorem speed_lower {R c₁ : ℝ} (hR : 1 ≤ R) (hc : 0 < c₁) (v : Vec3) :
    ∃ k : ℝ, 0 < k ∧ (∀ w : Vec3, ‖w‖ ≤ R → k * |w 0 - v 0| ≤ ‖v - w‖) ∧
      c₁ / (8 * (1 + 2 * R)) * ang v ≤ k * (c₁ / 2 * (1 + |v 0|)) := by
  have hang : ang v ≤ 1 + ‖v‖ := by
    have h1 := ang_sq v
    have h2 := ang_pos v
    have h3 := norm_nonneg v
    nlinarith
  have hcomp : ∀ w : Vec3, |w 0 - v 0| ≤ ‖v - w‖ := by
    intro w
    rw [norm_sub_rev, ← PiLp.sub_apply]
    simpa using PiLp.norm_apply_le (w - v) 0
  have hR' : 0 < 1 + 2 * R := by linarith
  by_cases hv : ‖v‖ ≤ 2 * R
  · refine ⟨1, one_pos, fun w _ => by rw [one_mul]; exact hcomp w, ?_⟩
    have h1 : c₁ / (8 * (1 + 2 * R)) * ang v ≤ c₁ / (8 * (1 + 2 * R)) * (1 + 2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : c₁ / (8 * (1 + 2 * R)) * (1 + 2 * R) = c₁ / 8 := by field_simp
    have h3 := mul_nonneg hc.le (abs_nonneg (v 0))
    rw [h2] at h1
    linarith
  · push Not at hv
    have hv0 : 0 < ‖v‖ := by linarith
    have hd : 0 < |v 0| + R := by have := abs_nonneg (v 0); linarith
    refine ⟨‖v‖ / (2 * (|v 0| + R)), by positivity, fun w hw => ?_, ?_⟩
    · have h1 : |w 0 - v 0| ≤ |v 0| + R := by
        have h2 : |w 0| ≤ R := le_trans (by simpa using PiLp.norm_apply_le w 0) hw
        have h3 := abs_sub (w 0) (v 0)
        linarith
      have h4 : ‖v‖ / (2 * (|v 0| + R)) * |w 0 - v 0| ≤ ‖v‖ / (2 * (|v 0| + R)) * (|v 0| + R) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h5 : ‖v‖ / (2 * (|v 0| + R)) * (|v 0| + R) = ‖v‖ / 2 := by field_simp
      have h6 := norm_sub_norm_le v w
      linarith
    · have h1 : c₁ / (8 * (1 + 2 * R)) * ang v ≤ c₁ / (8 * (1 + 2 * R)) * (2 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine h1.trans ?_
      have h2 : c₁ / (8 * (1 + 2 * R)) * (2 * ‖v‖) = c₁ * ‖v‖ / 4 * (1 / (1 + 2 * R)) := by field_simp; norm_num
      have h3 : ‖v‖ / (2 * (|v 0| + R)) * (c₁ / 2 * (1 + |v 0|)) = c₁ * ‖v‖ / 4 * ((1 + |v 0|) / (|v 0| + R)) := by
        field_simp; norm_num
      rw [h2, h3]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ hR' hd]
      have h4 := mul_nonneg (abs_nonneg (v 0)) (by linarith : 0 ≤ R)
      nlinarith

/-- The choice of the constants. -/
private theorem choice {c₁ C Cs H₁ κ Δ : ℝ} (hc : 0 < c₁) (hC : 1 ≤ C) (hCs : 1 ≤ Cs) (hH : 1 ≤ H₁)
    (hκ0 : 0 < κ) (hκ : κ ≤ c₁ ^ 2 / (16 * Cs ^ 2) / 4) (hΔ : 1 + 4 * H₁ / (c₁ ^ 2 / (16 * Cs ^ 2)) + 8 * C / c₁ ≤ Δ) :
    2 * C + Cs * Real.sqrt ((1 + Δ) * (H₁ + κ * Δ)) ≤ c₁ / 2 * Δ := by
  set μ := c₁ ^ 2 / (16 * Cs ^ 2) with hμ
  have hμ0 : 0 < μ := by positivity
  have h1 : 0 < 4 * H₁ / μ := by positivity
  have h2 : 0 < 8 * C / c₁ := by positivity
  have hΔ1 : 1 ≤ Δ := by linarith
  have h3 : H₁ ≤ μ / 4 * Δ := by
    have h4 : 4 * H₁ / μ ≤ Δ := by linarith
    rw [div_le_iff₀ hμ0] at h4; linarith
  have h5 : 2 * C ≤ c₁ / 4 * Δ := by
    have h6 : 8 * C / c₁ ≤ Δ := by linarith
    rw [div_le_iff₀ hc] at h6; linarith
  have h7 : κ * Δ ≤ μ / 4 * Δ := mul_le_mul_of_nonneg_right hκ (by linarith)
  have h8 : (1 + Δ) * (H₁ + κ * Δ) ≤ (c₁ * Δ / (4 * Cs)) ^ 2 := by
    have h9 : (c₁ * Δ / (4 * Cs)) ^ 2 = (2 * Δ) * (μ / 2 * Δ) := by rw [hμ]; field_simp; norm_num
    rw [h9]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h10 : Real.sqrt ((1 + Δ) * (H₁ + κ * Δ)) ≤ c₁ * Δ / (4 * Cs) :=
    (Real.sqrt_le_sqrt h8).trans (Real.sqrt_sq (by positivity)).le
  have h11 : Cs * Real.sqrt ((1 + Δ) * (H₁ + κ * Δ)) ≤ Cs * (c₁ * Δ / (4 * Cs)) :=
    mul_le_mul_of_nonneg_left h10 (by linarith)
  have h12 : Cs * (c₁ * Δ / (4 * Cs)) = c₁ / 4 * Δ := by field_simp
  linarith

/-- The choice of the constants with an additional term. -/
private theorem choice_split {c₁ C Cs Hd κ Δ : ℝ} (hc : 0 < c₁) (hC : 1 ≤ C) (hCs : 1 ≤ Cs) (hH : 1 ≤ Hd)
    (hκ0 : 0 < κ) (hκ : κ ≤ (c₁ / 2) ^ 2 / (16 * Cs ^ 2) / 4) (hκ' : κ ≤ c₁ / (8 * Cs))
    (hΔ : 1 + 4 * Hd / ((c₁ / 2) ^ 2 / (16 * Cs ^ 2)) + 8 * C / (c₁ / 2) + 8 * Cs * Hd / c₁ ≤ Δ) :
    2 * C + Cs * (Real.sqrt ((1 + Δ) * (Hd + κ * Δ)) + (Hd + κ * Δ)) ≤ c₁ / 2 * Δ := by
  have h0 : 0 < 8 * Cs * Hd / c₁ := by positivity
  have h1 := choice (c₁ := c₁ / 2) (half_pos hc) hC hCs hH hκ0 hκ (by linarith : _ ≤ Δ)
  have h2 : 0 < 4 * Hd / ((c₁ / 2) ^ 2 / (16 * Cs ^ 2)) := by positivity
  have h3 : 0 < 8 * C / (c₁ / 2) := by positivity
  have hΔ0 : 0 ≤ Δ := by linarith
  have h4 : 8 * Cs * Hd ≤ Δ * c₁ := by
    have : 8 * Cs * Hd / c₁ ≤ Δ := by linarith
    rwa [div_le_iff₀ hc] at this
  have h5 : Cs * (κ * Δ) ≤ c₁ / 8 * Δ := by
    have h6 : Cs * κ ≤ c₁ / 8 := by
      have h7 := mul_le_mul_of_nonneg_left hκ' (by linarith : 0 ≤ Cs)
      have h8 : Cs * (c₁ / (8 * Cs)) = c₁ / 8 := by field_simp
      linarith
    calc Cs * (κ * Δ) = Cs * κ * Δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 hΔ0
  nlinarith

/-- The collision frequency along the free paths, in place of `loss_along_paths` of Part I. The numbers `κ` and `c₃` depend on `He`, and
only then `T₁` depends on `Hd`. -/
theorem loss_along_split {p m B He : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hHe : 1 ≤ He) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∃ c₃ ∈ Ioo (0 : ℝ) 1, ∀ Hd ≥ (1 : ℝ), ∃ T₁ ≥ (1 : ℝ),
      ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State), t₀ ≤ T →
        IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp₂ m B He Hd κ t₀ T f S →
          ∀ᵐ z : Phase ∂volume, ∀ s t, t₀ ≤ s → s + T₁ ≤ t → t ≤ T →
            c₃ * ang z.2 * (t - s) ≤ ∫ q in s..t, nu (fun w => f q (z.1 + (q - t₀) * z.2 0, w)) z.2 := by
  obtain ⟨ℓ, hℓ, C, hC, hgas⟩ := gas_in_interval hm hB hHe
  have hCi : 0 < C⁻¹ := by positivity
  obtain ⟨R, hR, κs, hκs, hsmall⟩ := small_masses hm hB hHe hℓ (C⁻¹ / 2) (by positivity)
  obtain ⟨Cs, hCs, hstrip⟩ := strip_bounds_split hp hm hB hHe hℓ
  have hκs0 := hκs.1
  have hℓ0 : 0 < ℓ := by linarith
  have hC0 : 0 < C := by linarith
  have hR' : 0 < 1 + 2 * R := by linarith
  set c₁ := κs / (4 * ℓ * C * (1 + 2 * R)) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁1 : c₁ < 1 := by
    rw [hc₁, div_lt_one (by positivity)]
    have h1 : 1 ≤ ℓ * C := by nlinarith
    have h2 : 1 ≤ ℓ * C * (1 + 2 * R) := by nlinarith
    linarith [hκs.2]
  set μ := (c₁ / 2) ^ 2 / (16 * Cs ^ 2) with hμ
  have hμ0 : 0 < μ := by positivity
  set κ := min (1 / 2) (min (μ / 4) (c₁ / (8 * Cs))) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hκ1 : κ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨κ, ⟨hκ0, hκ1⟩, c₁ / (8 * (1 + 2 * R)), ⟨by positivity, ?_⟩,
    fun Hd hHd => ⟨1 + 4 * Hd / μ + 8 * C / (c₁ / 2) + 8 * Cs * Hd / c₁, ?_, ?_⟩⟩
  · rw [div_lt_one (by positivity)]; linarith
  · have h1 : 0 ≤ 4 * Hd / μ := by positivity
    have h2 : 0 ≤ 8 * C / (c₁ / 2) := by positivity
    have h3 : 0 ≤ 8 * Cs * Hd / c₁ := by positivity
    linarith
  intro t₀ T f f₀ S hT hsol hent
  obtain ⟨N, -, hN⟩ := angMass_path hp hT hsol
  filter_upwards [hN] with z hz s t hs hst₁ htT
  have hT₁ : 0 < 1 + 4 * Hd / μ + 8 * C / (c₁ / 2) + 8 * Cs * Hd / c₁ := by positivity
  have hst : s ≤ t := by linarith
  have hδ : 0 ≤ t - s := by linarith
  set b := z.2 0 with hb
  set a := z.1 with ha
  have hgr : ∀ r ∈ Icc t₀ T, _ := fun r hr => hgas (f r) (S r) (hsol.meas.comp measurable_prodMk_left) (hsol.nonneg r hr)
    (hent.meas.comp measurable_prodMk_left) (hent.box r hr) (hent.ent r hr)
  have hsr : ∀ r ∈ Icc t₀ T, _ := fun r hr => hsmall (f r) (S r) (hsol.meas.comp measurable_prodMk_left)
    (hsol.nonneg r hr) (hent.meas.comp measurable_prodMk_left) (hent.box r hr) (hent.ent r hr)
  have hmem : ∀ r ∈ Icc s t, r ∈ Icc t₀ T := fun r hr => ⟨hs.trans hr.1, hr.2.trans htT⟩
  -- the flux through the path
  have hflux := (FluxTools.flux_every_path (L := 2 * ℓ) (by positivity) (cut_measurable R hsol.meas)
    (cut_measurable R (src_measurable hsol.meas)) (fun r hr y => by
      unfold cut; split_ifs
      · exact hsol.nonneg r hr y
      · exact le_rfl) (cut_mild hsol) b a s t hs hst htT).2
  set flux := ∫⁻ r in Icc s t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - b| * cut R f r (a + b * (r - t₀), w)) with hfl
  -- the mean flux
  have hmean : ENNReal.ofReal (c₁ * (1 + |b|) * (t - s)) ≤ ENNReal.ofReal (1 / (2 * ℓ)) *
      ∫⁻ r in Icc s t, ∫⁻ y in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ) ×ˢ (univ : Set Vec3),
        ENNReal.ofReal (|y.2 0 - b| * cut R f r y) := by
    have h1 : ∫⁻ _ in Icc s t, ENNReal.ofReal (κs * (1 + |b|) / (1 + 2 * R) * (C⁻¹ / 2)) ≤
        ∫⁻ r in Icc s t, ∫⁻ y in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal (|y.2 0 - b| * cut R f r y) := by
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
      have hr' := hmem r hr
      exact mean_lower hC hR hκs (hsol.meas.comp measurable_prodMk_left) (hsol.nonneg r hr') _ b ((hgr r hr').2.1 _)
        ((hsr r hr').1 _ b)
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hc₁]; field_simp; norm_num
  -- the errors
  have hmass : ∀ r ∈ Icc s t, ∫⁻ y in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (cut R f r y) ≤ ENNReal.ofReal C := by
    intro r hr
    refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_).trans ((hgr r (hmem r hr)).1 _)
    have h1 := one_le_ang y.2
    have h2 := hsol.nonneg r (hmem r hr) y
    have h3 : 1 ≤ ang y.2 ^ 2 := one_le_pow₀ h1
    unfold cut
    split_ifs
    · nlinarith
    · positivity
  have hsrc : ∫⁻ r in Icc s t, ∫⁻ y in Icc (a + b * (r - t₀)) (a + b * (r - t₀) + 2 * ℓ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal |cut R (src f) r y| ≤ ENNReal.ofReal (Cs * (Real.sqrt ((1 + (t - s)) * (Hd + κ * (t - s))) + (Hd + κ * (t - s)))) := by
    refine (src_strip hp hT hsol hs htT a b).trans
      ((hstrip Hd κ t₀ T f f₀ S hT hsol hent s t a b hs hst htT).2.trans ?_)
    have hP := hent.prod s t hs hst htT
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ENNReal.ofReal_mul (by linarith)]
    gcongr
  have hchoice := choice_split (Δ := t - s) hc₁0 hC hCs hHd hκ0 ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (by rw [← hμ]; linarith)
  have hlow : ENNReal.ofReal (c₁ / 2 * (1 + |b|) * (t - s)) ≤ flux := by
    have h1 : ENNReal.ofReal (c₁ / 2 * (1 + |b|) * (t - s)) + ENNReal.ofReal (c₁ / 2 * (1 + |b|) * (t - s)) ≤
        flux + ENNReal.ofReal (c₁ / 2 * (1 + |b|) * (t - s)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      have h2 : c₁ / 2 * (1 + |b|) * (t - s) + c₁ / 2 * (1 + |b|) * (t - s) = c₁ * (1 + |b|) * (t - s) := by ring
      rw [h2]
      refine hmean.trans (hflux.trans (add_le_add le_rfl ?_))
      refine (add_le_add (add_le_add (hmass s ⟨le_rfl, hst⟩) (hmass t ⟨hst, le_rfl⟩)) hsrc).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : 0 ≤ c₁ / 2 * |b| * (t - s) := by positivity
      nlinarith
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h1
  -- the collision frequency
  obtain ⟨k, hk0, hk1, hk2⟩ := speed_lower hR hc₁0 z.2
  obtain ⟨hnu0, hnu⟩ := nu_integral hsol.meas hsol.nonneg hz hs hst htT
  have hfin : ENNReal.ofReal k * flux ≤ ∫⁻ r in Icc s t, ∫⁻ w : Vec3,
      ENNReal.ofReal (‖z.2 - w‖ * f r (z.1 + (r - t₀) * z.2 0, w)) := by
    rw [hfl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun r hr => ?_)
    beta_reduce
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [← ENNReal.ofReal_mul hk0.le, mul_comm b (r - t₀)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hsol.nonneg r (hmem r hr) (z.1 + (r - t₀) * z.2 0, w)
    unfold cut
    split_ifs with h2
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hk1 w h2) h1
    · rw [mul_zero, mul_zero]; exact mul_nonneg (norm_nonneg _) h1
  rw [hnu] at hfin
  refine (ENNReal.ofReal_le_ofReal_iff hnu0).mp (le_trans ?_ hfin)
  calc ENNReal.ofReal (c₁ / (8 * (1 + 2 * R)) * ang z.2 * (t - s)) ≤
        ENNReal.ofReal (k * (c₁ / 2 * (1 + |b|) * (t - s))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hk2 hδ
    _ = ENNReal.ofReal k * ENNReal.ofReal (c₁ / 2 * (1 + |b|) * (t - s)) := ENNReal.ofReal_mul hk0.le
    _ ≤ _ := by gcongr

private lemma norm_initial {p t₀ T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) :
    phaseNorm p (f t₀) = phaseNorm p f₀ := by
  unfold phaseNorm
  apply essSup_congr_ae
  filter_upwards [hf.init] with z hz
  simp only [hz]

private lemma norm_growth_iterate {U : ℝ → ℝ≥0∞} {t₀ T d C : ℝ}
    (hd : 0 < d) (hC : 0 ≤ C)
    (hg : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → t ≤ s + d →
      U t ≤ ENNReal.ofReal C * U s) (N : ℕ) :
    ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → t ≤ s + (N : ℝ) * d →
      U t ≤ ENNReal.ofReal (C ^ N) * U s := by
  induction N with
  | zero =>
    intro s t _ hst _ h
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    rw [le_antisymm h hst, pow_zero, ENNReal.ofReal_one, one_mul]
  | succ N ih =>
    intro s t hs hst ht h
    rw [Nat.cast_succ] at h
    let r := max s (t - d)
    have hsr : s ≤ r := le_max_left _ _
    have hrt : r ≤ t := max_le hst (sub_le_self _ hd.le)
    have htr : t ≤ r + d := by
      have hr : t - d ≤ r := le_max_right _ _
      linarith only [hr]
    have hnr : r ≤ s + (N : ℝ) * d := by
      apply max_le
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
      · linarith only [h]
    calc
      U t ≤ ENNReal.ofReal C * U r :=
        hg r t (hs.trans hsr) hrt ht htr
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (C ^ N) * U s) :=
        mul_le_mul_of_nonneg_left (ih s r hs hsr (hrt.trans ht) hnr) bot_le
      _ = ENNReal.ofReal (C ^ (N + 1)) * U s := by
        rw [pow_succ', ENNReal.ofReal_mul hC, mul_assoc]

private lemma norm_window_sup (U : ℝ → ℝ≥0∞) (D : Set ℝ) (W : ℝ)
    (hW : ∀ t ∈ D, U t ≤ ENNReal.ofReal W) :
    ∃ a : ℝ, 0 ≤ a ∧ (∀ t ∈ D, U t ≤ ENNReal.ofReal a) ∧
      ∀ A : ℝ, 0 ≤ A → (∀ t ∈ D, U t ≤ ENNReal.ofReal A) → a ≤ A := by
  let E : Set ℝ := {y | y = 0 ∨ ∃ t ∈ D, (U t).toReal = y}
  have hzero : (0 : ℝ) ∈ E := Or.inl rfl
  have hub : ∀ A : ℝ, (∀ t ∈ D, U t ≤ ENNReal.ofReal A) →
      ∀ y ∈ E, y ≤ (ENNReal.ofReal A).toReal := by
    intro A hA y hy
    change y = 0 ∨ ∃ t ∈ D, (U t).toReal = y at hy
    rcases hy with rfl | ⟨t, ht, rfl⟩
    · exact ENNReal.toReal_nonneg
    · exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA t ht)
  have hb : BddAbove E := ⟨(ENNReal.ofReal W).toReal, fun _ hy => hub W hW _ hy⟩
  refine ⟨sSup E, le_csSup hb hzero, ?_, ?_⟩
  · intro t ht
    have hfin : U t ≠ ⊤ :=
      (lt_of_le_of_lt (hW t ht) ENNReal.ofReal_lt_top).ne
    have hmem : (U t).toReal ∈ E := Or.inr ⟨t, ht, rfl⟩
    calc
      U t = ENNReal.ofReal (U t).toReal := (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (sSup E) := ENNReal.ofReal_le_ofReal (le_csSup hb hmem)
  · intro A hA h
    calc
      sSup E ≤ (ENNReal.ofReal A).toReal := csSup_le ⟨0, hzero⟩ (hub A h)
      _ = A := ENNReal.toReal_ofReal hA

private lemma norm_window_cover {t₀ t L : ℝ} (hL : 0 < L) (ht : t₀ ≤ t) :
    ∃ k : ℕ, t₀ + k * L ≤ t ∧ t ≤ t₀ + k * L + L := by
  let k := ⌊(t - t₀) / L⌋₊
  have h₁ : (k : ℝ) * L ≤ t - t₀ :=
    (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hL.le))
  have h₂ : t - t₀ < ((k : ℝ) + 1) * L :=
    (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
  exact ⟨k, by linarith only [h₁], by linarith only [h₂]⟩

private lemma norm_constant_bound {θ C₂ Γ P : ℝ} {b n : ℕ}
    (hΓ : 1 ≤ Γ) (hCΓ : C₂ / (1 - θ) ≤ Γ) (hP : 1 ≤ P) (hb : b ≤ n) :
    Γ ^ (1 + b) * max P (C₂ / (1 - θ)) ≤ Γ ^ (n + 2) * (P + 1) := by
  have hΓ0 : 0 ≤ Γ := zero_le_one.trans hΓ
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hpow : Γ ^ (1 + b) ≤ Γ ^ (n + 1) :=
    pow_le_pow_right₀ hΓ (by omega)
  have hmax : max P (C₂ / (1 - θ)) ≤ Γ * (P + 1) := by
    apply max_le
    · have h : 0 ≤ P + 1 := by linarith
      linarith only [mul_le_mul_of_nonneg_right hΓ h]
    · have h : 1 ≤ P + 1 := by linarith
      linarith only [hCΓ, mul_le_mul_of_nonneg_left h hΓ0]
  calc
    Γ ^ (1 + b) * max P (C₂ / (1 - θ)) ≤ Γ ^ (n + 1) * (Γ * (P + 1)) :=
      mul_le_mul hpow hmax (hP0.trans (le_max_left _ _)) (pow_nonneg hΓ0 _)
    _ = Γ ^ (n + 2) * (P + 1) := by
      rw [← mul_assoc, ← pow_succ]

set_option maxHeartbeats 800000 in
private lemma norm_on_windows (U : ℝ → ℝ≥0∞) (t₀ T L θ C₂ Γ P : ℝ)
    (n : ℕ) (J : Finset ℕ) (hJ : J.card ≤ n)
    (hL : 0 < L) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hC₂ : 0 ≤ C₂)
    (hΓ : 1 ≤ Γ) (hCΓ : C₂ / (1 - θ) ≤ Γ) (hP : 1 ≤ P)
    (hbounded : ∃ W : ℝ, ∀ t ∈ Icc t₀ T, U t ≤ ENNReal.ofReal W)
    (hinit : U t₀ ≤ ENNReal.ofReal P)
    (hg : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → t ≤ s + L →
      ∀ A : ℝ, U s ≤ ENNReal.ofReal A → U t ≤ ENNReal.ofReal (Γ * A))
    (hc : ∀ k : ℕ, k ∉ J → ∀ t : ℝ,
      t₀ + k * L + L ≤ t → t ≤ t₀ + k * L + L + L → t ≤ T →
      ∀ A : ℝ, 0 ≤ A → (∀ s ∈ Icc (t - L) t, U s ≤ ENNReal.ofReal A) →
        U t ≤ ENNReal.ofReal (θ * A + C₂)) :
    ∀ t ∈ Icc t₀ T, U t ≤ ENNReal.ofReal (Γ ^ (n + 2) * (P + 1)) := by
  obtain ⟨W, hW⟩ := hbounded
  let x : ℕ → ℝ := fun k => t₀ + (k : ℝ) * L
  let I : ℕ → Set ℝ := fun k => {t | x k ≤ t ∧ t ≤ x k + L ∧ t ≤ T}
  have hx₀ : x 0 = t₀ := by simp [x]
  have hx (k : ℕ) : t₀ ≤ x k :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
  have hxs (k : ℕ) : x (k + 1) = x k + L := by
    simp only [x, Nat.cast_add, Nat.cast_one]
    ring
  have hw (k : ℕ) := norm_window_sup U (I k) W (by
    intro t ht
    change x k ≤ t ∧ t ≤ x k + L ∧ t ≤ T at ht
    exact hW t ⟨(hx k).trans ht.1, ht.2.2⟩)
  let a : ℕ → ℝ := fun k => (hw k).choose
  have hann (k : ℕ) : 0 ≤ a k := (hw k).choose_spec.1
  have hau (k : ℕ) : ∀ t ∈ I k, U t ≤ ENNReal.ofReal (a k) :=
    (hw k).choose_spec.2.1
  have hal (k : ℕ) (A : ℝ) (hA : 0 ≤ A)
      (h : ∀ t ∈ I k, U t ≤ ENNReal.ofReal A) : a k ≤ A :=
    (hw k).choose_spec.2.2 A hA h
  have hΓ0 : 0 ≤ Γ := zero_le_one.trans hΓ
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hstart : a 0 ≤ Γ * P := by
    refine hal 0 _ (mul_nonneg hΓ0 hP0) ?_
    intro t ht
    change x 0 ≤ t ∧ t ≤ x 0 + L ∧ t ≤ T at ht
    rw [hx₀] at ht
    exact hg t₀ t le_rfl ht.1 ht.2.2 ht.2.1 P hinit
  have hgrow (k : ℕ) : a (k + 1) ≤ Γ * a k := by
    refine hal (k + 1) _ (mul_nonneg hΓ0 (hann k)) ?_
    intro t ht
    change x (k + 1) ≤ t ∧ t ≤ x (k + 1) + L ∧ t ≤ T at ht
    rw [hxs] at ht
    have hs : x k + L ∈ I k := by
      change x k ≤ x k + L ∧ x k + L ≤ x k + L ∧ x k + L ≤ T
      exact ⟨le_add_of_nonneg_right hL.le, le_rfl, ht.1.trans ht.2.2⟩
    exact hg (x k + L) t ((hx k).trans (le_add_of_nonneg_right hL.le))
      ht.1 ht.2.2 ht.2.1 (a k) (hau k _ hs)
  have hgood (k : ℕ) (hk : k ∉ J) :
      a (k + 1) ≤ θ * max (a k) (a (k + 1)) + C₂ := by
    have hm : 0 ≤ max (a k) (a (k + 1)) := (hann k).trans (le_max_left _ _)
    refine hal (k + 1) _ (add_nonneg (mul_nonneg hθ₀.le hm) hC₂) ?_
    intro t ht
    change x (k + 1) ≤ t ∧ t ≤ x (k + 1) + L ∧ t ≤ T at ht
    rw [hxs] at ht
    refine hc k hk t ht.1 ht.2.1 ht.2.2 _ hm ?_
    intro s hs
    rcases hs with ⟨hs₁, hs₂⟩
    by_cases hs : s ≤ x k + L
    · have hmem : s ∈ I k := by
        change x k ≤ s ∧ s ≤ x k + L ∧ s ≤ T
        exact ⟨by linarith only [ht.1, hs₁], hs, hs₂.trans ht.2.2⟩
      exact (hau k s hmem).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · have hmem : s ∈ I (k + 1) := by
        change x (k + 1) ≤ s ∧ s ≤ x (k + 1) + L ∧ s ≤ T
        rw [hxs]
        exact ⟨(lt_of_not_ge hs).le, hs₂.trans ht.2.1, hs₂.trans ht.2.2⟩
      exact (hau (k + 1) s hmem).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  let bad : Finset ℕ := J.image Nat.succ
  have hbadcard : bad.card ≤ n := by
    exact Finset.card_image_le.trans hJ
  have hind : ∀ k : ℕ, a k ≤ Γ ^ (1 + bad.card) * max P (C₂ / (1 - θ)) := by
    refine window_induction_bound a P θ C₂ Γ bad hP0 hθ₀ hθ₁ hC₂ hΓ hstart ?_ ?_
    · intro k hk hkb
      cases k with
      | zero => omega
      | succ k =>
        have hkj : k ∉ J := by
          intro hmem
          apply hkb
          exact Finset.mem_image.mpr ⟨k, hmem, rfl⟩
        simpa only [Nat.succ_sub_one] using hgood k hkj
    · intro k hk _
      cases k with
      | zero => omega
      | succ k =>
        simpa only [Nat.succ_sub_one] using hgrow k
  intro t ht
  obtain ⟨k, hk₁, hk₂⟩ := norm_window_cover hL ht.1
  have hmem : t ∈ I k := ⟨hk₁, hk₂, ht.2⟩
  exact (hau k t hmem).trans (ENNReal.ofReal_le_ofReal
    ((hind k).trans (norm_constant_bound hΓ hCΓ hP hbadcard)))

private lemma norm_prod_mono (f : ℝ → Phase → ℝ) {a b s t : ℝ}
    (has : a ≤ s) (htb : t ≤ b) :
    totalProd f s t ≤ totalProd f a b := by
  unfold totalProd
  exact lintegral_mono_set (Icc_subset_Icc has htb)

set_option maxHeartbeats 800000 in
/-- **Lemma 11.1.** The number `κ₁` depends only on `p`, the box and the bound `He` for the entropy, and `δ`, `T₁`, `Γ` also on `Hd`. The solution
lives on a compact time interval. Since no constant depends on `t₀` and `T`, this contains the case `T = ∞`. -/
theorem norm_bound_split (H : CitedInputs) {p m B He : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) (hHe : 1 ≤ He) :
    ∃ κ ∈ Ioo (0 : ℝ) 1, ∀ Hd ≥ (1 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ T₁ ≥ (1 : ℝ), ∃ Γ ≥ (1 : ℝ),
      ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → ℝ → State), t₀ ≤ T →
        IsSolution 1 p t₀ (Icc t₀ T) f f₀ → EntropyHyp₂ m B He Hd κ t₀ T f S →
          LossBound T₁ (Real.log 8) t₀ T f ∧
          ∀ (n : ℕ) (J : Finset ℕ), J.card ≤ n →
            (∀ k : ℕ, k ∉ J → t₀ + k * T₁ ≤ T →
              totalProd f (t₀ + k * T₁) (min T (t₀ + (k + 2) * T₁)) ≤ ENNReal.ofReal δ) →
            ∀ P : ℝ, 1 ≤ P → phaseNorm p f₀ ≤ ENNReal.ofReal P →
              ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal (Γ ^ (n + 2) * (P + 1)) := by
  obtain ⟨κ, hκ, c₃, hc₃, hsplit⟩ := loss_along_split hp hm hB hHe
  refine ⟨κ, hκ, fun Hd hHd => ?_⟩
  obtain ⟨L, hL, hloss⟩ := hsplit Hd hHd
  have hH : 1 ≤ max He Hd := hHe.trans (le_max_left _ _)
  obtain ⟨d, hd, C, hC, hgrowth⟩ := growth_short H hp hm hB hH
  obtain ⟨η, hη, hcontract⟩ := contraction H hp hm hB hH hc₃.1
  let T₀ := max L (Real.log 8 / c₃)
  have hLT₀ : L ≤ T₀ := le_max_left _ _
  have hT₀ : 1 ≤ T₀ := hL.trans hLT₀
  obtain ⟨T₁, hT₁, δ, hδ, C₂, hC₂, hstep⟩ := hcontract T₀ hT₀
  have hT₁' : 1 ≤ T₁ := hT₀.trans hT₁
  have hTpos : 0 < T₁ := zero_lt_one.trans_le hT₁'
  have hlog : Real.log 8 ≤ c₃ * T₁ := by
    have h : Real.log 8 / c₃ ≤ T₀ := le_max_right _ _
    rw [mul_comm c₃ T₁]
    exact (div_le_iff₀ hc₃.1).mp (h.trans hT₁)
  obtain ⟨N, hN⟩ := exists_nat_gt (T₁ / d)
  have hlen : T₁ ≤ (N : ℝ) * d := ((div_lt_iff₀ hd.1).mp hN).le
  let θ := 1 - η / 2
  have hθ₀ : 0 < θ := by
    dsimp [θ]
    linarith only [hη.2]
  have hθ₁ : θ < 1 := by
    dsimp [θ]
    linarith only [hη.1]
  let Γ := max (C ^ N) (C₂ / (1 - θ))
  have hCΓ : C ^ N ≤ Γ := le_max_left _ _
  have hΓ : 1 ≤ Γ := by
    have hpow : 1 ≤ C ^ N := one_le_pow₀ hC
    exact hpow.trans hCΓ
  have hδ' : min δ (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · exact lt_min hδ (by norm_num)
    · exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨min δ (1 / 2), hδ', T₁, hT₁', Γ, hΓ, ?_⟩
  intro t₀ T f f₀ S hT hf he₂
  have he : EntropyHyp m B (max He Hd) κ t₀ T f S :=
    ⟨he₂.meas, he₂.box, fun t ht => (he₂.ent t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
      fun s t h1 h2 h3 => (he₂.prod s t h1 h2 h3).trans (ENNReal.ofReal_le_ofReal (by linarith [le_max_right He Hd]))⟩
  have hl := hloss t₀ T f f₀ S hT hf he₂
  constructor
  · unfold LossBound
    filter_upwards [hl] with z hz
    intro t ht
    have hs : t₀ ≤ t - T₁ := by linarith only [ht.1]
    have hlong : t - T₁ + L ≤ t := by linarith only [hLT₀, hT₁]
    have hcz : c₃ ≤ c₃ * ang z.2 := by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (one_le_ang z.2) hc₃.1.le)
    calc
      Real.log 8 ≤ c₃ * T₁ := hlog
      _ ≤ c₃ * ang z.2 * T₁ := mul_le_mul_of_nonneg_right hcz hTpos.le
      _ = c₃ * ang z.2 * (t - (t - T₁)) := by rw [sub_sub_cancel]
      _ ≤ _ := hz (t - T₁) t hs hlong ht.2
  · have hcon := hstep κ t₀ T f f₀ S hκ.1 hκ.2.le hT hf he (by
      filter_upwards [hl] with z hz
      intro s t hs hst ht
      exact hz s t hs (by linarith only [hst, hLT₀]) ht)
    have hg := hgrowth κ t₀ T f f₀ S hκ.1 hκ.2.le hT hf he
    have hiter := norm_growth_iterate (U := fun t => phaseNorm p (f t))
      hd.1 (zero_le_one.trans hC) hg N
    intro n J hcard hJ P hP hP₀
    refine norm_on_windows (fun t => phaseNorm p (f t)) t₀ T T₁ θ C₂ Γ P n J
      hcard hTpos hθ₀ hθ₁ (zero_le_one.trans hC₂) hΓ (le_max_right _ _) hP
      (hf.bounded T ⟨hT, le_rfl⟩) ?_ ?_ ?_
    · change phaseNorm p (f t₀) ≤ ENNReal.ofReal P
      rw [norm_initial hf]
      exact hP₀
    · intro s t hs hst ht hshort A hA
      have hi := hiter s t hs hst ht (by linarith only [hshort, hlen])
      calc
        phaseNorm p (f t) ≤ ENNReal.ofReal (C ^ N) * phaseNorm p (f s) := hi
        _ ≤ ENNReal.ofReal Γ * ENNReal.ofReal A :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hCΓ) hA bot_le bot_le
        _ = ENNReal.ofReal (Γ * A) :=
          (ENNReal.ofReal_mul (zero_le_one.trans hΓ)).symm
    · intro k hk t hleft hright ht A hA hu
      have hx : t₀ ≤ t₀ + k * T₁ :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hTpos.le)
      have hsmall := hJ k hk (by linarith only [hleft, ht, hTpos])
      have hprod : totalProd f (t - T₁) t ≤ ENNReal.ofReal δ := by
        refine le_trans ?_ (hsmall.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
        apply norm_prod_mono
        · linarith only [hleft]
        · refine le_min ht ?_
          push_cast
          linarith only [hright]
      exact hcon t (by linarith only [hx, hleft]) ht hprod A hA hu

end GasFollowsEuler
