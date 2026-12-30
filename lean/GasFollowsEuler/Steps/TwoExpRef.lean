-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoExpRefAux

public import GasFollowsEuler.Steps.TwoRef

public import GasFollowsEuler.Steps.ExpandingFlow

import GasFollowsEuler.Steps.ExpandingRefAux

import Mathlib.Tactic

@[expose] public section

/-!
# Expanding flows are admissible references (Lemma 9.4)
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The flow in the units of the mean free path `ε`: `(τ̄, ū, θ̄)(ε t, ε y)`. -/
def Ref.scale (G : Ref) (ε : ℝ) : Ref :=
  ⟨fun t y => G.τ (ε * t) (ε * y), fun t y => G.u (ε * t) (ε * y), fun t y => G.θ (ε * t) (ε * y)⟩

private lemma transport_algebra {K t p u d A B : ℝ}
    (hK : 1 ≤ K) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hu : 0 ≤ u * (1 + t * p)) (hub : u * (1 + t * p) ≤ K * p)
    (hA : A ^ 2 ≤ 4 * K * (u * (1 + t * p)))
    (hB : B ^ 2 ≤ 4 * K * p)
    (hd : d * (1 + t * p) * (1 + t * p) + u * (t * B) = A) :
    0 ≤ u ∧ d ^ 2 ≤ 8 * K * (1 + K) * u := by
  have hK0 : 0 ≤ K := by linarith
  have hw : 1 ≤ 1 + t * p := by nlinarith
  have hw0 : 0 < 1 + t * p := by linarith
  have hu0 : 0 ≤ u := by
    apply le_of_mul_le_mul_right _ hw0
    simpa only [zero_mul] using hu
  have hut : u * t ≤ K := by
    apply le_of_mul_le_mul_right _ hw0
    nlinarith only [mul_le_mul_of_nonneg_right hub ht, hK0]
  have hB' : (u * (t * B)) ^ 2 ≤ 4 * K * K * (u * (1 + t * p)) := by
    calc
      _ = (u * t) ^ 2 * B ^ 2 := by ring
      _ ≤ (u * t) ^ 2 * (4 * K * p) :=
        mul_le_mul_of_nonneg_left hB (sq_nonneg _)
      _ = 4 * K * (u * t) * (u * (t * p)) := by ring
      _ ≤ 4 * K * K * (u * (1 + t * p)) := by
        gcongr
        linarith
  have hd' : (d * (1 + t * p) * (1 + t * p)) ^ 2 ≤
      8 * K * (1 + K) * (u * (1 + t * p)) := by
    rw [show d * (1 + t * p) * (1 + t * p) = A - u * (t * B) by
      linarith only [hd]]
    nlinarith only [hA, hB', sq_nonneg (A + u * (t * B))]
  refine ⟨hu0, ?_⟩
  apply le_of_mul_le_mul_right _ hw0
  calc
    _ ≤ d ^ 2 * ((1 + t * p) ^ 3 * (1 + t * p)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact le_mul_of_one_le_left hw0.le (one_le_pow₀ hw)
    _ = (d * (1 + t * p) * (1 + t * p)) ^ 2 := by ring
    _ ≤ _ := by
      rw [mul_assoc (8 * K * (1 + K))]
      exact hd'

private lemma profile_estimate {K : ℝ} {f : ℝ → ℝ} (hK : 1 ≤ K)
    (hf : SlopeProfile K f) (y : ℝ) :
    0 ≤ f y ∧ deriv f y ^ 2 ≤ 8 * K * (1 + K) * f y := by
  obtain ⟨hfd, t, g, v, ht, hv, hg, hp, hb, hsurj, heq⟩ := hf
  obtain ⟨z, rfl⟩ := hsurj y
  have hK0 : 0 < K := by linarith
  have hA := sq_deriv_le hg (fun x => (hb x).1) hK0
    (fun x => (hb x).2.2.2.1) z
  have hB := sq_deriv_le hp (fun x => (hb x).2.1) hK0
    (fun x => (hb x).2.2.2.2) z
  have hφ : HasDerivAt (fun x => x + t * v x) (1 + t * deriv v z) z :=
    (hasDerivAt_id' z).add ((hv z).hasDerivAt.const_mul t)
  have hψ : HasDerivAt (fun x => 1 + t * deriv v x)
      (t * deriv (deriv v) z) z :=
    (((hp.differentiable (by simp) z).hasDerivAt).const_mul t).const_add 1
  have hcomp : HasDerivAt (fun x => f (x + t * v x))
      (deriv f (z + t * v z) * (1 + t * deriv v z)) z :=
    (hfd (z + t * v z)).hasDerivAt.comp z hφ
  have hprod : HasDerivAt g
      (deriv f (z + t * v z) * (1 + t * deriv v z) * (1 + t * deriv v z) +
        f (z + t * v z) * (t * deriv (deriv v) z)) z := by
    rw [← show (fun x => f (x + t * v x) * (1 + t * deriv v x)) = g from funext heq]
    exact hcomp.mul hψ
  have hu := (hb z).1
  have hub := (hb z).2.2.1
  rw [← heq z] at hu hub hA
  exact transport_algebra hK ht (hb z).2.1 hu hub hA hB hprod.deriv.symm

private lemma three_sq_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

private lemma rr_sq_of_profiles {K M a d f g p q : ℝ}
    (hK : 1 ≤ K) (ha : 0 ≤ a) (haM : a ≤ M) (hd : 0 ≤ d)
    (he : a = (f + g) / 2) (hb : d ≤ K * (a ^ 2 + |p| + |q|))
    (hp : p ^ 2 ≤ 8 * K * (1 + K) * f)
    (hq : q ^ 2 ≤ 8 * K * (1 + K) * g) :
    d ^ 2 ≤ 3 * K ^ 2 * (M ^ 3 + 2 * (8 * K * (1 + K))) * a := by
  have ha4 : (a ^ 2) ^ 2 ≤ M ^ 3 * a := by
    calc
      _ = a ^ 3 * a := by ring
      _ ≤ _ := by gcongr
  have hsum : (a ^ 2) ^ 2 + |p| ^ 2 + |q| ^ 2 ≤
      (M ^ 3 + 2 * (8 * K * (1 + K))) * a := by
    rw [sq_abs, sq_abs]
    have he' : f + g = 2 * a := by linarith
    calc
      _ ≤ M ^ 3 * a + 8 * K * (1 + K) * f + 8 * K * (1 + K) * g :=
        add_le_add (add_le_add ha4 hp) hq
      _ = M ^ 3 * a + 8 * K * (1 + K) * (f + g) := by ring
      _ = _ := by rw [he']; ring
  calc
    _ ≤ (K * (a ^ 2 + |p| + |q|)) ^ 2 := by gcongr
    _ = K ^ 2 * (a ^ 2 + |p| + |q|) ^ 2 := mul_pow _ _ _
    _ ≤ K ^ 2 * (3 * ((a ^ 2) ^ 2 + |p| ^ 2 + |q| ^ 2)) :=
      mul_le_mul_of_nonneg_left (three_sq_le _ _ _) (sq_nonneg _)
    _ ≤ K ^ 2 * (3 * ((M ^ 3 + 2 * (8 * K * (1 + K))) * a)) := by
      gcongr
    _ = _ := by ring

/-- For the datum of an expanding flow there is a flow for all times as in Part I, and in addition `𝖽² ≤ C 𝖺₀` in the original units,
where `𝖽` is the function in Lemma 6.1 (ii). By `smooth_flow_unique` there is only one flow with this datum. -/
theorem expanding_flow_second {L₀ : ℝ} {S : ℝ → State} (hS : IsExpandingDatum L₀ S) :
    ∃ (m B : ℝ) (C : ℕ → ℝ) (U : ℝ → ℝ → State) (G : Ref) (X : ℝ → ℝ → ℝ), IsExpandingFlow L₀ m B C S U G X ∧
      ∃ C₂ ≥ (1 : ℝ), ∀ s ≥ 0, ∀ y, G.rr s y ^ 2 ≤ C₂ * G.a s y := by
  obtain ⟨m, B, C, U, G, X, hU, K, hK, hprofiles⟩ := expanding_profiles hS
  let D := 3 * K ^ 2 * (|C 0| ^ 3 + 2 * (8 * K * (1 + K)))
  refine ⟨m, B, C, U, G, X, hU, max 1 D, le_max_left _ _, ?_⟩
  intro s hs y
  obtain ⟨f, g, hf, hg, hb⟩ := hprofiles s hs
  have ha := (hU.slope s hs y).1
  have haM : G.a s y ≤ |C 0| := by
    calc
      _ ≤ C 0 / (1 + s) := (hU.slope s hs y).2.1
      _ ≤ |C 0| / (1 + s) :=
        div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C 0| := div_le_self (abs_nonneg _) (by linarith)
  have hd : G.rr s y ^ 2 ≤ D * G.a s y :=
    rr_sq_of_profiles hK ha haM (G.rr_nonneg s y) (hb y).1 (hb y).2
      (profile_estimate hK hf y).2 (profile_estimate hK hg y).2
  exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)

private lemma expanding_initial_ent {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hU : IsExpandingFlow L₀ m B C S U G X) :
    ∃ sb : ℝ, ∀ y, G.ent 0 y = sb := by
  obtain ⟨K, hK⟩ := hS.entropy
  have hK0 : K ≠ 0 := by
    intro h
    have hh := hK 0
    rw [h, zero_mul] at hh
    exact (hS.pos 0).2.ne' hh
  refine ⟨3 / 2 * Real.log K, ?_⟩
  intro y
  have hstate := hU.state 0 le_rfl y
  rw [hU.init] at hstate
  have hρ : (G.τ 0 y)⁻¹ = (S (X 0 y)).ρ := congrArg State.ρ hstate
  have hθ : G.θ 0 y = (S (X 0 y)).θ := congrArg State.θ hstate
  have hτ : G.τ 0 y = (S (X 0 y)).ρ⁻¹ := by
    rw [← hρ, inv_inv]
  have hp := (hS.pos (X 0 y)).1
  unfold Ref.ent
  rw [hτ, hθ, hK, Real.log_inv,
    Real.log_mul hK0 (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp]
  ring

private lemma expanding_ent_deriv {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X) {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    HasDerivAt (fun t => G.ent t y) 0 s := by
  have hτ0 : 0 < G.τ s y := hU.m_pos.trans_le (hU.boxG s hs y).1
  have hθ0 : 0 < G.θ s y := hU.m_pos.trans_le (hU.boxG s hs y).2.2.2.1
  have hτ : HasDerivAt (fun t => G.τ t y) (G.a s y) s := by
    rw [← hU.mass s hs y]
    exact (XRef.continuousAt_partials (by norm_num) (hU.smooth_τ s hs y)).1.differentiableAt.hasDerivAt
  have hθ : HasDerivAt (fun t => G.θ t y) (-(2 / 3) * G.pres s y * G.a s y) s := by
    rw [← hU.energy s hs y]
    exact (XRef.continuousAt_partials (by norm_num) (hU.smooth_θ s hs y)).1.differentiableAt.hasDerivAt
  have h := (hτ.log hτ0.ne').add ((hθ.log hθ0.ne').const_mul (3 / 2 : ℝ))
  have he : G.a s y / G.τ s y +
      3 / 2 * (-(2 / 3) * G.pres s y * G.a s y / G.θ s y) = 0 := by
    unfold Ref.pres
    field_simp
    <;> ring
  rw [he] at h
  exact h

/-- The entropy of an expanding flow is constant. -/
theorem expanding_flow_ent {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hU : IsExpandingFlow L₀ m B C S U G X) :
    ∃ sb : ℝ, ∀ s ≥ 0, ∀ y, G.ent s y = sb := by
  obtain ⟨sb, hsb⟩ := expanding_initial_ent hS hU
  refine ⟨sb, ?_⟩
  intro s hs y
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    exact hsb y
  have hc : ContinuousOn (fun t => G.ent t y) (Icc 0 s) := by
    intro t ht
    exact (expanding_ent_deriv hU ht.1 y).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ (fun t => G.ent t y) (Ioo 0 s) := by
    intro t ht
    exact (expanding_ent_deriv hU ht.1.le y).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope (fun t => G.ent t y) h hc hd
  rw [(expanding_ent_deriv hU ht.1.le y).deriv] at he
  have hz : G.ent s y - G.ent 0 y = 0 :=
    (div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr h).ne'
  exact (sub_eq_zero.mp hz).trans (hsb y)

private lemma scale_deriv (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun z => f (ε * z)) x = ε * deriv f (ε * x) := by
  simpa only [div_inv_eq_mul, ← mul_comm ε] using
    (XRef.deriv_scale_space (t₀ := ε⁻¹) f x)

private lemma scale_a (G : Ref) (ε t y : ℝ) :
    (G.scale ε).a t y = ε * G.a (ε * t) (ε * y) := by
  exact scale_deriv ε (G.u (ε * t)) y

private lemma scale_second (ε : ℝ) (k : ℝ → ℝ → ℝ) (t y : ℝ) :
    Ref.second (fun s z => k (ε * s) (ε * z)) t y =
      ε ^ 2 * Ref.second k (ε * t) (ε * y) := by
  let R : Ref := ⟨k, k, k⟩
  have h := (R.shift_derivs 1 (ε * t - 1) (ε * y)).2.2.2
  have hshift : Ref.second (fun s => k (s + 1)) (ε * t - 1) (ε * y) =
      Ref.second k (ε * t) (ε * y) := by
    simp only [Ref.rr, Ref.a, Ref.shift, R, sub_add_cancel] at h
    linarith
  have hs := XRef.second_scale (t₀ := ε⁻¹) (fun s => k (s + 1)) t y
  simp only [inv_pow, div_inv_eq_mul, ← mul_comm ε, sub_add_cancel] at hs
  rw [hshift, mul_comm] at hs
  exact hs

private lemma scale_rr (G : Ref) (ε t y : ℝ) :
    (G.scale ε).rr t y = ε ^ 2 * G.rr (ε * t) (ε * y) := by
  unfold Ref.rr
  rw [scale_a]
  change (ε * G.a (ε * t) (ε * y)) ^ 2 +
      Ref.second (fun s z => G.τ (ε * s) (ε * z)) t y +
      Ref.second (fun s z => G.u (ε * s) (ε * z)) t y +
      Ref.second (fun s z => G.θ (ε * s) (ε * z)) t y = _
  rw [scale_second, scale_second, scale_second]
  ring

private lemma scale_r₀ (G : Ref) (ε t y : ℝ) :
    (G.scale ε).r₀ t y = ε * G.r₀ (ε * t) (ε * y) := by
  change deriv (fun s => G.u (ε * s) (ε * y)) t +
      deriv (fun z => G.pres (ε * t) (ε * z)) y = _
  rw [scale_deriv ε (fun s => G.u s (ε * y)), scale_deriv ε (G.pres (ε * t))]
  unfold Ref.r₀
  ring

private lemma scale_smooth {ε t y : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : ContDiffAt ℝ 2 (Function.uncurry k) (ε * t, ε * y)) :
    ContDiffAt ℝ 2 (Function.uncurry (fun s z => k (ε * s) (ε * z))) (t, y) := by
  have hp : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => (ε * q.1, ε * q.2)) (t, y) := by
    fun_prop
  exact hk.comp (t, y) hp

private lemma scale_mass {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X) {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 ≤ t) (y : ℝ) :
    deriv (fun s => (G.scale ε).τ s y) t = (G.scale ε).a t y := by
  change deriv (fun s => G.τ (ε * s) (ε * y)) t = _
  rw [scale_deriv ε (fun s => G.τ s (ε * y)), scale_a,
    hU.mass _ (mul_nonneg hε.le ht)]

private lemma scale_energy {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X) {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 ≤ t) (y : ℝ) :
    deriv (fun s => (G.scale ε).θ s y) t =
      -(2 / 3) * (G.scale ε).pres t y * (G.scale ε).a t y := by
  change deriv (fun s => G.θ (ε * s) (ε * y)) t =
    -(2 / 3) * G.pres (ε * t) (ε * y) * (G.scale ε).a t y
  rw [scale_deriv ε (fun s => G.θ s (ε * y)), scale_a,
    hU.energy _ (mul_nonneg hε.le ht)]
  ring

private lemma scale_slopes {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X) {D ε t : ℝ}
    (hD : C 0 ≤ D) (hε : 0 < ε) (ht : 0 ≤ t) (y : ℝ) :
    |deriv ((G.scale ε).τ t) y| + |(G.scale ε).b t y| + |(G.scale ε).r₀ t y| ≤
      D * (G.scale ε).a t y := by
  have hs := mul_nonneg hε.le ht
  have h := hU.slope (ε * t) hs (ε * y)
  rw [scale_r₀, hU.momentum _ hs, mul_zero, abs_zero, add_zero, scale_a]
  change |deriv (fun z => G.τ (ε * t) (ε * z)) y| +
    |deriv (fun z => G.θ (ε * t) (ε * z)) y| ≤ _
  rw [scale_deriv, scale_deriv, abs_mul, abs_mul, abs_of_pos hε, ← mul_add]
  calc
    _ ≤ ε * (C 0 * G.a (ε * t) (ε * y)) :=
      mul_le_mul_of_nonneg_left h.2.2.1 hε.le
    _ ≤ ε * (D * G.a (ε * t) (ε * y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD h.1) hε.le
    _ = _ := by ring

private lemma slope_comparison {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    ε / (1 + ε * t) ≤ slopeA ε t := by
  unfold slopeA
  have hp : 0 < max 1 (ε * t) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply div_le_div_of_nonneg_left hε.le hp
  exact max_le (by nlinarith) (by linarith)

private lemma scaled_slope_bound {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X) {D ε t : ℝ}
    (hD : C 0 ≤ D) (hε : 0 < ε) (ht : 0 ≤ t) (y : ℝ) :
    0 ≤ (G.scale ε).a t y ∧
      (G.scale ε).a t y ≤ D * (ε / (1 + ε * t)) ∧
      (D / (ε / (1 + ε * t)) ≤ |y| → (G.scale ε).a t y = 0) := by
  have hs := mul_nonneg hε.le ht
  have hq : 0 < 1 + ε * t := by positivity
  obtain ⟨ha, hb, _, hz⟩ := hU.slope (ε * t) hs (ε * y)
  rw [scale_a]
  refine ⟨mul_nonneg hε.le ha, ?_, ?_⟩
  · calc
      _ ≤ ε * (C 0 / (1 + ε * t)) := mul_le_mul_of_nonneg_left hb hε.le
      _ ≤ ε * (D / (1 + ε * t)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD hq.le) hε.le
      _ = _ := by ring
  · intro hy
    have hq' : 0 < ε / (1 + ε * t) := div_pos hε hq
    have h := (div_le_iff₀ hq').mp hy
    rw [← mul_div_assoc] at h
    have h' := (le_div_iff₀ hq).mp h
    have hy' : C 0 * (1 + ε * t) ≤ |ε * y| := by
      rw [abs_mul, abs_of_pos hε, mul_comm ε |y|]
      exact (mul_le_mul_of_nonneg_right hD hq.le).trans h'
    rw [hz hy', mul_zero]

private lemma slope_integral_bound {a : ℝ → ℝ} {D q l : ℝ}
    (hD : 0 < D) (hq : 0 < q) (hl : 1 ≤ l)
    (ha : ∀ y, 0 ≤ a y ∧ a y ≤ D * q ∧ (D / q ≤ |y| → a y = 0)) :
    (∫⁻ y, ENNReal.ofReal (a y ^ l)) ≤
      ENNReal.ofReal (2 * D * D ^ l * q ^ (l - 1)) := by
  let I := Icc (-(D / q)) (D / q)
  have hl0 : 0 ≤ l := by linarith
  have hl' : l ≠ 0 := by linarith
  calc
    _ ≤ ∫⁻ y, I.indicator (fun _ => ENNReal.ofReal ((D * q) ^ l)) y := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ I
      · rw [indicator_of_mem hy]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (ha y).1 (ha y).2.1 hl0)
      · have hxy : D / q ≤ |y| := by
          by_contra! h
          exact hy (abs_le.mp h.le)
        change ENNReal.ofReal (a y ^ l) ≤ _
        rw [indicator_of_notMem hy, (ha y).2.2 hxy, Real.zero_rpow hl',
          ENNReal.ofReal_zero]
    _ = _ := by
      dsimp [I]
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const,
        Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow hD.le hq.le, Real.rpow_sub hq, Real.rpow_one]
      congr 1
      ring

private lemma rr_decay {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X)
    {D s : ℝ} (hD : C 8 ≤ D) (hs : 0 ≤ s) :
    (∀ y, G.rr s y ≤ D * (1 + s) ^ (-(1 / 2) : ℝ)) ∧
      (∫⁻ y, ENNReal.ofReal (G.rr s y)) ≤
        ENNReal.ofReal (D * (1 + s) ^ (-1 + 1 / ((8 : ℕ) : ℝ))) := by
  have h := hU.second 8 (by decide) s hs
  constructor
  · intro y
    exact (h.1 y).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  · exact h.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hD (by positivity)))

private lemma scaled_rr_bounds {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X)
    {D ε t : ℝ} (hD : 0 < D) (hD8 : C 8 ≤ D) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (ht : 0 ≤ t) :
    (∀ y, (G.scale ε).rr t y ≤ D) ∧
      (∫⁻ y, ENNReal.ofReal ((G.scale ε).rr t y)) ≤ ENNReal.ofReal D := by
  have hs := mul_nonneg hε.le ht
  obtain ⟨hsup, hint⟩ := rr_decay hU hD8 hs
  have hpow (p : ℝ) (hp : p ≤ 0) : (1 + ε * t) ^ p ≤ 1 := by
    calc
      _ ≤ (1 + ε * t) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hp
      _ = 1 := Real.rpow_zero _
  have hint' : (∫⁻ y, ENNReal.ofReal (G.rr (ε * t) y)) ≤ ENNReal.ofReal D := by
    apply hint.trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right hD.le (hpow _ (by norm_num))
  constructor
  · intro y
    rw [scale_rr]
    have h1 : G.rr (ε * t) (ε * y) ≤ D :=
      (hsup _).trans (mul_le_of_le_one_right hD.le (hpow _ (by norm_num)))
    have h2 : ε ^ 2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)).trans
      (mul_le_of_le_one_left hD.le h2)
  · have hscale :
        (∫⁻ y, ENNReal.ofReal (G.rr (ε * t) (ε * y))) =
          ENNReal.ofReal ε⁻¹ * ∫⁻ y, ENNReal.ofReal (G.rr (ε * t) y) := by
      simpa only [div_inv_eq_mul, ← mul_comm ε] using
        (XRef.lintegral_scale (inv_pos.mpr hε)
          (fun y => ENNReal.ofReal (G.rr (ε * t) y)))
    simp_rw [scale_rr, ENNReal.ofReal_mul (sq_nonneg ε)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hscale]
    calc
      _ ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal ε⁻¹ * ENNReal.ofReal D) := by
        gcongr
      _ = ENNReal.ofReal (ε * D) := by
        rw [← ENNReal.ofReal_mul (inv_pos.mpr hε).le,
          ← ENNReal.ofReal_mul (sq_nonneg ε)]
        congr 1
        field_simp
      _ ≤ ENNReal.ofReal D :=
        ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hD.le hε1)

private lemma shifted_time_integral (T : ℝ) (N : ℝ → ℝ≥0∞) :
    (∫⁻ t in Icc 0 (T ^ 2), N t) =
      ∫⁻ u in Icc T (T + T ^ 2), N (u - T) := by
  let F := (Icc T (T + T ^ 2)).indicator (fun u => N (u - T))
  calc
    _ = ∫⁻ t, F (T + t) := by
      rw [← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro t
      have hm : T + t ∈ Icc T (T + T ^ 2) ↔ t ∈ Icc 0 (T ^ 2) := by
        simp only [mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      by_cases h : t ∈ Icc 0 (T ^ 2)
      · rw [Set.indicator_of_mem h]
        change _ = (Icc T (T + T ^ 2)).indicator (fun u => N (u - T)) (T + t)
        rw [Set.indicator_of_mem (hm.2 h), add_sub_cancel_left]
      · rw [Set.indicator_of_notMem h]
        change _ = (Icc T (T + T ^ 2)).indicator (fun u => N (u - T)) (T + t)
        rw [Set.indicator_of_notMem fun h' => h (hm.1 h')]
    _ = ∫⁻ u, F u := by rw [lintegral_add_left_eq_self]
    _ = _ := by
      unfold F
      rw [lintegral_indicator measurableSet_Icc]

private lemma expW_comparison {T q : ℝ} (hT : 1 ≤ T) (hq : 1 ≤ q)
    (hqT : q ≤ 2 * T) :
    q ^ (3 / 16 : ℝ) ≤ 2 * T ^ (1 / 2 : ℝ) := by
  have hT0 : 0 ≤ T := by linarith
  have hq0 : 0 ≤ q := by linarith
  calc
    _ ≤ q ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
    _ ≤ (2 * T) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hq0 hqT (by norm_num)
    _ = (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
      Real.mul_rpow (by norm_num) hT0
    _ ≤ 2 * T ^ (1 / 2 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one _

private lemma sup_expW_bound {D T q : ℝ} (hD : 0 < D) (hT : 1 ≤ T)
    (hq : 1 ≤ q) (hqT : q ≤ 2 * T) :
    D * q ^ (-(1 / 2) : ℝ) / T ^ 2 ≤
      2 * D * T ^ (1 / (2 : ℝ) - 2) * q ^ (-(XRef.expW 8 2)) := by
  have hT0 : 0 < T := by linarith
  have hq0 : 0 < q := by linarith
  have he : -(1 / 2 : ℝ) = 3 / 16 + (-(XRef.expW 8 2)) := by
    norm_num [XRef.expW]
  rw [he, Real.rpow_add hq0, Real.rpow_sub hT0, Real.rpow_two]
  calc
    _ ≤ D * (2 * T ^ (1 / 2 : ℝ) * q ^ (-(XRef.expW 8 2))) / T ^ 2 := by
      have h := expW_comparison hT hq hqT
      gcongr
    _ = _ := by ring

private lemma scaled_time_point {d : ℝ → ℝ} {D T q : ℝ}
    (hT : 1 ≤ T) (hq : 1 ≤ q) (hqT : q ≤ 2 * T) (hD : 0 < D)
    (h0 : ∀ y, 0 ≤ d y)
    (h1 : ∀ y, d y ≤ D * q ^ (-(1 / 2) : ℝ))
    (h2 : (∫⁻ y, ENNReal.ofReal (d y)) ≤
      ENNReal.ofReal (D * q ^ (-1 + 1 / ((8 : ℕ) : ℝ)))) :
    supY (fun y => d (y / T) / T ^ 2) + normY (fun y => d (y / T) / T ^ 2) ≤
      ENNReal.ofReal (3 * D * T ^ (1 / (2 : ℝ) - 2) * q ^ (-(XRef.expW 8 2))) := by
  have hT0 : 0 < T := by linarith
  have hq0 : 0 < q := by linarith
  have hsup : supY (fun y => d (y / T) / T ^ 2) ≤
      ENNReal.ofReal (2 * D * T ^ (1 / (2 : ℝ) - 2) * q ^ (-(XRef.expW 8 2))) := by
    apply iSup_le
    intro y
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (div_nonneg (h0 _) (sq_nonneg _))]
    exact (div_le_div_of_nonneg_right (h1 _) (sq_nonneg _)).trans
      (sup_expW_bound hD hT hq hqT)
  have hnorm : normY (fun y => d (y / T) / T ^ 2) ≤
      ENNReal.ofReal (D * T ^ (1 / (2 : ℝ) - 2) * q ^ (-(XRef.expW 8 2))) := by
    simpa only [normY, Real.rpow_two] using
      (XRef.lintegral_rpow_le (k := 8) (l := 2) hT hq hD (by norm_num) h0 h1 h2)
  refine (add_le_add hsup hnorm).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

private lemma scaled_time_bound {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X)
    {D ε : ℝ} (hD : 0 < D) (hD8 : C 8 ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫⁻ t in Icc 0 (ε ^ 2)⁻¹,
      (supY ((G.scale ε).rr t) + normY ((G.scale ε).rr t))) ≤
      ENNReal.ofReal (32 * D * ε ^ ((1 / 4 : ℝ) / 2)) := by
  let T := ε⁻¹
  let N := fun t => supY ((G.scale ε).rr t) + normY ((G.scale ε).rr t)
  have hT : 1 ≤ T := (one_le_inv₀ hε).2 hε1
  have hT0 : 0 < T := by linarith
  have hN : ∀ u ∈ Icc T (T + T ^ 2), N (u - T) ≤
      ENNReal.ofReal (3 * D * T ^ (1 / (2 : ℝ) - 2) *
        (u / T) ^ (-(XRef.expW 8 2))) := by
    intro u hu
    let s := ε * (u - T)
    have hs : 0 ≤ s := mul_nonneg hε.le (sub_nonneg.mpr hu.1)
    have he : 1 + s = u / T := by
      dsimp [s, T]
      rw [div_inv_eq_mul, mul_sub, mul_inv_cancel₀ hε.ne']
      ring
    have hq : 1 ≤ u / T := by rw [← he]; linarith
    have hqT : u / T ≤ 2 * T := by
      rw [div_le_iff₀ hT0]
      nlinarith [hu.2]
    have hdec := rr_decay hU hD8 hs
    rw [he] at hdec
    have hrr : (G.scale ε).rr (u - T) = fun y => G.rr s (y / T) / T ^ 2 := by
      funext y
      rw [scale_rr]
      change ε ^ 2 * G.rr s (ε * y) = G.rr s (y / ε⁻¹) / (ε⁻¹) ^ 2
      rw [inv_pow, div_inv_eq_mul, div_inv_eq_mul, mul_comm y ε, mul_comm]
    dsimp only [N]
    rw [hrr]
    exact scaled_time_point hT hq hqT hD (G.rr_nonneg s) hdec.1 hdec.2
  have hi := XRef.time_norm_le (k := 8) (l₀ := 2) (l := 2)
    (D := 3 * D) (N := fun u => N (u - T))
    (by decide) hT (by positivity) (by norm_num) le_rfl (by norm_num) hN
  have hc : 2 * (3 * D) / (1 - XRef.expW 8 2) ≤ 32 * D := by
    norm_num [XRef.expW]
    <;> linarith
  have hp : T ^ (-((1 - 1 / (2 : ℝ)) / 4)) = ε ^ ((1 / 4 : ℝ) / 2) := by
    dsimp [T]
    rw [Real.inv_rpow hε.le, Real.rpow_neg hε.le, inv_inv]
    congr 1
    ring
  rw [hp] at hi
  rw [← inv_pow]
  change (∫⁻ t in Icc 0 (T ^ 2), N t) ≤ _
  rw [shifted_time_integral T N]
  exact hi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by positivity)))

private lemma scaled_h2_slope {G : Ref} {C₂ D ε t : ℝ}
    (h : ∀ s ≥ 0, ∀ y, G.rr s y ^ 2 ≤ C₂ * G.a s y)
    (ha : ∀ s ≥ 0, ∀ y, 0 ≤ G.a s y)
    (hD : C₂ ≤ D) (hε : 0 < ε) (ht : 0 ≤ t) (y : ℝ) :
    (G.scale ε).rr t y ^ 2 ≤ D * ε ^ 3 * (G.scale ε).a t y := by
  have hs := mul_nonneg hε.le ht
  rw [scale_rr, scale_a, mul_pow]
  calc
    _ ≤ (ε ^ 2) ^ 2 * (C₂ * G.a (ε * t) (ε * y)) :=
      mul_le_mul_of_nonneg_left (h _ hs _) (sq_nonneg _)
    _ ≤ (ε ^ 2) ^ 2 * (D * G.a (ε * t) (ε * y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (ha _ hs _))
        (sq_nonneg _)
    _ = _ := by ring

private lemma vanishing_norm_integral {J : Set ℝ} (hJ : MeasurableSet J)
    {f : ℝ → ℝ → ℝ} (hf : ∀ t ∈ J, ∀ y, f t y = 0)
    (F : (ℝ → ℝ) → ℝ≥0∞) (hF : F (fun _ => 0) = 0) (b : ℝ≥0∞) :
    (∫⁻ t in J, F (f t)) ≤ b := by
  calc
    _ ≤ ∫⁻ _t in J, (0 : ℝ≥0∞) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hJ] with t ht
      have he : f t = fun _ => 0 := funext (hf t ht)
      rw [he, hF]
    _ ≤ b := by simp

private noncomputable def expandingList (m B D : ℝ) : RefList :=
  ⟨min m 1, B, 1 / 4, 32 * D, fun l => 2 * D * D ^ l⟩

private lemma expandingList_good {m B D : ℝ}
    (hm : 0 < m) (hB : 1 ≤ B) (hD : 1 ≤ D) :
    (expandingList m B D).Good := by
  have hD0 : 0 < D := by linarith
  refine ⟨?_, ?_, hB, ?_, ?_, ?_, ?_⟩
  · exact lt_min hm zero_lt_one
  · exact min_le_right _ _
  · change (0 : ℝ) < 1 / 4
    norm_num
  · change (1 / 4 : ℝ) ≤ 1
    norm_num
  · change 1 ≤ 32 * D
    linarith
  · intro l
    change 0 ≤ 2 * D * D ^ l
    positivity

private lemma scaled_h2 {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X)
    {C₂ D ε : ℝ} (hsecond : ∀ s ≥ 0, ∀ y, G.rr s y ^ 2 ≤ C₂ * G.a s y)
    (hD : 1 ≤ D) (hD8 : C 8 ≤ D) (hD2 : C₂ ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    RefH2 (32 * D) (1 / 4) ε (Icc 0 (ε ^ 2)⁻¹) (G.scale ε) := by
  refine ⟨?_, fun _ ht => ht.2, ?_⟩
  · intro t ht y
    exact scaled_h2_slope hsecond (fun s hs z => (hU.slope s hs z).1)
      (by linarith) hε ht.1 y
  · exact scaled_time_bound hU (by linarith) hD8 hε hε1

private lemma scaled_adm {L₀ m B : ℝ} {C : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C S U G X)
    {D ε sb : ℝ} (hent : ∀ s ≥ 0, ∀ y, G.ent s y = sb)
    (hD : 1 ≤ D) (hD0 : C 0 ≤ D) (hD8 : C 8 ≤ D)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hH : RefH2 (32 * D) (1 / 4) ε (Icc 0 (ε ^ 2)⁻¹) (G.scale ε))
    (hr : ∀ t ≥ 0, ∀ y, (G.scale ε).r₀ t y = 0) (δ₁ : ℝ) :
    IsAdmRef (expandingList m B D) δ₁ ε (Icc 0 (ε ^ 2)⁻¹) (G.scale ε) := by
  have hDp : 0 < D := by linarith
  have hDC : D ≤ 32 * D := by linarith
  have hs (t : ℝ) (ht : t ∈ Icc 0 (ε ^ 2)⁻¹) : 0 ≤ ε * t :=
    mul_nonneg hε.le ht.1
  have hz : ∀ t ∈ Icc 0 (ε ^ 2)⁻¹, ∀ y, (G.scale ε).r₀ t y = 0 :=
    fun t ht => hr t ht.1
  refine
    { ε_pos := hε
      ε_le := hε1
      conn := ordConnected_Icc
      nonneg := fun _ ht => ht.1
      smooth_τ := ?_
      smooth_u := ?_
      smooth_θ := ?_
      box_τ := ?_
      box_u := ?_
      box_θ := ?_
      entropy := ?_
      mass := fun _ ht y => scale_mass hU hε ht.1 y
      energy := fun _ ht y => scale_energy hU hε ht.1 y
      a_nonneg := ?_
      a_le := ?_
      slopes := ?_
      a_int := ?_
      rr_le := ?_
      rr_int := ?_
      cond := Or.inr hH
      r₀_norm := ?_
      r₀_sup := ?_ }
  · intro t ht y
    exact scale_smooth (k := G.τ) (ε := ε) (t := t) (y := y)
      (hU.smooth_τ _ (hs t ht) _)
  · intro t ht y
    exact scale_smooth (k := G.u) (ε := ε) (t := t) (y := y)
      (hU.smooth_u _ (hs t ht) _)
  · intro t ht y
    exact scale_smooth (k := G.θ) (ε := ε) (t := t) (y := y)
      (hU.smooth_θ _ (hs t ht) _)
  · intro t ht y
    have h := hU.boxG _ (hs t ht) (ε * y)
    exact ⟨(min_le_left m 1).trans h.1, h.2.1⟩
  · intro t ht y
    exact (hU.boxG _ (hs t ht) (ε * y)).2.2.1
  · intro t ht y
    have h := hU.boxG _ (hs t ht) (ε * y)
    exact ⟨(min_le_left m 1).trans h.2.2.2.1, h.2.2.2.2⟩
  · exact ⟨sb, fun t ht y => hent _ (hs t ht) (ε * y)⟩
  · intro t ht y
    exact (scaled_slope_bound hU hD0 hε ht.1 y).1
  · intro t ht y
    change (G.scale ε).a t y ≤ 32 * D * slopeA ε t
    calc
      _ ≤ D * (ε / (1 + ε * t)) := (scaled_slope_bound hU hD0 hε ht.1 y).2.1
      _ ≤ D * slopeA ε t :=
        mul_le_mul_of_nonneg_left (slope_comparison hε ht.1) hDp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hDC (slopeA_pos hε t).le
  · intro t ht y
    exact scale_slopes hU (hD0.trans hDC) hε ht.1 y
  · intro t ht l hl
    have hq : 0 < ε / (1 + ε * t) :=
      div_pos hε (by have := hs t ht; positivity)
    have h := slope_integral_bound hDp hq hl (scaled_slope_bound hU hD0 hε ht.1)
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    change 2 * D * D ^ l * (ε / (1 + ε * t)) ^ (l - 1) ≤
      2 * D * D ^ l * slopeA ε t ^ (l - 1)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hq.le (slope_comparison hε ht.1) (sub_nonneg.mpr hl))
      (by positivity)
  · intro t ht y
    exact ((scaled_rr_bounds hU hDp hD8 hε hε1 ht.1).1 y).trans hDC
  · intro t ht
    exact (scaled_rr_bounds hU hDp hD8 hε hε1 ht.1).2.trans
      (ENNReal.ofReal_le_ofReal hDC)
  · apply vanishing_norm_integral measurableSet_Icc hz normY _ _
    simp only [normY, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, lintegral_zero]
    exact ENNReal.zero_rpow_of_pos (by norm_num)
  · apply vanishing_norm_integral measurableSet_Icc hz supY _ _
    simp [supY]

/-- **Lemma 9.4.** For every expanding flow there is a list with `ϖ = 1/4` such that for all `ε ∈ (0, 1]` the flow in the units of the
mean free path `ε` and in the mass coordinate is an admissible reference with (H2) for the times `0 ≤ t ≤ ε⁻²`, and `𝗋₀ = 0`. -/
theorem expanding_admissible {L₀ : ℝ} {S : ℝ → State} (hS : IsExpandingDatum L₀ S) :
    ∃ (m B : ℝ) (C : ℕ → ℝ) (U : ℝ → ℝ → State) (G : Ref) (X : ℝ → ℝ → ℝ), IsExpandingFlow L₀ m B C S U G X ∧
      ∃ c : RefList, c.Good ∧ c.ϖ = 1 / 4 ∧ ∀ ε ∈ Ioc (0 : ℝ) 1,
        (∀ δ₁ ≥ (0 : ℝ), IsAdmRef c δ₁ ε (Icc 0 (ε ^ 2)⁻¹) (G.scale ε)) ∧
        RefH2 c.C c.ϖ ε (Icc 0 (ε ^ 2)⁻¹) (G.scale ε) ∧ ∀ t ≥ 0, ∀ y, (G.scale ε).r₀ t y = 0 := by
  obtain ⟨m, B, C, U, G, X, hU, C₂, _, hsecond⟩ := expanding_flow_second hS
  obtain ⟨sb, hent⟩ := expanding_flow_ent hS hU
  let D := max 1 (max (C 0) (max (C 8) C₂))
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : C 0 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD8 : C 8 ≤ D :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD2 : C₂ ≤ D :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨m, B, C, U, G, X, hU, expandingList m B D,
    expandingList_good hU.m_pos hU.one_le_B hD, rfl, ?_⟩
  intro ε hε
  have hr : ∀ t ≥ 0, ∀ y, (G.scale ε).r₀ t y = 0 := by
    intro t ht y
    rw [scale_r₀, hU.momentum _ (mul_nonneg hε.1.le ht), mul_zero]
  have hH := scaled_h2 hU hsecond hD hD8 hD2 hε.1 hε.2
  refine ⟨?_, hH, hr⟩
  intro δ₁ _
  exact scaled_adm hU hent hD hD0 hD8 hε.1 hε.2 hH hr δ₁

end GasFollowsEuler
