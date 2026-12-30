-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoLimit

public import GasFollowsEuler.Steps.Mirror

import GasFollowsEuler.Steps.MeanFlow

import GasFollowsEuler.Steps.ChangeRef

import all GasFollowsEuler.Steps.Mirror

import all GasFollowsEuler.Steps.Main

import all GasFollowsEuler.Steps.Weak

import all GasFollowsEuler.Steps.SmoothFlow

import Mathlib.Tactic

@[expose] public section

/-!
# A gas above a mirror, and convergence (Corollary 11.2)
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open scoped Classical in
/-- The even continuation of a function on `x > 0`: `g(x, v)` for `x > 0`, and `g(-x, 𝖱 v)` for `x < 0`. At the wall `x = 0` it is `g(0, v)`
for `v₁ ≤ 0` and `g(0, 𝖱 v)` for `v₁ > 0`, so that along a path the value at the moment of the reflection is the one of `mirrorPath`. -/
noncomputable def foldExt (g : Phase → ℝ) (z : Phase) : ℝ :=
  if 0 < z.1 ∨ z.1 = 0 ∧ z.2 0 ≤ 0 then g z else g (-z.1, mirrorV z.2)

private lemma tm_fold_pos (g : Phase → ℝ) (z : Phase) (hz : 0 < z.1) :
    foldExt g z = g z := by
  simp [foldExt, hz]

private lemma tm_fold_neg (g : Phase → ℝ) (z : Phase) (hz : z.1 < 0) :
    foldExt g z = g (mirZ z) := by
  simp [foldExt, mirZ, hz.not_gt, hz.ne]

private lemma tm_fold_nonneg {g : Phase → ℝ} (hg : ∀ z, 0 ≤ g z) (z : Phase) :
    0 ≤ foldExt g z := by
  unfold foldExt
  split <;> exact hg _

private lemma tm_fold_meas {g : Phase → ℝ} (hg : Measurable g) :
    Measurable (foldExt g) := by
  have hm : Measurable (fun z : Phase => z.2 0) := by fun_prop
  have hw : MeasurableSet {z : Phase | 0 < z.1 ∨ z.1 = 0 ∧ z.2 0 ≤ 0} :=
    (measurableSet_lt measurable_const measurable_fst).union
      ((measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_le hm measurable_const))
  exact Measurable.ite hw hg (hg.comp mirZ_mp.measurable)

private lemma tm_fold_ae (g : Phase → ℝ) :
    evenExt g =ᵐ[volume] foldExt g := by
  filter_upwards [ae_ne_wall] with z hz
  simp [evenExt, foldExt, hz, mirZ]

private lemma tm_phase_congr {p : ℝ} {g k : Phase → ℝ} (h : g =ᵐ[volume] k) :
    phaseNorm p g = phaseNorm p k := by
  unfold phaseNorm
  apply essSup_congr_ae
  filter_upwards [h] with z hz
  rw [hz]

private lemma tm_line_norm {p : ℝ} {g G : Phase → ℝ}
    (h₁ : ∀ z : Phase, 0 < z.1 → G z = g z)
    (h₂ : ∀ z : Phase, z.1 < 0 → G z = g (mirZ z)) :
    phaseNorm p G = mirrorNorm p g := by
  refine le_antisymm (line_norm h₁ h₂) ?_
  have he : mirrorNorm p g = mirrorNorm p G := by
    unfold mirrorNorm
    apply essSup_congr_ae
    filter_upwards [ae_restrict_mem above_meas] with z hz
    rw [h₁ z hz]
  rw [he]
  exact mirrorNorm_le p G

private lemma tm_fold_norm (p : ℝ) (g : Phase → ℝ) :
    phaseNorm p (foldExt g) = mirrorNorm p g :=
  tm_line_norm (tm_fold_pos g) (tm_fold_neg g)

private lemma tm_mirror_ent_le (f g : Phase → ℝ) :
    mirrorEnt f g ≤ relEnt f g := by
  unfold mirrorEnt relEnt
  exact lintegral_mono' Measure.restrict_le_self le_rfl

private lemma tm_fold_scale {c : ℝ} (hc : 0 < c) (g : Phase → ℝ) :
    foldExt (mfpAt c g) = mfpAt c (foldExt g) := by
  funext z
  have hpos : 0 < c * z.1 ↔ 0 < z.1 := by
    constructor
    · intro h
      by_contra! h'
      exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos hc.le h')
    · exact mul_pos hc
  simp [foldExt, mfpAt, hpos, hc.ne', mul_neg]

private lemma tm_fold_scale_time {c : ℝ} (hc : 0 < c) (f : ℝ → Phase → ℝ) :
    (fun t => foldExt (mfp c f t)) = mfp c (fun t => foldExt (f t)) := by
  funext t
  rw [mfp_eq, tm_fold_scale hc, mfp_eq]

private lemma tm_scale_inv {c : ℝ} (hc : 0 < c) (f : ℝ → Phase → ℝ) :
    mfp c⁻¹ (mfp c f) = f := by
  funext t z
  simp [mfp, ← mul_assoc, hc.ne']

private lemma tm_scaleAt_inv {c : ℝ} (hc : 0 < c) (g : Phase → ℝ) :
    mfpAt c⁻¹ (mfpAt c g) = g := by
  funext z
  simp [mfpAt, ← mul_assoc, hc.ne']

private lemma tm_scale_path {c : ℝ} (hc : 0 < c) (s : ℝ) (z : Phase) :
    mirrorPath (c * s) (c * z.1, z.2) =
      (c * (mirrorPath s z).1, (mirrorPath s z).2) := by
  have he : c * z.1 + c * s * z.2 0 = c * (z.1 + s * z.2 0) := by ring
  have hn : 0 ≤ c * (z.1 + s * z.2 0) ↔ 0 ≤ z.1 + s * z.2 0 := by
    constructor
    · intro h
      by_contra! h'
      exact (mul_neg_of_pos_of_neg hc h').not_ge h
    · exact mul_nonneg hc.le
  simp only [mirrorPath, he, hn]
  split <;> simp only [mul_neg]

private lemma tm_ae_scale {c : ℝ} (hc : 0 < c) {P : Phase → Prop}
    (h : ∀ᵐ z ∂(volume.restrict aboveMirror), P z) :
    ∀ᵐ z : Phase ∂(volume.restrict aboveMirror), P (c * z.1, z.2) := by
  have h' := (ae_restrict_iff' above_meas).mp h
  have h'' := (sf_ae (P := fun z => z ∈ aboveMirror → P z) (inv_pos.mpr hc)).mpr h'
  rw [ae_restrict_iff' above_meas]
  filter_upwards [h''] with z hz
  intro hz'
  rw [div_inv_eq_mul, mul_comm z.1] at hz
  exact hz (mul_pos hc hz')

private lemma tm_line_scale {ε δ p a b c : ℝ} (hc : 0 < c) (ha : c * b = a)
    (hd : δ⁻¹ = ε⁻¹ * c) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution ε p a (Ici a) f f₀) :
    IsSolution δ p b (Ici b) (mfp c f) (mfpAt c f₀) := by
  have h := sf_scale (ε := ε) (ε' := δ) (a := a) (a' := b) (d := 0)
    (I' := Ici b) (inv_pos.mpr hc)
    (by rw [div_inv_eq_mul, sub_zero, mul_comm, ha])
    (by rw [div_inv_eq_mul, hd])
    (by
      intro t ht
      rw [div_inv_eq_mul, sub_zero, mul_comm t]
      change a ≤ c * t
      rw [← ha]
      exact mul_le_mul_of_nonneg_left ht hc.le) hf
  have hdiv (r : ℝ) : r / c⁻¹ = c * r := by
    rw [div_inv_eq_mul, mul_comm]
  simp only [hdiv, sub_zero] at h
  exact h

private lemma tm_mirror_scale {ε δ p a b c : ℝ} (hc : 0 < c) (ha : c * b = a)
    (hd : δ⁻¹ = ε⁻¹ * c) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsMirrorSolutionEps ε p a f f₀) :
    IsMirrorSolutionEps δ p b (mfp c f) (mfpAt c f₀) := by
  have htime : ∀ t ≥ b, a ≤ c * t := by
    intro t ht
    rw [← ha]
    exact mul_le_mul_of_nonneg_left ht hc.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hf.meas.comp
      (show Measurable (fun q : ℝ × Phase => (c * q.1, (c * q.2.1, q.2.2))) by
        fun_prop)
  · intro t ht z
    exact hf.nonneg (c * t) (htime t ht) _
  · intro T hT
    obtain ⟨W, hW⟩ := hf.bounded (c * T) (htime T hT)
    refine ⟨W, ?_⟩
    intro t ht
    rw [mfp_eq, ← tm_fold_norm, tm_fold_scale hc, phaseNorm_mfpAt hc, tm_fold_norm]
    exact hW (c * t) ⟨htime t ht.1, mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  · rw [mfp_eq, ha]
    exact tm_ae_scale hc (P := fun z => f a z = f₀ z) hf.init
  · have hs := tm_ae_scale hc hf.mild
    filter_upwards [hs] with z hz
    intro t ht
    obtain ⟨hi, he⟩ := hz (c * t) (htime t ht)
    let q : ℝ → ℝ := fun r =>
      Q (fun w => f r ((mirrorPath (r - a) (c * z.1, z.2)).1, w))
        (mirrorPath (r - a) (c * z.1, z.2)).2
    have hpath (s : ℝ) :
        mirrorPath (c * s - a) (c * z.1, z.2) =
          (c * (mirrorPath (s - b) z).1, (mirrorPath (s - b) z).2) := by
      rw [← ha, ← mul_sub, tm_scale_path hc]
    have hq :
        (fun s => Q (fun w => mfp c f s ((mirrorPath (s - b) z).1, w))
          (mirrorPath (s - b) z).2) = fun s => q (c * s) := by
      funext s
      simp only [q, mfp, hpath]
    rw [hq]
    constructor
    · have hi' : IntervalIntegrable q volume a (t / c⁻¹ - 0) := by
        rw [div_inv_eq_mul, sub_zero, mul_comm t]
        exact hi
      have hcomp := sf_interval (inv_pos.mpr hc) hi'
      have hcb : (a + 0) * c⁻¹ = b := by
        rw [add_zero, ← ha]
        field_simp
      rw [hcb] at hcomp
      simpa only [div_inv_eq_mul, sub_zero, mul_comm] using hcomp
    · simp only [mfp]
      rw [← hpath t, intervalIntegral.integral_comp_mul_left q hc.ne', ha, hd,
        smul_eq_mul, ← mul_assoc, mul_assoc ε⁻¹, mul_inv_cancel₀ hc.ne', mul_one]
      exact he

private lemma tm_unit_up {p a : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsMirrorSolutionEps 1 p a f f₀) :
    IsSolution 1 p a (Ici a) (fun t => foldExt (f t)) (foldExt f₀) := by
  have hm : IsMirrorSolution p a f f₀ := by
    refine ⟨hf.meas, hf.nonneg, hf.bounded, hf.init, ?_⟩
    simpa only [inv_one, one_mul] using hf.mild
  have hl := line_of_mirror hm
  exact { hl with init := hl.init.trans (tm_fold_ae f₀) }

private lemma tm_unit_down {p a : ℝ} (hp : 6 < p)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p a (Ici a) f (foldExt f₀)) :
    IsMirrorSolutionEps 1 p a f f₀ ∧ ∀ t ≥ a, f t =ᵐ[volume] foldExt (f t) := by
  have hF : (fun z => foldExt f₀ (mirZ z)) =ᵐ[volume] foldExt f₀ :=
    Eventually.of_forall (lineExt_symm f₀)
  have hs := main_solution_unique hp hf (sol_mir hf hF)
  have hm := mirror_of_line hf hF (tm_fold_pos f₀) hs
  constructor
  · refine ⟨hm.meas, hm.nonneg, hm.bounded, hm.init, ?_⟩
    simpa only [inv_one, one_mul] using hm.mild
  · intro t ht
    filter_upwards [hs t ht] with z hz
    unfold foldExt
    split
    · rfl
    · exact hz.symm

/-- The continuation of a solution above the mirror solves the equation on the whole line, for every mean free path. -/
theorem mirror_to_line {ε p t₀ : ℝ} (hε : 0 < ε) (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsMirrorSolutionEps ε p t₀ f f₀) : IsSolution ε p t₀ (Ici t₀) (fun t => foldExt (f t)) (foldExt f₀) := by
  have ha : ε * (t₀ / ε) = t₀ := by field_simp
  have hd : (1 : ℝ)⁻¹ = ε⁻¹ * ε := by simp [hε.ne']
  have h := tm_unit_up (tm_mirror_scale hε ha hd hf)
  rw [tm_fold_scale_time hε, tm_fold_scale hε] at h
  have ha' : ε⁻¹ * t₀ = t₀ / ε := by rw [div_eq_mul_inv, mul_comm]
  have hd' : ε⁻¹ = (1 : ℝ)⁻¹ * ε⁻¹ := by simp
  have h' := tm_line_scale (inv_pos.mpr hε) ha' hd' h
  rwa [tm_scale_inv hε, tm_scaleAt_inv hε] at h'

/-- A solution on the whole line with an even datum is even, and it is a solution above the mirror. -/
theorem line_to_mirror {ε p t₀ : ℝ} (hε : 0 < ε) (hp : 6 < p) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf₀ : Measurable f₀)
    (h0 : ∀ z, 0 ≤ f₀ z) (hf : IsSolution ε p t₀ (Ici t₀) f (foldExt f₀)) :
    IsMirrorSolutionEps ε p t₀ f f₀ ∧ ∀ t ≥ t₀, f t =ᵐ[volume] foldExt (f t) := by
  have ha : ε * (t₀ / ε) = t₀ := by field_simp
  have hd : (1 : ℝ)⁻¹ = ε⁻¹ * ε := by simp [hε.ne']
  have h := tm_line_scale hε ha hd hf
  rw [← tm_fold_scale hε] at h
  obtain ⟨hm, hs⟩ := tm_unit_down hp h
  constructor
  · have ha' : ε⁻¹ * t₀ = t₀ / ε := by rw [div_eq_mul_inv, mul_comm]
    have hd' : ε⁻¹ = (1 : ℝ)⁻¹ * ε⁻¹ := by simp
    have h' := tm_mirror_scale (inv_pos.mpr hε) ha' hd' hm
    rwa [tm_scale_inv hε, tm_scaleAt_inv hε] at h'
  · intro t ht
    apply (ae_eq_mfpAt hε _ _).mp
    rw [← tm_fold_scale hε]
    have ht' := hs (t / ε) (div_le_div_of_nonneg_right ht hε.le)
    have hcancel : ε * (t / ε) = t := by field_simp
    rwa [mfp_eq, hcancel] at ht'

/-- The state of the gas far away and its reflection are connected by two rarefaction waves with a gas at rest between them. -/
theorem mirror_connected_two {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) (hu : 0 < S.u) (hu' : S.u < 3 * S.sound) :
    RarefactionConnected S.mirror S := by
  exact mirror_connected hρ hθ hu hu'

private lemma tm_aged_zero (L R : State) :
    agedGas L R 0 = jumpGas L R := by
  funext z
  simp [agedGas, jumpGas] <;> split <;> rfl

private lemma tm_aged_pos (L R : State) {t : ℝ} (ht : 0 < t) :
    agedGas L R t = waveGas L R t := by
  funext z
  simp [agedGas, waveGas, ht, ht.ne']

private lemma tm_aged_neg (S : State) {t : ℝ} (ht : 0 ≤ t)
    (z : Phase) (hz : z.1 < 0) :
    agedGas S.mirror S t z = agedGas S.mirror S t (mirZ z) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    rw [tm_aged_zero]
    have hn : ¬ -z.1 < 0 := not_lt.mpr (neg_nonneg.mpr hz.le)
    change (if z.1 < 0 then S.mirror.gas z.2 else S.gas z.2) =
      (if -z.1 < 0 then S.mirror.gas (mirrorV z.2) else S.gas (mirrorV z.2))
    rw [if_pos hz, if_neg hn]
    simpa only [mir_mir] using gas_mirror S (mirrorV z.2)
  · rw [tm_aged_pos _ _ h]
    exact (wave_mirror S t z).symm

private lemma tm_initial_ent (S : State) (g : Phase → ℝ) :
    mirrorEnt g (agedGas S.mirror S 0) = mirrorEnt g (fun z => S.gas z.2) := by
  rw [tm_aged_zero]
  unfold mirrorEnt
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem above_meas] with z hz
  have h : 0 < z.1 := hz
  simp [jumpGas, h.not_gt]

/-- The entropy and the norm of the even continuation: twice the entropy above the mirror, and the same norm. For `t = 0` the wave is the
jump, and above the mirror it is the Maxwellian of the gas far away. -/
theorem foldExt_bounds {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) (hu : 0 < S.u) (hu' : S.u < 3 * S.sound) (p t : ℝ) (ht : 0 ≤ t)
    (g : Phase → ℝ) :
    relEnt (foldExt g) (agedGas S.mirror S t) = 2 * mirrorEnt g (agedGas S.mirror S t) ∧
      phaseNorm p (foldExt g) = mirrorNorm p g ∧
      phaseNorm p (fun z => foldExt g z - agedGas S.mirror S t z) = mirrorNorm p (fun z => g z - agedGas S.mirror S t z) ∧
      mirrorEnt g (agedGas S.mirror S 0) = mirrorEnt g (fun z => S.gas z.2) := by
  refine ⟨?_, tm_fold_norm p g, ?_, tm_initial_ent S g⟩
  · exact line_ent (tm_fold_pos g) (tm_fold_neg g) (fun _ _ => rfl) (tm_aged_neg S ht)
  · apply tm_line_norm
    · intro z hz
      rw [tm_fold_pos g z hz]
    · intro z hz
      rw [tm_fold_neg g z hz, tm_aged_neg S ht z hz]

private lemma tm_transfer {ε p a : ℝ} (hε : 0 < ε) (hp : 6 < p)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf₀ : Measurable f₀)
    (h0 : ∀ z, 0 ≤ f₀ z) (hf : IsSolution ε p a (Ici a) f (foldExt f₀))
    (hu : ∀ g : ℝ → Phase → ℝ, IsSolution ε p a (Ici a) g (foldExt f₀) →
      ∀ t ≥ a, g t =ᵐ[volume] f t) :
    IsMirrorSolutionEps ε p a f f₀ ∧
      ∀ g : ℝ → Phase → ℝ, IsMirrorSolutionEps ε p a g f₀ →
        ∀ t ≥ a, g t =ᵐ[volume.restrict aboveMirror] f t := by
  refine ⟨(line_to_mirror hε hp hf₀ h0 hf).1, ?_⟩
  intro g hg t ht
  have he := hu _ (mirror_to_line hε hp hg) t ht
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem above_meas] with z hz hpos
  exact (tm_fold_pos (g t) z hpos).symm.trans hz

private lemma tm_double_finite {e : ℝ≥0∞} (he : e < ⊤) :
    2 * e < ⊤ := by
  rw [two_mul]
  exact ENNReal.add_lt_top.mpr ⟨he, he⟩

private lemma tm_ent_bound {A D : ℝ} (hAD : A ≤ D)
    {a b e r : ℝ≥0∞} (ha : a ≤ b)
    (hb : b ≤ ENNReal.ofReal A * (2 * e + r)) :
    a ≤ ENNReal.ofReal (2 * D) * (e + r) := by
  have hr : r ≤ 2 * r := by
    rw [two_mul]
    exact le_add_of_nonneg_right bot_le
  have hsum : 2 * e + r ≤ 2 * (e + r) := by
    rw [mul_add]
    exact add_le_add le_rfl hr
  calc
    a ≤ b := ha
    _ ≤ ENNReal.ofReal A * (2 * e + r) := hb
    _ ≤ ENNReal.ofReal D * (2 * (e + r)) := by
      exact mul_le_mul (ENNReal.ofReal_le_ofReal hAD) hsum bot_le bot_le
    _ = ENNReal.ofReal (2 * D) * (e + r) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
      rw [htwo]
      ac_rfl

private lemma tm_box_pos {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) :
    0 < S.ρ ∧ 0 < S.θ := by
  simp [State.InBox] at hS
  constructor <;> linarith

/-- **Corollary 11.2 (i)**, `corollary_11_2_mirror` in Theorems.lean. -/
theorem mirror_theorem (H : CitedInputs) {m B : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, ∀ S : State, S.InBox m B → (midState S.mirror S).InBox m B → 0 < S.u → S.u < 3 * S.sound →
      (∀ p > (6 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        mirrorNorm p f₀ < ⊤ → mirrorEnt f₀ (agedGas S.mirror S t₀) < ⊤ →
          ∃ f : ℝ → Phase → ℝ, IsMirrorSolutionEps 1 p t₀ f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsMirrorSolutionEps 1 p t₀ g f₀ →
              ∀ t ≥ t₀, g t =ᵐ[volume.restrict aboveMirror] f t) ∧
            (∃ W : ℝ, ∀ t ≥ t₀, mirrorNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => mirrorNorm p (fun z => f t z - waveGas S.mirror S t z)) atTop (𝓝 0) ∧
            ∀ t ≥ t₀, 0 < t → mirrorEnt (f t) (waveGas S.mirror S t) ≤
              ENNReal.ofReal C * (mirrorEnt f₀ (agedGas S.mirror S t₀) + 1)) ∧
      ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        mirrorNorm p f₀ < ⊤ → mirrorEnt f₀ (fun z => S.gas z.2) < ⊤ →
          ∃ f : ℝ → Phase → ℝ, IsMirrorSolutionEps ε p 0 f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsMirrorSolutionEps ε p 0 g f₀ →
              ∀ t ≥ 0, g t =ᵐ[volume.restrict aboveMirror] f t) ∧
            ∀ t ≥ 0, mirrorEnt (f t) (agedGas S.mirror S t) ≤
              ENNReal.ofReal C * (mirrorEnt f₀ (fun z => S.gas z.2) + ENNReal.ofReal ε) := by
  obtain ⟨A, hA⟩ := age_theorem H (B := B) hm
  obtain ⟨D, hD⟩ := limit_waves H (B := B) hm
  refine ⟨2 * max A D, ?_⟩
  intro S hS hM hu hu'
  obtain ⟨hρ, hθ⟩ := tm_box_pos hm hS
  have hLR := mirror_connected_two hρ hθ hu hu'
  have hL := mirror_box hS
  constructor
  · intro p hp t₀ ht₀ f₀ hf₀ h0 hn he
    obtain ⟨heq, hnorm, _, _⟩ := foldExt_bounds hρ hθ hu hu' p t₀ ht₀ f₀
    have hn' : phaseNorm p (foldExt f₀) < ⊤ := hnorm.trans_lt hn
    have he' : relEnt (foldExt f₀) (agedGas S.mirror S t₀) < ⊤ :=
      heq.trans_lt (tm_double_finite he)
    obtain ⟨f, hf, huniq, ⟨W, hW⟩, hconv, hent⟩ :=
      hA S.mirror S hLR hL hS hM p hp t₀ ht₀ (foldExt f₀)
        (tm_fold_meas hf₀) (tm_fold_nonneg h0) hn' he'
    obtain ⟨hmf, hmu⟩ := tm_transfer zero_lt_one hp hf₀ h0 hf huniq
    refine ⟨f, hmf, hmu, ⟨W, ?_⟩, tendsto_mirror hconv, ?_⟩
    · intro t ht
      exact (mirrorNorm_le p (f t)).trans (hW t ht)
    · intro t ht ht'
      have h := hent t ht ht'
      rw [heq] at h
      exact tm_ent_bound (le_max_left A D) (tm_mirror_ent_le _ _) h
  · intro p hp ε hε f₀ hf₀ h0 hn he
    obtain ⟨heq, hnorm, _, he0⟩ := foldExt_bounds hρ hθ hu hu' p 0 le_rfl f₀
    rw [he0] at heq
    have hn' : phaseNorm p (foldExt f₀) < ⊤ := hnorm.trans_lt hn
    have he' : relEnt (foldExt f₀) (agedGas S.mirror S 0) < ⊤ :=
      heq.trans_lt (tm_double_finite he)
    obtain ⟨f, hf, huniq, hent⟩ :=
      hD S.mirror S hLR hL hS hM p hp ε hε (foldExt f₀)
        (tm_fold_meas hf₀) (tm_fold_nonneg h0) hn' he'
    obtain ⟨hmf, hmu⟩ := tm_transfer hε.1 hp hf₀ h0 hf huniq
    refine ⟨f, hmf, hmu, ?_⟩
    intro t ht
    have h := hent t ht
    rw [heq] at h
    exact tm_ent_bound (le_max_right A D) (tm_mirror_ent_le _ _) h

private lemma tm_wave_box {L R : State} (hLR : RarefactionConnected L R) :
    ∃ m B : ℝ, 0 < m ∧ L.InBox m B ∧ R.InBox m B ∧ (midState L R).InBox m B := by
  have hp : 0 < L.ρ ∧ 0 < L.θ ∧ 0 < R.ρ ∧ 0 < R.θ ∧ 0 < midSound L R := by
    cases hLR
    simp only [midSound] at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨hρL, hθL, hρR, hθR, hc⟩ := hp
  have hcL : 0 < L.sound := by
    unfold State.sound
    positivity
  have hcR : 0 < R.sound := by
    unfold State.sound
    positivity
  let M := midState L R
  have hρM : 0 < M.ρ := by
    simp only [M, midState, isentropic]
    positivity
  have hθM : 0 < M.θ := by
    simp only [M, midState, isentropic]
    positivity
  let lower (S : State) := min S.ρ S.θ
  let upper (S : State) := max S.ρ (max |S.u| S.θ)
  refine ⟨min (lower L) (min (lower R) (lower M)),
    max (upper L) (max (upper R) (upper M)), ?_, ?_⟩
  · unfold lower
    positivity
  · simp [State.InBox, lower, upper, M, min_le_iff, le_max_iff]

private lemma tm_aged_scale_zero {ε : ℝ} (hε : 0 < ε) (L R : State) :
    mfpAt ε (agedGas L R 0) = agedGas L R 0 := by
  funext z
  simpa only [mfp, mfpAt, mul_zero] using agedGas_units hε L R 0 z

private lemma tm_wave_scale {ε : ℝ} (hε : 0 < ε) (L R : State) {t : ℝ} (ht : 0 < t) :
    mfpAt ε (waveGas L R (ε * t)) = waveGas L R t := by
  rw [← tm_aged_pos L R (mul_pos hε ht), ← tm_aged_pos L R ht]
  funext z
  exact agedGas_units hε L R t z

private lemma tm_entropy_scale_finite {ε : ℝ} (hε : 0 < ε) {L R : State} {f₀ : Phase → ℝ}
    (he : relEnt f₀ (agedGas L R 0) < ⊤) :
    relEnt (mfpAt ε f₀) (agedGas L R 0) < ⊤ := by
  have h := relEnt_mfpAt hε f₀ (agedGas L R 0)
  rw [tm_aged_scale_zero hε] at h
  apply lt_top_iff_ne_top.mpr
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne'] at h
  exact he.ne h.symm

private lemma tm_div_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ => t / ε) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop (b * ε)] with t ht
  exact (le_div_iff₀ hε).mpr ht

private lemma tm_scaled_difference {ε p : ℝ} (hε : 0 < ε) (L R : State)
    (f : ℝ → Phase → ℝ) {t : ℝ} (ht : 0 < t) :
    phaseNorm p (fun z => f t z - waveGas L R t z) =
      phaseNorm p (fun z => mfp ε f (t / ε) z - waveGas L R (t / ε) z) := by
  have hcancel : ε * (t / ε) = t := by field_simp
  have hw := tm_wave_scale hε L R (div_pos ht hε)
  rw [hcancel] at hw
  rw [← phaseNorm_mfpAt hε p (fun z => f t z - waveGas L R t z)]
  rw [mfp_eq, hcancel, ← hw]
  rfl

/-- **Corollary 11.2 (ii)** for the rarefaction waves, `corollary_11_2_waves` in Theorems.lean. -/
theorem converge_waves (H : CitedInputs) {p ε : ℝ} (hp : 6 < p) (hε : ε ∈ Ioc (0 : ℝ) 1) {L R : State}
    (hLR : RarefactionConnected L R) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤) (he : relEnt f₀ (agedGas L R 0) < ⊤) (hf : IsSolution ε p 0 (Ici 0) f f₀) :
    (∃ W : ℝ, ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
      Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) := by
  obtain ⟨m, B, hmp, hL, hR, hM⟩ := tm_wave_box hLR
  obtain ⟨C, hC⟩ := age_theorem H (B := B) hmp
  have hn' : phaseNorm p (mfpAt ε f₀) < ⊤ := by
    rwa [phaseNorm_mfpAt hε.1]
  have he' := tm_entropy_scale_finite hε.1 he
  have h0' : ∀ z, 0 ≤ mfpAt ε f₀ z := fun z => h0 _
  obtain ⟨g, hg, hu, ⟨W, hW⟩, hconv, _⟩ :=
    hC L R hLR hL hR hM p hp 0 le_rfl (mfpAt ε f₀)
      (measurable_mfpAt hm) h0' hn' he'
  have hsol := (isSolution_mfp_Ici hε.1).mp hf
  have heq := hu (mfp ε f) hsol
  constructor
  · refine ⟨W, ?_⟩
    intro t ht
    have ht' := div_nonneg ht hε.1.le
    have heq' := tm_phase_congr (p := p) (heq (t / ε) ht')
    have hcancel : ε * (t / ε) = t := by
      have := hε.1
      field_simp
    rw [mfp_eq, phaseNorm_mfpAt hε.1, hcancel] at heq'
    exact heq'.trans_le (hW _ ht')
  · have hc := hconv.comp (tm_div_atTop hε.1)
    apply hc.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change phaseNorm p (fun z => g (t / ε) z - waveGas L R (t / ε) z) =
      phaseNorm p (fun z => f t z - waveGas L R t z)
    rw [tm_scaled_difference hε.1 L R f ht]
    apply tm_phase_congr
    filter_upwards [heq (t / ε) (div_pos ht hε.1).le] with z hz
    rw [hz]

private lemma tm_flow_ident (H : CitedInputs) {L₀ m B : ℝ} {C : ℕ → ℝ}
    {U V : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : ∀ T > 0, ∃ L : ℝ, IsSmoothFlow T L U)
    (hV : IsExpandingFlow L₀ m B C (U 0) V G X) :
    ∀ t ≥ 0, U t = V t := by
  intro t ht
  obtain ⟨L, hL⟩ := hU (t + 1) (by linarith)
  obtain ⟨M, hM⟩ := hV.flow (t + 1) (by linarith)
  exact smooth_flow_unique H hL hM hV.init.symm t ⟨ht, by linarith⟩

private lemma tm_velocity_comparison {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ D ≥ (0 : ℝ), ∀ (S S' : State) (g : Vec3 → ℝ),
      S.InBox m B → S'.InBox m B → Measurable g → (∀ v, 0 ≤ g v) →
        (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S'.gas v))) ≤
          ENNReal.ofReal D * (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) +
            ENNReal.ofReal (D * stateDist S S' ^ 2) := by
  obtain ⟨C, hC, h⟩ := change_reference hm hB
  exact ⟨C, by linarith, fun S S' g hS hS' hg hg0 => (h S S' g hS hS' hg hg0).1⟩

private lemma tm_flow_jump_finite {L₀ m B : ℝ} {C : ℕ → ℝ}
    {S : ℝ → State} {V : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hV : IsExpandingFlow L₀ m B C S V G X)
    {f₀ : Phase → ℝ} (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (he : relEnt f₀ (flowGas V 0) < ⊤) :
    relEnt f₀ (agedGas (S (-L₀)) (S L₀) 0) < ⊤ := by
  obtain ⟨D, hD, hcomp⟩ := tm_velocity_comparison hV.m_pos hV.one_le_B
  obtain ⟨A, _, hA, _⟩ := flow_near_wave hS hV
  let J : ℝ → State := fun x => if x < 0 then S (-L₀) else S L₀
  let d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (stateDist (V 0 x) (J x) ^ 2)
  let e (g : Phase → ℝ) (x : ℝ) :=
    ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (f₀ (x, v)) (g (x, v)))
  have hd : (∫⁻ x, d x) < ⊤ := lt_of_le_of_lt hA ENNReal.ofReal_lt_top
  have hb (x : ℝ) : (S x).InBox m B := by
    rw [← hV.init]
    exact hV.box 0 le_rfl x
  have hJ (x : ℝ) : (J x).InBox m B := by
    unfold J
    split <;> exact hb _
  have hj (x : ℝ) (v : Vec3) :
      jumpGas (S (-L₀)) (S L₀) (x, v) = (J x).gas v := by
    simp only [jumpGas, J]
    split <;> rfl
  have hflow : Measurable (flowGas V 0) := by
    have hρ : Measurable (fun z : Phase => (S z.1).ρ) :=
      hS.smooth_ρ.continuous.measurable.comp measurable_fst
    have hu : Measurable (fun z : Phase => (S z.1).u) :=
      hS.smooth_u.continuous.measurable.comp measurable_fst
    have hθ : Measurable (fun z : Phase => (S z.1).θ) :=
      hS.smooth_θ.continuous.measurable.comp measurable_fst
    have hgas : flowGas V 0 = fun z => Real.exp (wExp (S z.1) z.2) := by
      funext z
      rw [flowGas, hV.init]
      exact weak_gas_eq (hS.pos z.1).1 (hS.pos z.1).2 z.2
    rw [hgas]
    unfold wExp
    fun_prop
  have hden (g : Phase → ℝ) (hg : Measurable g) :
      Measurable (fun z => ENNReal.ofReal (relDensity (f₀ z) (g z))) := by
    unfold relDensity
    fun_prop
  have heq (g : Phase → ℝ) (hg : Measurable g) :
      relEnt f₀ g = ∫⁻ x, e g x := by
    exact lintegral_prod _ (hden g hg).aemeasurable
  have hem : Measurable (e (flowGas V 0)) := by
    exact (hden _ hflow).lintegral_prod_right'
  have hpt (x : ℝ) :
      e (jumpGas (S (-L₀)) (S L₀)) x ≤
        ENNReal.ofReal D * (e (flowGas V 0) x + d x) := by
    have hfx : Measurable (fun v : Vec3 => f₀ (x, v)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have h := hcomp (V 0 x) (J x) (fun v => f₀ (x, v))
      (hV.box 0 le_rfl x) (hJ x) hfx (fun v => h0 (x, v))
    simp only [e, hj, flowGas, d]
    rw [mul_add, ← ENNReal.ofReal_mul hD]
    exact h
  rw [heq _ hflow] at he
  rw [tm_aged_zero, heq _ (weak_jump_measurable _ _)]
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hem]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨he, hd⟩)

private lemma tm_flow_approach {p L₀ m B : ℝ} {C : ℕ → ℝ}
    {S : ℝ → State} {V : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hp : 6 < p) (hV : IsExpandingFlow L₀ m B C S V G X) :
    Tendsto (fun t => phaseNorm p
      (fun z => waveGas (S (-L₀)) (S L₀) t z - flowGas V t z)) atTop (𝓝 0) := by
  have hm := hV.m_pos
  have hB := hV.one_le_B
  obtain ⟨K, hK, hlip⟩ :=
    weak_gas_lip (p := p) (m := m / 2) (B := B + m / 2)
      (by linarith) (by linarith) (by linarith)
  have hc : Tendsto (fun t : ℝ => C 0 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hk : Tendsto (fun t : ℝ => K * (C 0 / t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hc.const_mul K
  have htend : Tendsto (fun t : ℝ => ENNReal.ofReal (K * (C 0 / t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htend (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hc.eventually (gt_mem_nhds (show (0 : ℝ) < m / 2 by linarith))] with t ht hsmall
  apply weak_phase_le
  intro z
  have hd := (hV.late t ht z.1).1
  have hv := hV.box t (by linarith) z.1
  have hw := weak_box (B' := B + m / 2) hv hd hsmall.le
    (by linarith)
  have hv' : (V t z.1).InBox (m / 2) (B + m / 2) := by
    apply weak_box (δ := 0) hv
    · simp [stateDist]
    · linarith
    · linarith
  change ang z.2 ^ p * |(centeredWave (S (-L₀)) (S L₀) (z.1 / t)).gas z.2 -
    (V t z.1).gas z.2| ≤ K * (C 0 / t)
  rw [abs_sub_comm]
  exact (hlip _ _ hv' hw z.2).trans (mul_le_mul_of_nonneg_left hd hK)

private lemma tm_converge_triangle {p : ℝ} {f g k : ℝ → Phase → ℝ}
    (h₁ : Tendsto (fun t => phaseNorm p (fun z => f t z - g t z)) atTop (𝓝 0))
    (h₂ : Tendsto (fun t => phaseNorm p (fun z => g t z - k t z)) atTop (𝓝 0)) :
    Tendsto (fun t => phaseNorm p (fun z => f t z - k t z)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun t => phaseNorm p (fun z => f t z - g t z) +
      phaseNorm p (fun z => g t z - k t z)) atTop (𝓝 0) := by
    simpa only [zero_add] using h₁.add h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall fun t => weak_phase_triangle (f t) (g t) (k t))

/-- **Corollary 11.2 (ii)** for an expanding flow, `corollary_11_2_flow` in Theorems.lean. -/
theorem converge_flow (H : CitedInputs) {p ε L₀ : ℝ} (hp : 6 < p) (hε : ε ∈ Ioc (0 : ℝ) 1) {U : ℝ → ℝ → State}
    (hS : IsExpandingDatum L₀ (U 0)) (hU : ∀ T > 0, ∃ L : ℝ, IsSmoothFlow T L U) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hm : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hn : phaseNorm p f₀ < ⊤) (he : relEnt f₀ (flowGas U 0) < ⊤)
    (hf : IsSolution ε p 0 (Ici 0) f f₀) :
    (∃ W : ℝ, ∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
      Tendsto (fun t => phaseNorm p (fun z => f t z - flowGas U t z)) atTop (𝓝 0) := by
  obtain ⟨m, B, C, V, G, X, hV⟩ := expanding_flow_exists hS
  have hident := tm_flow_ident H hU hV
  have he' : relEnt f₀ (flowGas V 0) < ⊤ := by
    have hgas : flowGas V 0 = flowGas U 0 := by
      funext z
      simp only [flowGas, hV.init]
    rwa [hgas]
  have hj := tm_flow_jump_finite hS hV hm h0 he'
  obtain ⟨hW, hw⟩ := converge_waves H hp hε hV.conn hm h0 hn hj hf
  refine ⟨hW, ?_⟩
  have hc := tm_converge_triangle hw (tm_flow_approach hp hV)
  apply hc.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [flowGas, hident t ht]

end GasFollowsEuler
