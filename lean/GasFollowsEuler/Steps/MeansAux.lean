-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import BoltzmannRelaxation.Proofs.PartB_L1

public import Mathlib.Analysis.Real.Pi.Bounds

public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: Maxwellians and their parameters

The parameters of the local Maxwellian of a bounded gas lie in a set that is compact up to vacuum, and two Maxwellians that are
equal on a plane `v₁ = α` have the same temperature and the same mean velocity in the directions of the plane.
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- Density, mean velocity and temperature. -/
abbrev Par := ℝ × Vec3 × ℝ

/-- The Maxwellian with the parameters `z`. -/
noncomputable def mx (z : Par) (v : Vec3) : ℝ := maxwellian z.1 z.2.1 z.2.2 v

/-- The parameters of `g`. -/
noncomputable def par (g : Vec3 → ℝ) : Par := (dens g, meanV g, tempV g)

/-- The bounds for the parameters of a function with a bound for its norm. -/
structure Adm (C : ℝ) (z : Par) : Prop where
  ρ0 : 0 ≤ z.1
  ρC : z.1 ≤ C
  UC : z.1 * ‖z.2.1‖ ≤ C
  θ0 : 0 ≤ z.2.2
  θC : z.1 * z.2.2 ≤ C
  low : z.1 ≤ C * Real.sqrt z.2.2 ^ 3

lemma Adm.θ_pos {C : ℝ} {z : Par} (h : Adm C z) (hρ : 0 < z.1) : 0 < z.2.2 := by
  rcases h.θ0.eq_or_lt with h0 | h0
  · have := h.low
    rw [← h0] at this
    simp at this
    linarith
  · exact h0

lemma isClosed_adm (C : ℝ) : IsClosed {z : Par | Adm C z} := by
  have : {z : Par | Adm C z} = {z : Par | 0 ≤ z.1} ∩ {z | z.1 ≤ C} ∩ {z | z.1 * ‖z.2.1‖ ≤ C} ∩ {z | 0 ≤ z.2.2} ∩
      {z | z.1 * z.2.2 ≤ C} ∩ {z | z.1 ≤ C * Real.sqrt z.2.2 ^ 3} := by
    ext z
    simp only [mem_setOf_eq, mem_inter_iff]
    exact ⟨fun h => ⟨⟨⟨⟨⟨h.1, h.2⟩, h.3⟩, h.4⟩, h.5⟩, h.6⟩, fun h => ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩⟩
  rw [this]
  refine ((((?_ : IsClosed _).inter ?_).inter ?_).inter ?_).inter ?_ |>.inter ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

lemma mx_nonneg {z : Par} (h : 0 ≤ z.1) (h' : 0 ≤ z.2.2) (v : Vec3) : 0 ≤ mx z v := by
  unfold mx maxwellian; positivity

lemma mx_pos {z : Par} (h : 0 < z.1) (h' : 0 < z.2.2) (v : Vec3) : 0 < mx z v := maxwellian_pos h h' _ _

lemma continuous_mx (z : Par) : Continuous (mx z) := by
  unfold mx maxwellian; fun_prop

lemma tendsto_mx {z : ℕ → Par} {z' : Par} (h : Tendsto z atTop (𝓝 z')) (hθ : 0 < z'.2.2) (v : Vec3) :
    Tendsto (fun n => mx (z n) v) atTop (𝓝 (mx z' v)) := by
  have hc : ContinuousAt (fun z : Par => mx z v) z' := by
    unfold mx maxwellian
    have h1 : 2 * Real.pi * z'.2.2 ≠ 0 := by positivity
    have h2 : 2 * z'.2.2 ≠ 0 := by positivity
    refine (continuousAt_fst.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inl h1))).mul ?_
    refine Real.continuous_exp.continuousAt.comp ?_
    exact ContinuousAt.div (by fun_prop) (by fun_prop) h2
  exact hc.tendsto.comp h

/-- The values of a Maxwellian of low temperature are small away from its mean velocity. -/
lemma mx_le_of_dist {C δ : ℝ} {z : Par} (h : Adm C z) (hδ : 0 < δ) {v : Vec3} (hv : δ ≤ ‖v - z.2.1‖ ^ 2) :
    mx z v ≤ C * (2 * z.2.2 / δ) := by
  have hC : 0 ≤ C := h.ρ0.trans h.ρC
  rcases h.θ0.eq_or_lt with h0 | h0
  · unfold mx maxwellian
    rw [← h0]
    simp [Real.zero_rpow (by norm_num : (-(3:ℝ)/2) ≠ 0)]
  · unfold mx maxwellian
    set θ := z.2.2
    have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr h0
    have h1 : Real.sqrt θ ^ 3 * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ 1 := by
      have e1 : Real.sqrt θ ^ 3 = θ ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
      rw [e1, Real.mul_rpow (by positivity) h0.le, neg_div]
      have e2 : θ ^ ((3 : ℝ) / 2) * ((2 * Real.pi) ^ (-((3 : ℝ) / 2)) * θ ^ (-((3 : ℝ) / 2))) = (2 * Real.pi) ^ (-((3 : ℝ) / 2)) := by
        rw [Real.rpow_neg h0.le]
        field_simp
      rw [e2]
      refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
      nlinarith [Real.pi_gt_three]
    have h2 : z.1 * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ C := by
      calc z.1 * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ (C * Real.sqrt θ ^ 3) * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) := by
            gcongr; exact h.low
        _ = C * (Real.sqrt θ ^ 3 * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)) := by ring
        _ ≤ C * 1 := by gcongr
        _ = C := mul_one C
    have h3 : Real.exp (-‖v - z.2.1‖ ^ 2 / (2 * θ)) ≤ 2 * θ / δ := by
      have hx : 0 < δ / (2 * θ) := by positivity
      have e3 : Real.exp (-‖v - z.2.1‖ ^ 2 / (2 * θ)) ≤ Real.exp (-(δ / (2 * θ))) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        exact neg_le_neg (by gcongr)
      refine e3.trans ?_
      rw [Real.exp_neg]
      have e4 : δ / (2 * θ) ≤ Real.exp (δ / (2 * θ)) := by linarith [Real.add_one_le_exp (δ / (2 * θ))]
      calc (Real.exp (δ / (2 * θ)))⁻¹ ≤ (δ / (2 * θ))⁻¹ := inv_anti₀ hx e4
        _ = 2 * θ / δ := by rw [inv_div]
    exact mul_le_mul h2 h3 (Real.exp_pos _).le hC

/-- A sequence of parameters has a subsequence that converges to the parameters of a gas, or the values of the Maxwellians tend
to zero at all velocities with at most one exception. -/
lemma par_compact {C : ℝ} {z : ℕ → Par} (h : ∀ n, Adm C (z n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ U₀ : Vec3, ∀ v ≠ U₀, Tendsto (fun n => mx (z (φ n)) v) atTop (𝓝 0)) ∨
        ∃ z' : Par, 0 < z'.1 ∧ 0 < z'.2.2 ∧ Adm C z' ∧ Tendsto (fun n => z (φ n)) atTop (𝓝 z')) := by
  have hC : 0 ≤ C := (h 0).ρ0.trans (h 0).ρC
  by_cases hpos : ∃ c > 0, ∃ᶠ n in atTop, c ≤ (z n).1
  · obtain ⟨c, hc, hfr⟩ := hpos
    let s : Set Par := {w : Par | Adm C w} ∩ {w : Par | c ≤ w.1}
    have hs : Bornology.IsBounded s := by
      refine (Metric.isBounded_closedBall (x := (0 : Par)) (r := C + C / c)).subset ?_
      intro w ⟨hw, hcw⟩
      replace hw : Adm C w := hw
      replace hcw : c ≤ w.1 := hcw
      have hw1 : 0 < w.1 := hc.trans_le hcw
      have hq : 0 ≤ C / c := by positivity
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
      refine max_le ?_ (max_le ?_ ?_)
      · rw [Real.norm_of_nonneg hw.ρ0]; linarith [hw.ρC]
      · have : ‖w.2.1‖ ≤ C / c := by
          rw [le_div_iff₀ hc]
          nlinarith [hw.UC, norm_nonneg w.2.1]
        linarith
      · rw [Real.norm_of_nonneg hw.θ0]
        have : w.2.2 ≤ C / c := by
          rw [le_div_iff₀ hc]
          nlinarith [hw.θC, hw.θ0]
        linarith
    obtain ⟨z', hz', φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded hs (x := z) (hfr.mono fun n hn => ⟨h n, hn⟩)
    have hcl2 : IsClosed {w : Par | c ≤ w.1} := isClosed_le continuous_const continuous_fst
    have hcl : IsClosed s := (isClosed_adm C).inter hcl2
    rw [hcl.closure_eq] at hz'
    have h1 : 0 < z'.1 := hc.trans_le hz'.2
    exact ⟨φ, hφ, Or.inr ⟨z', h1, hz'.1.θ_pos h1, hz'.1, hlim⟩⟩
  · push Not at hpos
    have hρ : Tendsto (fun n => (z n).1) atTop (𝓝 0) := by
      rw [tendsto_order]
      refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (h n).ρ0, fun a ha => ?_⟩
      have := hpos a ha
      simpa [Filter.not_frequently] using this
    by_cases hth : ∃ c > 0, ∃ᶠ n in atTop, c ≤ (z n).2.2
    · obtain ⟨c, hc, hfr⟩ := hth
      obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop hfr
      refine ⟨φ, hφ, Or.inl ⟨0, fun v _ => ?_⟩⟩
      have hlim : Tendsto (fun n => (z (φ n)).1 * (2 * Real.pi * c) ^ (-(3 : ℝ) / 2)) atTop (𝓝 0) := by
        simpa using (hρ.comp hφ.tendsto_atTop).mul_const ((2 * Real.pi * c) ^ (-(3 : ℝ) / 2))
      refine squeeze_zero (fun n => mx_nonneg (h _).ρ0 (h _).θ0 v) (fun n => ?_) hlim
      unfold mx maxwellian
      have h1 : Real.exp (-‖v - (z (φ n)).2.1‖ ^ 2 / (2 * (z (φ n)).2.2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := (h (φ n)).θ0
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (v - (z (φ n)).2.1)]) (by positivity)
      have h2 : (2 * Real.pi * (z (φ n)).2.2) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * c) ^ (-(3 : ℝ) / 2) := by
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        gcongr
        exact hφc n
      have h3 := (h (φ n)).ρ0
      calc _ ≤ (z (φ n)).1 * (2 * Real.pi * c) ^ (-(3 : ℝ) / 2) * 1 := by gcongr
        _ = _ := mul_one _
    · push Not at hth
      have hθ : Tendsto (fun n => (z n).2.2) atTop (𝓝 0) := by
        rw [tendsto_order]
        refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (h n).θ0, fun a ha => ?_⟩
        have := hth a ha
        simpa [Filter.not_frequently] using this
      have key : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (v : Vec3) (δ : ℝ), 0 < δ →
          (∀ᶠ n in atTop, δ ≤ ‖v - (z (φ n)).2.1‖ ^ 2) → Tendsto (fun n => mx (z (φ n)) v) atTop (𝓝 0) := by
        intro φ hφ v δ hδ hev
        have hlim : Tendsto (fun n => C * (2 * (z (φ n)).2.2 / δ)) atTop (𝓝 0) := by
          simpa using (((hθ.comp hφ.tendsto_atTop).const_mul 2).div_const δ).const_mul C
        refine squeeze_zero' (Eventually.of_forall fun n => mx_nonneg (h _).ρ0 (h _).θ0 v) ?_ hlim
        filter_upwards [hev] with n hn
        exact mx_le_of_dist (h _) hδ hn
      by_cases hU : ∃ R : ℝ, ∃ᶠ n in atTop, ‖(z n).2.1‖ ≤ R
      · obtain ⟨R, hfr⟩ := hU
        obtain ⟨U₀, -, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded
          (Metric.isBounded_closedBall (x := (0 : Vec3)) (r := R)) (x := fun n => (z n).2.1)
          (hfr.mono fun n hn => by simpa using hn)
        refine ⟨φ, hφ, Or.inl ⟨U₀, fun v hv => ?_⟩⟩
        have hd : 0 < ‖v - U₀‖ ^ 2 := by
          have : 0 < ‖v - U₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
          positivity
        have hl : Tendsto (fun n => ‖v - (z (φ n)).2.1‖ ^ 2) atTop (𝓝 (‖v - U₀‖ ^ 2)) :=
          ((tendsto_const_nhds.sub hlim).norm).pow 2
        refine key φ hφ v (‖v - U₀‖ ^ 2 / 2) (by positivity) ?_
        filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hd))] with n hn using hn.le
      · push Not at hU
        refine ⟨id, strictMono_id, Or.inl ⟨0, fun v _ => key id strictMono_id v 1 one_pos ?_⟩⟩
        have := hU (‖v‖ + 1)
        filter_upwards [this] with n hn
        have h1 : 1 ≤ ‖v - (z n).2.1‖ := by
          have := norm_sub_norm_le (z n).2.1 v
          rw [norm_sub_rev] at this
          linarith
        simp only [id]
        nlinarith

/-- The value of a Maxwellian in the coordinates `(v₁, (v₂, v₃))`. -/
lemma mx_coord (z : Par) (α : ℝ) (q : ℝ × ℝ) :
    mx z (vec3EquivProd.symm (α, q)) = z.1 * (2 * Real.pi * z.2.2) ^ (-(3 : ℝ) / 2) *
      Real.exp (-((α - z.2.1 0) ^ 2 + (q.1 - z.2.1 1) ^ 2 + (q.2 - z.2.1 2) ^ 2) / (2 * z.2.2)) := by
  obtain ⟨h0, h1, h2⟩ := vec3EquivProd_symm_apply (α, q)
  unfold mx maxwellian
  rw [norm_sq_vec3]
  simp only [PiLp.sub_apply, h0, h1, h2]

/-- Two Maxwellians that are equal on a plane `v₁ = α`. -/
lemma slice_eq {z z' : Par} (hρ : 0 < z.1) (hθ : 0 < z.2.2) (hρ' : 0 < z'.1) (hθ' : 0 < z'.2.2) {α : ℝ}
    (h : ∀ᵐ q : ℝ × ℝ, mx z (vec3EquivProd.symm (α, q)) = mx z' (vec3EquivProd.symm (α, q))) :
    z.2.2 = z'.2.2 ∧ z.2.1 1 = z'.2.1 1 ∧ z.2.1 2 = z'.2.1 2 ∧
      2 * z.2.2 * (Real.log z.1 - Real.log z'.1) = (α - z.2.1 0) ^ 2 - (α - z'.2.1 0) ^ 2 := by
  have hall : ∀ q : ℝ × ℝ, mx z (vec3EquivProd.symm (α, q)) = mx z' (vec3EquivProd.symm (α, q)) := by
    have hc : ∀ w : Par, Continuous fun q : ℝ × ℝ => mx w (vec3EquivProd.symm (α, q)) := by
      intro w
      simp_rw [mx_coord]
      fun_prop
    exact fun q => congrFun ((hc z).ae_eq_iff_eq volume (hc z') |>.mp h) q
  obtain ⟨ρ, U, θ⟩ := z
  obtain ⟨ρ', U', θ'⟩ := z'
  simp only at hρ hθ hρ' hθ' ⊢
  have hlog : ∀ a b : ℝ, Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ)
      - ((α - U 0) ^ 2 + (a - U 1) ^ 2 + (b - U 2) ^ 2) / (2 * θ) = Real.log ρ' - 3 / 2 * Real.log (2 * Real.pi * θ')
      - ((α - U' 0) ^ 2 + (a - U' 1) ^ 2 + (b - U' 2) ^ 2) / (2 * θ') := by
    intro a b
    have h1 := congrArg Real.log (hall (a, b))
    rw [mx_coord, mx_coord] at h1
    simp only at h1
    have hl : ∀ {r t : ℝ} (x : ℝ), 0 < r → 0 < t →
        Real.log (r * (2 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp x) =
          Real.log r - 3 / 2 * Real.log (2 * Real.pi * t) + x := by
      intro r t x hr ht
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_exp]
      ring
    rw [hl _ hρ hθ, hl _ hρ' hθ'] at h1
    rw [neg_div, neg_div] at h1
    linarith
  -- second differences give the temperature
  have hinv : 1 / (2 * θ) = 1 / (2 * θ') := by
    have e0 := hlog 0 0
    have e1 := hlog 1 0
    have e2 := hlog (-1) 0
    have g1 : ∀ x : ℝ, x / (2 * θ) = x * (1 / (2 * θ)) := fun x => by ring
    have g2 : ∀ x : ℝ, x / (2 * θ') = x * (1 / (2 * θ')) := fun x => by ring
    rw [g1, g2] at e0 e1 e2
    generalize 1 / (2 * θ) = A at *
    generalize 1 / (2 * θ') = B at *
    linarith
  have hth : θ = θ' := by
    have h2 : (2 * θ) = 2 * θ' := by
      have := congrArg (fun x : ℝ => x⁻¹) hinv
      simpa using this
    linarith
  subst hth
  have hne : (2 * θ) ≠ 0 := by positivity
  have hq : ∀ a b : ℝ, 2 * θ * (Real.log ρ - Real.log ρ') =
      ((α - U 0) ^ 2 + (a - U 1) ^ 2 + (b - U 2) ^ 2) - ((α - U' 0) ^ 2 + (a - U' 1) ^ 2 + (b - U' 2) ^ 2) := by
    intro a b
    have e := hlog a b
    field_simp at e
    linarith
  have h1 : U 1 = U' 1 := by
    have e0 := hq 0 0
    have e1 := hq 1 0
    nlinarith
  have h2 : U 2 = U' 2 := by
    have e0 := hq 0 0
    have e1 := hq 0 1
    nlinarith
  refine ⟨rfl, h1, h2, ?_⟩
  have e0 := hq 0 0
  rw [h1, h2] at e0
  linarith

/-- The parameters are determined by the Maxwellian. -/
lemma par_unique {z z' : Par} (hρ : 0 < z.1) (hθ : 0 < z.2.2) (hρ' : 0 < z'.1) (hθ' : 0 < z'.2.2)
    (h : ∀ v, mx z v = mx z' v) : z = z' := by
  obtain ⟨h1, h2, h3, h4⟩ := slice_eq hρ hθ hρ' hθ' (α := 0) (Eventually.of_forall fun q => h _)
  obtain ⟨-, -, -, h5⟩ := slice_eq hρ hθ hρ' hθ' (α := 1) (Eventually.of_forall fun q => h _)
  have h0 : z.2.1 0 = z'.2.1 0 := by linarith
  rw [h0] at h4
  have hl : Real.log z.1 = Real.log z'.1 := by
    have : 2 * z.2.2 * (Real.log z.1 - Real.log z'.1) = 0 := by linarith
    have h6 : (2 * z.2.2) ≠ 0 := by positivity
    linarith [(mul_eq_zero.mp this).resolve_left h6]
  have hr : z.1 = z'.1 := Real.log_injOn_pos hρ hρ' hl
  refine Prod.ext hr (Prod.ext ?_ h1)
  ext i
  fin_cases i
  · exact h0
  · exact h2
  · exact h3

/-- Fatou's lemma for the distance of the square roots. -/
lemma fatou_sq {ε : ℝ≥0∞} {g N : ℕ → Vec3 → ℝ} {G M : Vec3 → ℝ} (hg : ∀ n, Measurable (g n)) (hN : ∀ n, Measurable (N n))
    (hgG : ∀ᵐ v, Tendsto (fun n => Real.sqrt (g n v)) atTop (𝓝 (Real.sqrt (G v))))
    (hNM : ∀ᵐ v, Tendsto (fun n => Real.sqrt (N n v)) atTop (𝓝 (Real.sqrt (M v))))
    (hε : ∃ᶠ n in atTop, (∫⁻ v, ENNReal.ofReal ((Real.sqrt (g n v) - Real.sqrt (N n v)) ^ 2)) ≤ ε) :
    (∫⁻ v, ENNReal.ofReal ((Real.sqrt (G v) - Real.sqrt (M v)) ^ 2)) ≤ ε := by
  obtain ⟨φ, hφ, hφε⟩ := extraction_of_frequently_atTop hε
  calc (∫⁻ v, ENNReal.ofReal ((Real.sqrt (G v) - Real.sqrt (M v)) ^ 2))
      ≤ ∫⁻ v, liminf (fun n => ENNReal.ofReal ((Real.sqrt (g (φ n) v) - Real.sqrt (N (φ n) v)) ^ 2)) atTop := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgG, hNM] with v h1 h2
        have h3 : Tendsto (fun n => ENNReal.ofReal ((Real.sqrt (g (φ n) v) - Real.sqrt (N (φ n) v)) ^ 2)) atTop
            (𝓝 (ENNReal.ofReal ((Real.sqrt (G v) - Real.sqrt (M v)) ^ 2))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp (((h1.sub h2).pow 2).comp hφ.tendsto_atTop)
        exact h3.liminf_eq.ge
    _ ≤ liminf (fun n => ∫⁻ v, ENNReal.ofReal ((Real.sqrt (g (φ n) v) - Real.sqrt (N (φ n) v)) ^ 2)) atTop := by
        refine lintegral_liminf_le fun n => ?_
        exact (((hg _).sqrt.sub (hN _).sqrt).pow_const 2).ennreal_ofReal
    _ ≤ ε := by
        refine (liminf_le_liminf (Eventually.of_forall hφε)).trans ?_
        simp

/-- The integral of a Maxwellian. -/
lemma lintegral_mx {z : Par} (hρ : 0 ≤ z.1) (hθ : 0 < z.2.2) : (∫⁻ v, ENNReal.ofReal (mx z v)) = ENNReal.ofReal z.1 := by
  have hi : Integrable (mx z) := by
    have h0 : Integrable (fun v : Vec3 => Real.exp (-(1 / (2 * z.2.2)) * ‖v‖ ^ 2)) volume :=
      integrable_exp_neg_mul_sq_vec3 (by positivity)
    have h1 := (h0.comp_sub_right z.2.1).const_mul (z.1 * (2 * Real.pi * z.2.2) ^ (-(3 : ℝ) / 2))
    refine h1.congr (Eventually.of_forall fun v => ?_)
    simp only [mx, maxwellian]
    congr 2; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => mx_nonneg hρ hθ.le v)]
  congr 1
  exact integral_maxwellian hθ _

/-- Maxwellians whose square roots converge in the mean to the one of `M` have converging parameters. -/
lemma par_tendsto {C : ℝ} {z : ℕ → Par} {zi : Par} (h : ∀ n, Adm C (z n)) (hρ : 0 < zi.1) (hθ : 0 < zi.2.2)
    {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (hd : ∀ n, (∫⁻ v, ENNReal.ofReal ((Real.sqrt (mx (z n) v) - Real.sqrt (mx zi v)) ^ 2)) ≤ ε n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => z (φ n)) atTop (𝓝 zi) := by
  obtain ⟨φ, hφ, hcase⟩ := par_compact h
  have hfat : ∀ G : Vec3 → ℝ, (∀ᵐ v, Tendsto (fun n => Real.sqrt (mx (z (φ n)) v)) atTop (𝓝 (Real.sqrt (G v)))) →
      (∫⁻ v, ENNReal.ofReal ((Real.sqrt (G v) - Real.sqrt (mx zi v)) ^ 2)) = 0 := by
    intro G hG
    refine le_antisymm (le_of_forall_pos_le_add fun e he => ?_) zero_le
    rw [zero_add]
    refine fatou_sq (g := fun n => mx (z (φ n))) (N := fun _ => mx zi) (fun n => (continuous_mx _).measurable)
      (fun n => (continuous_mx _).measurable) hG (Eventually.of_forall fun v => tendsto_const_nhds) ?_
    have h1 : ∀ᶠ n in atTop, ε (φ n) ≤ e := (hε.comp hφ.tendsto_atTop).eventually (ge_mem_nhds he)
    exact (h1.mono fun n hn => (hd _).trans hn).frequently
  refine ⟨φ, hφ, ?_⟩
  rcases hcase with ⟨U₀, hU⟩ | ⟨z', h1, h2, h3, h4⟩
  · exfalso
    have h5 := hfat (fun _ => 0) (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure Vec3)) U₀)] with v hv
      exact (Real.continuous_sqrt.tendsto _).comp (hU v hv))
    have h6 : (∫⁻ v, ENNReal.ofReal (mx zi v)) = 0 := by
      rw [← h5]
      refine lintegral_congr fun v => ?_
      congr 1
      rw [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt (mx_pos hρ hθ v).le]
    rw [lintegral_mx hρ.le hθ] at h6
    exact absurd h6 (by simpa using hρ)
  · have h5 := hfat (mx z') (Eventually.of_forall fun v => (Real.continuous_sqrt.tendsto _).comp (tendsto_mx h4 h2 v))
    have hm : Measurable fun v => ENNReal.ofReal ((Real.sqrt (mx z' v) - Real.sqrt (mx zi v)) ^ 2) :=
      (((continuous_mx _).measurable.sqrt.sub (continuous_mx _).measurable.sqrt).pow_const 2).ennreal_ofReal
    rw [lintegral_eq_zero_iff hm] at h5
    have h6 : mx z' =ᵐ[volume] mx zi := by
      filter_upwards [h5] with v hv
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hv
      have h7 : Real.sqrt (mx z' v) - Real.sqrt (mx zi v) = 0 := by nlinarith [sq_nonneg (Real.sqrt (mx z' v) - Real.sqrt (mx zi v))]
      exact (Real.sqrt_inj (mx_pos h1 h2 v).le (mx_pos hρ hθ v).le).mp (sub_eq_zero.mp h7)
    have h7 := ((continuous_mx z').ae_eq_iff_eq volume (continuous_mx zi)).mp h6
    rw [← par_unique h1 h2 hρ hθ (fun v => congrFun h7 v)]
    exact h4

end GasFollowsEuler.MeansAux
