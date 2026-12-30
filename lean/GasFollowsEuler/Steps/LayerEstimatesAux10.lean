-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux9

@[expose] public section

/-! # Tools for the initial layer, 10: one step of a fixed length near local equilibrium -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- What one step of the length `h` gives. The number `b` bounds the first differences of the datum, `n` the ones of the
order `N`, and `e` the distance to the local Maxwellian. -/
structure StepOut (p lam C₀ L₂ W ν C' : ℝ) (N : ℕ) (a h : ℝ) (g₀ : Phase → ℝ) (b n e : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  sol : IsSolution 1 p a (Icc a (a + h)) f g₀
  bdd : ∀ t ∈ Icc a (a + h), PB p W (f t)
  low : ∀ t ∈ Icc a (a + h), ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => f t (x, w)) v
  near : ∀ t ∈ Icc a (a + h), PB p (C₀ * e + C' * b) (fun z => f t z - LMz g₀ z)
  d1 : DB p 1 (f (a + h)) (C₀ * b + C' * n)
  dN : DB p N (f (a + h)) (Real.exp (L₂ * h) * n + C' * b ^ N)
  dev : PB p (C₀ * Real.exp (-lam * h) * e + C' * b) (fun z => f (a + h) z - LMz (f (a + h)) z)
  drift : PB p (C' * b) (fun z => LMz (f (a + h)) z - LMz g₀ z)

lemma pos_part_vb {p A : ℝ} {k : Vec3 → ℝ} (h : VB p A k) : VB p A (fun v => max (k v) 0) := by
  filter_upwards [h] with v hv
  refine le_trans ?_ hv
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

set_option maxHeartbeats 4000000 in
theorem onestep (H : CitedInputs) (HR : HomogeneousInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (hm1 : m ≤ 1) (hB : 1 ≤ B) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ C₀ ≥ (1 : ℝ), ∃ L₂ ≥ (1 : ℝ), ∃ W ≥ (1 : ℝ), ∃ ν > (0 : ℝ), ∀ T ≥ (1 : ℝ), ∀ N ≥ (3 : ℕ),
      ∃ ε₁ > (0 : ℝ), ∃ C' ≥ (1 : ℝ), ∀ (a h : ℝ), T ≤ h → h ≤ 2 * T → ∀ (S : ℝ → State) (g₀ : Phase → ℝ) (ε b n e : ℝ),
        (∀ x, (S x).InBox m B) → Measurable g₀ → (∀ z, 0 ≤ g₀ z) → PB p ε (fun z => g₀ z - (S z.1).gas z.2) → ε ≤ ε₁ →
        DB p 1 g₀ b → b ≤ ε₁ → DB p N g₀ n → PB p e (fun z => g₀ z - LMz g₀ z) → e ≤ ε₁ →
          ∃ f, StepOut p lam C₀ L₂ W ν C' N a h g₀ b n e f := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨CQ, hC⟩ := exists_QConst H hp
  have hC0 := hC.1
  obtain ⟨lam, hlam, r, hr, Cs, hCs, hstab⟩ := hom_stab H HR hp hm hm1 hB
  obtain ⟨KM, hKM, hKMb⟩ := mx_vb (p := p) hp0 hm hB
  set W₁ : ℝ := KM + 1 with hW₁
  set J₂ : ℝ := ∫ v : Vec3, ang v ^ (-(p - 2)) with hJ₂
  have hJ₂0 : 0 ≤ J₂ := integral_nonneg fun v => (Real.rpow_pos_of_pos (ang_pos v) _).le
  obtain ⟨ν, hν, hνb⟩ := nu_low hp (ρ₀ := m / 4) (A := W₁ + 1) (by linarith) (by linarith)
  obtain ⟨W', s₀, hloc⟩ := exists_Loc (p := p) (P := W₁ + 1) hp (by linarith)
  have hW' : W₁ + 1 ≤ W' := hloc.2.1
  obtain ⟨ℓ, CS, hLS⟩ := exists_LS H (p := p) (W := W') (ν := ν / 2) hp (by linarith) (by linarith)
  have hℓ := hLS.1
  have hCS := hLS.2.1
  obtain ⟨r', hr', CL₀, hCL₀, hLM⟩ := lm_lip hp (m := m / 2) (B := 2 * B) (by linarith) (by linarith) (by linarith)
  obtain ⟨CG, hCG, hG⟩ := gau_poly (bet_pos (by linarith : 0 < 2 * (2 * B))) hp0
  set CL : ℝ := CL₀ * CG with hCL
  have hCL0 : 0 < CL := by positivity
  have hLM' : ∀ (g g' : Vec3 → ℝ) (A d : ℝ), Measurable g → Measurable g' → VB p A g → VB p A g' → GBox (m / 2) (2 * B) g' →
      VB p d (fun v => g v - g' v) → d ≤ r' → ∀ v, |locMax g v - locMax g' v| ≤ CL * d * ang v ^ (-p) := by
    intro g g' A d h1 h2 h3 h4 h5 h6 h7 v
    have hd := h6.nonneg
    refine ((hLM g g' A d h1 h2 h3 h4 h5 h6 h7).2 v).trans ?_
    calc _ ≤ CL₀ * d * (CG * ang v ^ (-p)) := mul_le_mul_of_nonneg_left (hG v) (by positivity)
      _ = _ := by rw [hCL]; ring
  refine ⟨lam, hlam, 4 * Cs, by linarith, 4 * CS, by linarith, W₁ + 1, by linarith, ν, hν, ?_⟩
  intro T hT N hN
  set E : ℝ := CS * Real.exp (CS * (2 * T)) with hE
  have hE1 : 1 ≤ E := by
    have : 1 ≤ Real.exp (CS * (2 * T)) := Real.one_le_exp (by positivity)
    nlinarith
  have hE0 : 0 < E := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hCs0 : 0 < Cs := by linarith
  set η : ℝ := Cs / (2 * E * ℓ) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨Cη, hCη, hsec⟩ := Dn_second hN hη0
  obtain ⟨CN, hCN, hgrow⟩ := diff_growth hp hC hν hLS (show 2 ≤ N by omega) (2 * T)
  set C₁ : ℝ := E * ℓ with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set Kq : ℝ := E + C₁ + 2 * Cs with hKq
  have hKq0 : 0 < Kq := by positivity
  set Kb : ℝ := 2 * E * ℓ + Cs + (2 * C₁ + Cs) * J₂ * (4 / m) + 8 * E * CQ * Kq + (2 * C₁ + 2) / r' + 1 / r + 1 with hKb
  have t1 : 0 ≤ (2 * C₁ + Cs) * J₂ * (4 / m) := by positivity
  have t2 : 0 ≤ 8 * E * CQ * Kq := by positivity
  have t3 : 0 ≤ (2 * C₁ + 2) / r' := by positivity
  have t4 : 0 ≤ 1 / r := by positivity
  have t5 : 0 ≤ 2 * E * ℓ := by positivity
  have hKb0 : 0 < Kb := by positivity
  set ε₁ : ℝ := 1 / Kb with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hX : ∀ X, X ≤ Kb → X * ε₁ ≤ 1 := fun X hX => by
    rw [hε₁, mul_one_div, div_le_one hKb0]; exact hX
  have x1 : 2 * E * ℓ * ε₁ ≤ 1 := hX _ (by linarith)
  have x2 : Cs * ε₁ ≤ 1 := hX _ (by linarith)
  have x3 : (2 * C₁ + Cs) * J₂ * ε₁ ≤ m / 4 := by
    have := hX ((2 * C₁ + Cs) * J₂ * (4 / m)) (by linarith)
    have e : (2 * C₁ + Cs) * J₂ * ε₁ = ((2 * C₁ + Cs) * J₂ * (4 / m) * ε₁) * (m / 4) := by field_simp
    rw [e]; exact mul_le_of_le_one_left (by positivity) this
  have x4 : 8 * E * CQ * Kq * ε₁ ≤ 1 := hX _ (by linarith)
  have x5 : (2 * C₁ + 2) * ε₁ ≤ r' := by
    have := hX ((2 * C₁ + 2) / r') (by linarith)
    rw [div_mul_eq_mul_div, div_le_one hr'] at this; exact this
  have x6 : ε₁ ≤ r := by
    have := hX (1 / r) (by linarith)
    rw [div_mul_eq_mul_div, div_le_one hr, one_mul] at this; exact this
  have u1 : 0 < 2 * C₁ := by positivity
  have u2 : 0 < 2 * CL := by positivity
  have u3 : 0 < 2 * CL * C₁ := by positivity
  have u4 : 0 < 2 * E * ℓ * Cη := by positivity
  have u5 : 0 < CN * E ^ N := by positivity
  set C' : ℝ := 1 + 2 * C₁ + 2 * CL + 2 * CL * C₁ + 2 * E * ℓ * Cη + CN * E ^ N with hC'
  refine ⟨ε₁, hε₁0, C', by linarith, ?_⟩
  intro a h hTh hhT S g₀ ε b n e hS hg hg0 hgε hεε hb hbε hn he heε
  have hε0 := hgε.nonneg
  have hb0 := hb.nonneg
  have hn0 := hn.nonneg
  have he0 := he.nonneg
  have hh0 : 0 ≤ h := by linarith
  have hab : a ≤ a + h := by linarith
  have haa : a ∈ Icc a (a + h) := left_mem_Icc.mpr hab
  have hae : a + h ∈ Icc a (a + h) := right_mem_Icc.mpr hab
  have hEt : ∀ t ∈ Icc a (a + h), CS * Real.exp (CS * (t - a)) ≤ E := fun t ht => by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
  have hC₁b : 2 * (C₁ * b) ≤ 1 := by
    have : C₁ * b ≤ C₁ * ε₁ := mul_le_mul_of_nonneg_left hbε hC₁0.le
    rw [hC₁] at this ⊢; linarith
  -- the good centers
  have hYae : ∀ᵐ y : ℝ, VB p ε (fun v => g₀ (y, v) - (S y).gas v) ∧
      (∀ᵐ z : Phase, |g₀ z - g₀ (y, z.2)| ≤ (1 + |z.1 - y|) * b * ang z.2 ^ (-p)) ∧
      VB p e (fun v => g₀ (y, v) - locMax (fun v => g₀ (y, v)) v) := by
    filter_upwards [hgε.slice, center hg hb, he.slice] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  set Y : Set ℝ := {y | VB p ε (fun v => g₀ (y, v) - (S y).gas v) ∧
      (∀ᵐ z : Phase, |g₀ z - g₀ (y, z.2)| ≤ (1 + |z.1 - y|) * b * ang z.2 ^ (-p)) ∧
      VB p e (fun v => g₀ (y, v) - locMax (fun v => g₀ (y, v)) v)} with hY
  have hYd : Dense Y := dense_of_ae hYae
  have hgy : ∀ y, Measurable (fun v => g₀ (y, v)) := fun y => slc hg y
  -- the homogeneous solutions
  have hst : ∀ y, ∃ φ : ℝ → Vec3 → ℝ, y ∈ Y → GBox (m / 2) (2 * B) (fun v => g₀ (y, v)) ∧ HomV p φ (fun v => g₀ (y, v)) ∧
      (∀ t ≥ 0, VB p (Cs * ε) (fun v => φ t v - (S y).gas v)) ∧
      ∀ t ≥ 0, VB p (Cs * Real.exp (-lam * t) * e) (fun v => φ t v - locMax (fun v => g₀ (y, v)) v) := by
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨h1, h2, h3⟩ := hy
      obtain ⟨k1, _, φ, k3, k4, k5⟩ := hstab (S y) (fun v => g₀ (y, v)) ε (hS y) (hgy y) (fun v => hg0 _) h1 (hεε.trans x6)
      exact ⟨φ, fun _ => ⟨k1, k3, k4, k5 e (heε.trans x6) h3⟩⟩
    · exact ⟨fun _ _ => 0, fun hy' => absurd hy' hy⟩
  choose φ hφ using hst
  have hSb : ∀ y, VB p KM (S y).gas := fun y => hKMb _ _ _ (state_box (hS y))
  have hSm : ∀ y, Measurable (S y).gas := fun y => mx_meas _ _ _
  have hCε : Cs * ε ≤ 1 := (mul_le_mul_of_nonneg_left hεε hCs0.le).trans x2
  have hφb : ∀ y ∈ Y, ∀ t ≥ 0, VB p W₁ (φ y t) := fun y hy t ht =>
    (((hφ y hy).2.2.1 t ht).add (hSb y)).congr (Eventually.of_forall fun v => by ring) |>.mono (by linarith)
  have hgb : ∀ y ∈ Y, VB p W₁ (fun v => g₀ (y, v)) := fun y hy =>
    ((hy.1.add (hSb y)).congr (Eventually.of_forall fun v => by ring)).mono (by nlinarith)
  have hφp : ∀ y ∈ Y, ∀ t ≥ 0, dens (φ y t) = dens (fun v => g₀ (y, v)) ∧ meanV (φ y t) = meanV (fun v => g₀ (y, v)) ∧
      tempV (φ y t) = tempV (fun v => g₀ (y, v)) := fun y hy t ht => hom_params hp hC (hφ y hy).2.1 (hgy y) (hgb y hy) ht
  have hφd : ∀ y ∈ Y, ∀ t ≥ 0, m / 2 ≤ dens (φ y t) := fun y hy t ht => by
    rw [(hφp y hy t ht).1]; exact (hφ y hy).1.1
  have hφL : ∀ y ∈ Y, ∀ t ≥ 0, locMax (φ y t) = locMax (fun v => g₀ (y, v)) := fun y hy t ht => by
    obtain ⟨k1, k2, k3⟩ := hφp y hy t ht
    unfold locMax; rw [k1, k2, k3]
  have hφB : ∀ y ∈ Y, ∀ t ≥ 0, GBox (m / 2) (2 * B) (φ y t) := fun y hy t ht => by
    obtain ⟨k1, k2, k3⟩ := hφp y hy t ht
    unfold GBox; rw [k1, k2, k3]; exact (hφ y hy).1
  have hsub : ∀ t ∈ Icc a (a + h), 0 ≤ t - a := fun t ht => sub_nonneg.mpr ht.1
  -- the solution
  obtain ⟨f, hf, hfb, hfr⟩ := cont (r := fun y t z => φ y (t - a) z.2) (r₀ := fun y z => g₀ (y, z.2)) (δ := ℓ * b)
    hp hν hloc hLS hab hg hg0 hYd (fun y hy => ⟨homV_sol (hφ y hy).2.1, fun t ht => pb_vel.mpr (hφb y hy _ (hsub t ht)),
      fun t ht => Eventually.of_forall fun x v => hνb _ ((hφ y hy).2.1.cur _) (fun v => (hφ y hy).2.1.nonneg _ (hsub t ht) v)
        ((hφb y hy _ (hsub t ht)).mono (by linarith)) (by linarith [hφd y hy _ (hsub t ht)]) v⟩) (by positivity)
    (by
      have h1 := hEt (a + h) hae
      have h2 : CS * Real.exp (CS * (a + h - a)) * (ℓ * b) ≤ E * (ℓ * b) := mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : E * (ℓ * b) = C₁ * b := by rw [hC₁]; ring
      linarith)
    (fun y hy => by
      have h1 := om_ae hℓ hb0 hy.2.1
      refine h1.congr ?_
      have h2 := ae_vel.mpr (hφ y hy).2.1.init
      filter_upwards [h2] with z hz
      rw [sub_self, hz])
  have hfm := hf.meas
  have hfr' : ∀ y ∈ Y, ∀ t ∈ Icc a (a + h), PB p (C₁ * b) (fun z => om ℓ y z.1 * (f t z - φ y (t - a) z.2)) := fun y hy t ht =>
    (hfr y hy t ht).mono (by
      have h2 := mul_le_mul_of_nonneg_right (hEt t ht) (by positivity : 0 ≤ ℓ * b)
      rw [hC₁]; linarith)
  have hnear : ∀ y ∈ Y, ∀ t ∈ Icc a (a + h), ∀ᵐ z : Phase, |z.1 - y| ≤ 1 → |f t z - φ y (t - a) z.2| ≤ 2 * (C₁ * b) * ang z.2 ^ (-p) :=
    fun y hy t ht => near_of_om hℓ (hfr' y hy t ht)
  -- the collision frequency
  have hfν : ∀ t ∈ Icc a (a + h), ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => f t (x, w)) v := by
    intro t ht
    refine cover_x hYd fun y hy => ?_
    filter_upwards [slice_near (hnear y hy t ht), (hfb t ht).slice] with x h1 h2 h3
    have h4 := dens_near hp (slc (cur hfm t) x) ((hφ y hy).2.1.cur (t - a)) h2 ((hφb y hy _ (hsub t ht)).mono (by linarith)) (h1 h3)
    have h5 := hφd y hy _ (hsub t ht)
    have h6 : 2 * (C₁ * b) * J₂ ≤ m / 4 := by
      refine le_trans ?_ x3
      have k1 : 2 * (C₁ * b) ≤ (2 * C₁ + Cs) * ε₁ := by nlinarith
      calc _ ≤ (2 * C₁ + Cs) * ε₁ * J₂ := mul_le_mul_of_nonneg_right k1 hJ₂0
        _ = _ := by ring
    exact hνb _ (slc (cur hfm t) x) (fun v => hf.nonneg t ht _) h2 (by linarith)
  -- the first differences, a rough bound
  have hfa : f a =ᵐ[volume] g₀ := hf.init
  have hfW : ∀ t ∈ Icc a (a + h), PB p W' (f t) := fun t ht => (hfb t ht).mono hW'
  have hrough : ∀ t ∈ Icc a (a + h), ∀ s ∈ Icc (0 : ℝ) 1, PB p (E * b) (fun z => tr s (f t) z - f t z) := by
    intro t ht s hs
    have h1 : PB p b (fun z => (fun _ : ℝ => (1 : ℝ)) z.1 * (tr s (f a) z - f a z)) := by
      have h2 := (hb.congr hfa.symm).one hs
      exact h2.congr (Eventually.of_forall fun z => (one_mul _).symm)
    have h3 := cmp hp hν hLS hab (sol_tr hf s) hf (fun t ht => (hfW t ht).tr s) hfW hfν (one_ok ℓ hℓ) h1 t ht
    refine (h3.congr (Eventually.of_forall fun z => one_mul _)).mono (mul_le_mul_of_nonneg_right (hEt t ht) hb0)
  have hD1 : ∀ t ∈ Icc a (a + h), DB p 1 (f t) (E * b) := by
    intro t ht rs h1 h2
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp h1
    exact hrough t ht s (h2 s List.mem_cons_self)
  -- the high differences
  have hDN := hgrow a (a + h) hab (by linarith) f g₀ hf hfW hfν (E * b) n hD1 (hn.congr hfa.symm) (a + h) hae
  -- the second difference of the datum
  have hgbd : PB p (W₁ + 1) g₀ := (hfb a haa).congr hfa
  set D₂ : ℝ := Dn p 2 g₀ with hD₂
  have hD₂0 : 0 ≤ D₂ := Dn_nonneg _ _ _
  have hD₂s : DB p 2 g₀ D₂ := Dn_spec (DB.of_zero hgbd 2)
  have hD₂b : D₂ ≤ η * b + Cη * n := by
    refine (hsec p _ g₀ hgbd).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (Dn_le hb) hη0.le
    · exact mul_le_mul_of_nonneg_left (Dn_le hn) hCη.le
  -- the first differences at the end
  have hD1e : DB p 1 (f (a + h)) (4 * Cs * b + C' * n) := by
    intro rs h1 h2
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp h1
    have hs : s ∈ Icc (0 : ℝ) 1 := h2 s List.mem_cons_self
    change PB p _ (df s (f (a + h)))
    have hkm : Measurable (df s g₀) := df_meas hg s
    have hk1 : PB p b (df s g₀) := hb.one hs
    have hkY : ∀ᵐ y : ℝ, y ∈ Y ∧ VB p b (fun v => df s g₀ (y, v)) ∧
        ∀ᵐ z : Phase, |df s g₀ z - df s g₀ (y, z.2)| ≤ (1 + |z.1 - y|) * D₂ * ang z.2 ^ (-p) := by
      filter_upwards [hYae, hk1.slice, center hkm (hD₂s.dfs hs)] with y h1 h2 h3
      exact ⟨h1, h2, h3⟩
    refine cover (dense_of_ae hkY) fun y hy => ?_
    obtain ⟨hyY, hy1, hy2⟩ := hy
    set k : Vec3 → ℝ := fun v => df s g₀ (y, v) with hk
    have hkm' : Measurable k := slc hkm y
    -- the two homogeneous solutions
    have hpos := pos_part_vb hy1
    have hneg := pos_part_vb (hy1.smul (-1))
    have hSp : ∀ v, 0 ≤ (S y).gas v := fun v =>
      (maxwellian_pos (by have := (hS y).1; linarith) (by have := (hS y).2.2.2.1; linarith) _ _).le
    obtain ⟨_, _, Φ₁, hΦ₁, hΦ₁b, _⟩ := hstab (S y) (fun v => (S y).gas v + max (k v) 0) b (hS y)
      ((hSm y).add (hkm'.max measurable_const)) (fun v => add_nonneg (hSp v) (le_max_right _ _))
      (hpos.congr (Eventually.of_forall fun v => by ring)) (hbε.trans x6)
    obtain ⟨_, _, Φ₂, hΦ₂, hΦ₂b, _⟩ := hstab (S y) (fun v => (S y).gas v + max (-1 * k v) 0) b (hS y)
      ((hSm y).add ((hkm'.const_mul (-1)).max measurable_const)) (fun v => add_nonneg (hSp v) (le_max_right _ _))
      ((hneg.congr (Eventually.of_forall fun v => by ring)).mono (by rw [abs_neg, abs_one, one_mul])) (hbε.trans x6)
    have hA₁ : ∀ t ∈ Icc a (a + h), PB p (C₁ * b + Cs * ε) (fun z => om ℓ y z.1 * (f t z - (S y).gas z.2)) := by
      intro t ht
      have h3 := pb_vel.mpr ((hφ y hyY).2.2.1 (t - a) (hsub t ht))
      filter_upwards [hfr' y hyY t ht, h3] with z j1 j2
      obtain ⟨o1, o2⟩ := (om_ok hℓ y).1 z.1
      have e : om ℓ y z.1 * (f t z - (S y).gas z.2) = om ℓ y z.1 * (f t z - φ y (t - a) z.2) +
          om ℓ y z.1 * (φ y (t - a) z.2 - (S y).gas z.2) := by ring
      rw [e, add_mul]
      refine (abs_add_le _ _).trans (add_le_add j1 ?_)
      rw [abs_mul, abs_of_pos o1]
      exact (mul_le_of_le_one_left (abs_nonneg _) o2).trans j2
    have hA₄ : PB p (ℓ * D₂) (fun z => om ℓ y z.1 * (tr s (f a) z - f a z - (Φ₁ (a - a) z.2 - Φ₂ (a - a) z.2))) := by
      have h3 := om_ae hℓ hD₂0 hy2
      refine h3.congr ?_
      have h4 := ae_trans hfa s
      filter_upwards [hfa, h4, ae_vel.mpr hΦ₁.init, ae_vel.mpr hΦ₂.init] with z j1 j2 j3 j4
      have e1 : max (k z.2) 0 - max (-1 * k z.2) 0 = k z.2 := by
        rcases le_total 0 (k z.2) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      rw [sub_self, j3, j4, j1, show tr s (f a) z = g₀ (z.1 + s, z.2) from j2]
      have e2 : (S y).gas z.2 + max (k z.2) 0 - ((S y).gas z.2 + max (-1 * k z.2) 0) = k z.2 := by linarith
      rw [e2]; rfl
    have hfin := d1_lin hp hC hν hLS hab hf hfW hfν hΦ₁ hΦ₂ (hSm y) (hSb y) hΦ₁b hΦ₂b hA₁ (fun t ht => hrough t ht s hs) hA₄
      (a + h) hae
    have hn1 := near_of_om hℓ hfin
    have hh1 := pb_vel.mpr (hΦ₁b (a + h - a) (hsub _ hae))
    have hh2 := pb_vel.mpr (hΦ₂b (a + h - a) (hsub _ hae))
    filter_upwards [hn1, hh1, hh2] with z j1 j2 j3 hz
    have j1 := j1 hz
    have hT0 := tp_pos p z.2
    have e : df s (f (a + h)) z = (tr s (f (a + h)) z - f (a + h) z - (Φ₁ (a + h - a) z.2 - Φ₂ (a + h - a) z.2)) +
        ((Φ₁ (a + h - a) z.2 - (S y).gas z.2) - (Φ₂ (a + h - a) z.2 - (S y).gas z.2)) := by unfold df tr; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add j1 ((abs_sub _ _).trans (add_le_add j2 j3))).trans ?_)
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hT0.le
    -- the numbers
    have hq : C₁ * b + Cs * ε + E * b + Cs * b ≤ Kq * ε₁ := by
      have l1 := mul_le_mul_of_nonneg_left hbε hC₁0.le
      have l2 := mul_le_mul_of_nonneg_left hεε hCs0.le
      have l3 := mul_le_mul_of_nonneg_left hbε hE0.le
      have l4 := mul_le_mul_of_nonneg_left hbε hCs0.le
      rw [hKq]; linarith
    have hsum : ℓ * D₂ + 2 * (CQ * (C₁ * b + Cs * ε + E * b + Cs * b) * (2 * (Cs * b))) ≤
        ℓ * (η * b + Cη * n) + 2 * (CQ * (Kq * ε₁) * (2 * (Cs * b))) :=
      add_le_add (mul_le_mul_of_nonneg_left hD₂b hℓ0.le) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hC0) (by positivity)) (by norm_num))
    have hsum0 : 0 ≤ ℓ * (η * b + Cη * n) + 2 * (CQ * (Kq * ε₁) * (2 * (Cs * b))) := by positivity
    have hs1 : 2 * (CS * Real.exp (CS * (a + h - a)) * (ℓ * D₂ + 2 * (CQ * (C₁ * b + Cs * ε + E * b + Cs * b) * (2 * (Cs * b))))) ≤
        2 * (E * (ℓ * (η * b + Cη * n) + 2 * (CQ * (Kq * ε₁) * (2 * (Cs * b))))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (mul_le_mul_of_nonneg_right (hEt _ hae) hsum0)
    have e1 : 2 * (E * (ℓ * (η * b + Cη * n) + 2 * (CQ * (Kq * ε₁) * (2 * (Cs * b))))) =
        (2 * E * ℓ * η) * b + 2 * E * ℓ * Cη * n + (8 * E * CQ * Kq * ε₁) * (Cs * b) := by ring
    have e2 : 2 * E * ℓ * η = Cs := by rw [hη]; field_simp
    have e3 : (8 * E * CQ * Kq * ε₁) * (Cs * b) ≤ Cs * b := mul_le_of_le_one_left (by positivity) x4
    have e4 : 2 * E * ℓ * Cη * n ≤ C' * n := mul_le_mul_of_nonneg_right (by linarith) hn0
    rw [e1, e2] at hs1
    linarith
  -- the Maxwellians near a center
  have hC₁r : 2 * (C₁ * b) ≤ r' := by
    have : (2 * C₁ + 2) * b ≤ (2 * C₁ + 2) * ε₁ := mul_le_mul_of_nonneg_left hbε (by positivity)
    nlinarith
  have hbr : 2 * b ≤ r' := by
    have : (2 * C₁ + 2) * b ≤ (2 * C₁ + 2) * ε₁ := mul_le_mul_of_nonneg_left hbε (by positivity)
    nlinarith
  have hML : ∀ y ∈ Y, ∀ t ∈ Icc a (a + h), ∀ᵐ x : ℝ, |x - y| ≤ 1 → ∀ v,
      |locMax (fun v => f t (x, v)) v - locMax (fun v => g₀ (y, v)) v| ≤ CL * (2 * (C₁ * b)) * ang v ^ (-p) := by
    intro y hy t ht
    filter_upwards [slice_near (hnear y hy t ht), (hfb t ht).slice] with x h1 h2 h3
    rw [← hφL y hy _ (hsub t ht)]
    exact hLM' _ _ (W₁ + 1) _ (slc (cur hfm t) x) ((hφ y hy).2.1.cur _) h2 ((hφb y hy _ (hsub t ht)).mono (by linarith))
      (hφB y hy _ (hsub t ht)) (h1 h3) hC₁r
  have hMg : ∀ y ∈ Y, ∀ᵐ x : ℝ, |x - y| ≤ 1 → ∀ v,
      |locMax (fun v => g₀ (x, v)) v - locMax (fun v => g₀ (y, v)) v| ≤ CL * (2 * b) * ang v ^ (-p) := by
    intro y hy
    have h0 : ∀ᵐ z : Phase, |z.1 - y| ≤ 1 → |g₀ z - g₀ (y, z.2)| ≤ 2 * b * ang z.2 ^ (-p) := by
      filter_upwards [hy.2.1] with z hz h1
      refine hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hb0) (tp_pos p _).le)
    filter_upwards [slice_near (c := fun v => g₀ (y, v)) h0, hgbd.slice] with x h1 h2 h3
    exact hLM' _ _ (W₁ + 1) _ (hgy x) (hgy y) h2 ((hgb y hy).mono (by linarith)) (hφ y hy).1 (h1 h3) hbr
  have hLg := LMz_meas hg
  have hLf : Measurable (LMz (f (a + h))) := LMz_meas (cur hfm (a + h))
  have hb1 : ∀ X, X ≤ C' → X * b ≤ C' * b := fun X hX => mul_le_mul_of_nonneg_right hX hb0
  refine ⟨f, hf, hfb, hfν, ?_, hD1e, ?_, ?_, ?_⟩
  · -- near
    intro t ht
    refine PB.of_slice ((cur hfm t).sub hLg) (cover_x hYd fun y hy => ?_)
    filter_upwards [slice_near (hnear y hy t ht), hMg y hy] with x h1 h2 h3
    filter_upwards [h1 h3, (hφ y hy).2.2.2 (t - a) (hsub t ht)] with v j1 j2
    have j3 := h2 h3 v
    have hT0 := tp_pos p v
    have hsp : f t (x, v) - LMz g₀ (x, v) = (f t (x, v) - φ y (t - a) v) + (φ y (t - a) v - locMax (fun v => g₀ (y, v)) v) -
        (locMax (fun v => g₀ (x, v)) v - locMax (fun v => g₀ (y, v)) v) := by unfold LMz; ring
    rw [hsp]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add j1 j2)) j3).trans ?_)
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hT0.le
    have k1 : Real.exp (-lam * (t - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam.1, hsub t ht])
    have k2 : Cs * Real.exp (-lam * (t - a)) * e ≤ 4 * Cs * e :=
      mul_le_mul_of_nonneg_right (by nlinarith) he0
    have k3 := hb1 (2 * C₁ + 2 * CL) (by linarith)
    nlinarith
  · -- dN
    refine hDN.mono ?_
    have k1 : 2 * (CS * Real.exp (CS * (2 * T))) ≤ Real.exp (4 * CS * h) := by
      have l1 : 2 * CS ≤ Real.exp (2 * CS) := by linarith [Real.add_one_le_exp (2 * CS)]
      have l2 : Real.exp (2 * CS) * Real.exp (CS * (2 * T)) ≤ Real.exp (4 * CS * h) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        nlinarith [mul_le_mul_of_nonneg_left hTh (by linarith : 0 ≤ CS), mul_le_mul_of_nonneg_left hT (by linarith : 0 ≤ CS)]
      have l3 := mul_le_mul_of_nonneg_right l1 (Real.exp_pos (CS * (2 * T))).le
      linarith
    have k2 : CN * (E * b) ^ N ≤ C' * b ^ N := by
      rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_right k1 hn0) k2
  · -- dev
    refine PB.of_slice ((cur hfm _).sub hLf) (cover_x hYd fun y hy => ?_)
    filter_upwards [slice_near (hnear y hy _ hae), hML y hy _ hae] with x h1 h2 h3
    filter_upwards [h1 h3, (hφ y hy).2.2.2 (a + h - a) (hsub _ hae)] with v j1 j2
    have j3 := h2 h3 v
    have hT0 := tp_pos p v
    have hsp : f (a + h) (x, v) - LMz (f (a + h)) (x, v) = (f (a + h) (x, v) - φ y (a + h - a) v) +
        (φ y (a + h - a) v - locMax (fun v => g₀ (y, v)) v) -
        (locMax (fun v => f (a + h) (x, v)) v - locMax (fun v => g₀ (y, v)) v) := by unfold LMz; ring
    rw [hsp]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add j1 j2)) j3).trans ?_)
    rw [← add_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hT0.le
    rw [add_sub_cancel_left]
    have k2 : Cs * Real.exp (-lam * h) * e ≤ 4 * Cs * Real.exp (-lam * h) * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) he0
    have k3 := hb1 (2 * C₁ + 2 * CL * C₁) (by linarith)
    nlinarith
  · -- drift
    refine PB.of_slice (hLf.sub hLg) (cover_x hYd fun y hy => ?_)
    filter_upwards [hML y hy _ hae, hMg y hy] with x h1 h2 h3
    refine Eventually.of_forall fun v => ?_
    have j1 := h1 h3 v
    have j2 := h2 h3 v
    have hT0 := tp_pos p v
    have hsp : LMz (f (a + h)) (x, v) - LMz g₀ (x, v) = (locMax (fun v => f (a + h) (x, v)) v - locMax (fun v => g₀ (y, v)) v) -
        (locMax (fun v => g₀ (x, v)) v - locMax (fun v => g₀ (y, v)) v) := by unfold LMz; ring
    dsimp only
    rw [hsp]
    refine (abs_sub _ _).trans ((add_le_add j1 j2).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hT0.le
    have k3 := hb1 (2 * CL + 2 * CL * C₁) (by linarith)
    nlinarith

end GasFollowsEuler.LayerAux
