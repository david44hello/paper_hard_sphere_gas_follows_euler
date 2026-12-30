-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPointMoments

public import GasFollowsEuler.Steps.TwoPointParts

import GasFollowsEuler.Steps.TwoPressAuxB

public import GasFollowsEuler.Steps.TwoPointNearAuxA

import GasFollowsEuler.Steps.LayerEstimatesAux5

import GasFollowsEuler.Steps.Square

public import GasFollowsEuler.Steps.TwoDispAux

import GasFollowsEuler.Steps.TwoMacroStress

import all GasFollowsEuler.Steps.ChangeRef

import GasFollowsEuler.Steps.ErrSmallAux

import Mathlib.Tactic

@[expose] public section

/-!
# The pointwise bound, Case 3

Little entropy production, and the gas is near the wave.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

noncomputable section

set_option maxHeartbeats 1600000

private lemma near_b_pos {c : RefList} (hc : c.Good) : 0 < c.b := by
  unfold RefList.b
  exact div_pos hc.ϖ_pos (by norm_num)

private lemma near_b_le {c : RefList} (hc : c.Good) : c.b ≤ 1 := by
  unfold RefList.b
  linarith [hc.ϖ_le]

private lemma near_choose_N {c : RefList} (hc : c.Good) :
    ∃ N : ℕ, 0 < N ∧ 3 ≤ c.b * (N : ℝ) := by
  have hb := near_b_pos hc
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / c.b)
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN
  refine ⟨N, by exact_mod_cast hn, ?_⟩
  have h := (div_lt_iff₀ hb).mp hN
  linarith

private lemma near_radius_large {c : RefList} (hc : c.Good)
    {T : ℝ} (hT : 2 ≤ T) :
    ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ (ε : ℝ) (R : Ref) (t y : ℝ),
      AdmAt c ε R t y → ε ≤ ε₀ → T ≤ radR c.b ε t := by
  have hb := near_b_pos hc
  have hT0 : 0 < T := by linarith
  let d := T ^ c.b⁻¹
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min 1 d⁻¹, ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩, ?_⟩
  intro ε R t y hR hε
  have hi : d ≤ ε⁻¹ := by
    have h := one_div_le_one_div_of_le hR.ε_pos (hε.trans (min_le_right _ _))
    simpa only [one_div, inv_inv] using h
  calc
    T = d ^ c.b := by
      unfold d
      rw [← Real.rpow_mul hT0.le, inv_mul_cancel₀ hb.ne', Real.rpow_one]
    _ ≤ radR c.b ε t := by
      unfold radR
      exact Real.rpow_le_rpow hd.le (hi.trans (le_add_of_nonneg_right hR.t_nonneg)) hb.le

private lemma near_radius_tail {c : RefList} (hc : c.Good)
    {N : ℕ} (hN : 3 ≤ c.b * (N : ℝ))
    {ε : ℝ} {R : Ref} {t y : ℝ} (hR : AdmAt c ε R t y) :
    (radR c.b ε t ^ N)⁻¹ ≤ slopeA ε t ^ 3 := by
  have hA := slopeA_pos hR.ε_pos t
  have hA1 := (slopeA_le hR.ε_pos t).trans hR.ε_le
  have hr := (radR_bounds (near_b_pos hc) (near_b_le hc)
    ⟨hR.ε_pos, hR.ε_le⟩ hR.t_nonneg).1
  have hp : 0 < slopeA ε t ^ (-c.b) := by positivity
  calc
    (radR c.b ε t ^ N)⁻¹ ≤ ((slopeA ε t ^ (-c.b)) ^ N)⁻¹ := by
      simpa only [one_div] using
        one_div_le_one_div_of_le (pow_pos hp N) (pow_le_pow_left₀ hp.le hr N)
    _ = slopeA ε t ^ (c.b * (N : ℝ)) := by
      rw [← Real.rpow_natCast (slopeA ε t ^ (-c.b)) N,
        ← Real.rpow_mul hA.le, neg_mul, Real.rpow_neg hA.le, inv_inv]
    _ ≤ slopeA ε t ^ ((3 : ℕ) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_ge hA hA1
      simpa using hN
    _ = slopeA ε t ^ 3 := Real.rpow_natCast _ _

private lemma near_exp_power {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 0 < N) :
    ∃ C ≥ (1 : ℝ), ∀ r ≥ (1 : ℝ),
      Real.exp (-(κ * r ^ 2)) ≤ C * (r ^ N)⁻¹ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let C := ((N : ℝ) / κ) ^ N
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro r hr
  have hr0 : 0 < r := by linarith
  have h1 : r ≤ (N : ℝ) / κ * Real.exp (κ * r ^ 2 / N) := by
    have h2 : κ * r ^ 2 / (N : ℝ) ≤ Real.exp (κ * r ^ 2 / N) := by
      linarith [Real.add_one_le_exp (κ * r ^ 2 / N)]
    have h3 := (div_le_iff₀ hn).mp h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    nlinarith [mul_le_mul_of_nonneg_left (show r ≤ r ^ 2 by nlinarith) hκ.le]
  have h4 := pow_le_pow_left₀ hr0.le h1 N
  rw [mul_pow, ← Real.exp_natCast_mul] at h4
  have he : (N : ℝ) * (κ * r ^ 2 / N) = κ * r ^ 2 := by
    field_simp
  rw [he] at h4
  have h5 : Real.exp (-(κ * r ^ 2)) ≤ C * (r ^ N)⁻¹ := by
    rw [Real.exp_neg]
    have h6 : 1 / Real.exp (κ * r ^ 2) ≤ C / r ^ N := by
      apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hr0 N)).mpr
      simpa only [one_mul, C] using h4
    simpa only [one_div, div_eq_mul_inv, one_mul] using h6
  exact h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

structure NearSite (c : RefList) (K : ℝ) where
  ε : ℝ
  R : Ref
  t : ℝ
  y : ℝ
  g : Vec3 → ℝ
  adm : AdmAt c ε R t y
  fin : VelFin g
  mass : 0 < dens g
  small : entProd (bulkScale g) ≤ ENNReal.ofReal (radR c.b ε t ^ 16)⁻¹
  dens_lo : K⁻¹ ≤ dens g
  dens_hi : dens g ≤ K
  rad_lo : K⁻¹ ≤ bulkRadius g
  rad_hi : bulkRadius g ≤ K
  center : ‖bulkCenter g‖ ≤ K
  temp_lo : K⁻¹ ≤ tempV g
  temp_hi : tempV g ≤ K
  ent0 : 0 ≤ velEnt g (R.gas t y)
  ent1 : velEnt g (R.gas t y) ≤ 1
  close : (∫ v, ang v ^ 2 * |g v - R.gas t y v|) ≤
    K * Real.sqrt (velEnt g (R.gas t y))

structure NearCut where
  χ₁ : Vec3 → ℝ
  χ₄ : Vec3 → ℝ
  δ : ℝ
  h₁ : IsLinSolution₂ 3 zeta₁ χ₁
  h₄ : IsLinSolution₂ 3 zeta₄ χ₄
  hδ : δ ∈ Ioo (0 : ℝ) 1

namespace NearSite

variable {c : RefList} {K : ℝ} (x : NearSite c K)

def A : ℝ := slopeA x.ε x.t

def r : ℝ := radR c.b x.ε x.t

def a : ℝ := x.R.a x.t x.y

def s : ℝ := x.R.rs x.ε x.t x.y

def z : ℝ := |x.R.r₀ x.t x.y|

def e : ℝ := velEnt x.g (x.R.gas x.t x.y)

def D : ℝ := (entProd x.g).toReal

def Db : ℝ := (entProd (bulkScale x.g)).toReal

def Z : ℝ := pressZ (x.R.τ x.t x.y) (x.R.ent x.t x.y) x.g

def φ (q : NearCut) : Vec3 → ℝ :=
  phiII x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t x.y

def form (q : NearCut) (f : Vec3 → ℝ) : ℝ :=
  quadForm (x.R.θ x.t x.y) (x.φ q) f

def corr (q : NearCut) : ℝ≥0∞ :=
  entProdCorr (x.R.θ x.t x.y) (x.φ q) x.g

def coll (q : NearCut) : ℝ :=
  ∫ v, Q x.g v * x.φ q v

def transport (q : NearCut) : ℝ :=
  ∫ v, x.g v * phiIIDeriv x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t x.y
    (fun v => v 0 * dens x.g - massFlux x.g) v

def refTransport (q : NearCut) : ℝ :=
  ∫ v, x.R.gas x.t x.y v * phiIIDeriv x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t x.y
    (fun v => (x.R.τ x.t x.y)⁻¹ * (v 0 - x.R.u x.t x.y)) v

def drift : ℝ :=
  (massFlux x.g - dens x.g * x.R.u x.t x.y) * x.R.r₀ x.t x.y

def flux : ℝ := dens x.g * x.R.b x.t x.y * entFlux x.g

def cost : ℝ :=
  x.A ^ (3 / 2 : ℝ) * x.e + (x.r ^ 6 * x.s + x.z) * x.e +
    (x.a ^ 2 * x.r ^ 6 + x.s + x.z) * Real.sqrt x.e +
    x.a ^ 3 * x.r ^ 12 + x.s ^ 2 * x.r ^ 6 + x.s * x.a * x.r ^ 3 +
    x.A ^ 2 * (x.a + x.s)

def rem : ℝ :=
  x.a * x.r ^ 12 * x.D + x.a * x.r ^ 6 * Real.sqrt x.e * Real.sqrt x.D

def supported (q : NearCut) : Prop :=
  ∀ v ∉ Metric.closedBall (bulkCenter x.g) (x.r * bulkRadius x.g),
    x.φ q v = 0 ∧
    deriv (fun t => phiII x.R q.χ₁ q.χ₄ q.δ c.b x.ε t x.y v) x.t = 0 ∧
    deriv (fun y => phiII x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t y v) x.y = 0

private lemma A_pos : 0 < x.A := slopeA_pos x.adm.ε_pos x.t

private lemma A_le : x.A ≤ x.ε := slopeA_le x.adm.ε_pos x.t

private lemma A_one : x.A ≤ 1 := x.A_le.trans x.adm.ε_le

private lemma r_one (hc : c.Good) : 1 ≤ x.r :=
  one_le_radR (near_b_pos hc) ⟨x.adm.ε_pos, x.adm.ε_le⟩ x.adm.t_nonneg

private lemma r_pos (hc : c.Good) : 0 < x.r :=
  lt_of_lt_of_le zero_lt_one (x.r_one hc)

private lemma a_nonneg : 0 ≤ x.a := x.adm.a_nonneg

private lemma a_le : x.a ≤ c.C * x.A := x.adm.a_le

private lemma s_nonneg : 0 ≤ x.s :=
  add_nonneg (x.R.rr_nonneg x.t x.y) (mul_nonneg x.a_nonneg x.A_pos.le)

private lemma rr_le : x.R.rr x.t x.y ≤ x.s :=
  le_add_of_nonneg_right (mul_nonneg x.a_nonneg x.A_pos.le)

private lemma z_nonneg : 0 ≤ x.z := abs_nonneg _

private lemma e_nonneg : 0 ≤ x.e := x.ent0

private lemma D_nonneg : 0 ≤ x.D := ENNReal.toReal_nonneg

private lemma Db_nonneg : 0 ≤ x.Db := ENNReal.toReal_nonneg

private lemma Db_finite : entProd (bulkScale x.g) ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt x.small ENNReal.ofReal_lt_top)

private lemma D_eq : x.D = dens x.g ^ 2 * bulkRadius x.g * x.Db := by
  have hr := bulkRadius_nonneg x.g
  unfold D Db
  rw [entProd_bulkScale x.fin x.mass, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

private lemma Db_le (hK : 1 ≤ K) : x.Db ≤ K ^ 3 * x.D := by
  have hk : 0 < K := by linarith
  have hd : 1 ≤ K * dens x.g := by
    calc
      1 = K * K⁻¹ := (mul_inv_cancel₀ hk.ne').symm
      _ ≤ K * dens x.g := mul_le_mul_of_nonneg_left x.dens_lo hk.le
  have hr : 1 ≤ K * bulkRadius x.g := by
    calc
      1 = K * K⁻¹ := (mul_inv_cancel₀ hk.ne').symm
      _ ≤ K * bulkRadius x.g := mul_le_mul_of_nonneg_left x.rad_lo hk.le
  have h1 : 1 ≤ (K * dens x.g) ^ 2 * (K * bulkRadius x.g) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) hr
  calc
    x.Db = 1 * x.Db := by ring
    _ ≤ ((K * dens x.g) ^ 2 * (K * bulkRadius x.g)) * x.Db :=
      mul_le_mul_of_nonneg_right h1 x.Db_nonneg
    _ = K ^ 3 * x.D := by rw [x.D_eq]; ring

private lemma cost_nonneg (hc : c.Good) : 0 ≤ x.cost := by
  have hA := x.A_pos
  have hr := x.r_pos hc
  have ha := x.a_nonneg
  have hs := x.s_nonneg
  have hz := x.z_nonneg
  have he := x.e_nonneg
  unfold cost
  positivity

private lemma rem_nonneg (hc : c.Good) : 0 ≤ x.rem := by
  have hr := x.r_pos hc
  have ha := x.a_nonneg
  have hD := x.D_nonneg
  unfold rem
  positivity

private lemma cost_A (hc : c.Good) : x.A ^ 2 * (x.a + x.s) ≤ x.cost := by
  have hA := x.A_pos
  have hr := x.r_pos hc
  have ha := x.a_nonneg
  have hs := x.s_nonneg
  have hz := x.z_nonneg
  have he := x.e_nonneg
  unfold cost
  exact le_add_of_nonneg_left (by positivity)

private lemma cost_e (hc : c.Good) : x.A ^ (3 / 2 : ℝ) * x.e ≤ x.cost := by
  have hA := x.A_pos
  have hr := x.r_pos hc
  have ha := x.a_nonneg
  have hs := x.s_nonneg
  have hz := x.z_nonneg
  have he := x.e_nonneg
  have h2 : 0 ≤ (x.r ^ 6 * x.s + x.z) * x.e := by positivity
  have h3 : 0 ≤ (x.a ^ 2 * x.r ^ 6 + x.s + x.z) * Real.sqrt x.e := by positivity
  have h4 : 0 ≤ x.a ^ 3 * x.r ^ 12 + x.s ^ 2 * x.r ^ 6 + x.s * x.a * x.r ^ 3 := by positivity
  have h6 : 0 ≤ x.A ^ 2 * (x.a + x.s) := by positivity
  unfold cost
  linarith only [h2, h3, h4, h6]

private lemma cost_sq (hc : c.Good) :
    x.a * x.r ^ 12 * x.a ^ 2 + x.a * x.r ^ 6 * Real.sqrt x.e * x.a ≤ x.cost := by
  have hA := x.A_pos
  have hr := x.r_pos hc
  have ha := x.a_nonneg
  have hs := x.s_nonneg
  have hz := x.z_nonneg
  have he := x.e_nonneg
  have h1 : 0 ≤ x.A ^ (3 / 2 : ℝ) * x.e := by positivity
  have h2 : 0 ≤ (x.r ^ 6 * x.s + x.z) * x.e := by positivity
  have h3 : 0 ≤ (x.s + x.z) * Real.sqrt x.e := by positivity
  have h4 : 0 ≤ x.s ^ 2 * x.r ^ 6 := by positivity
  have h5 : 0 ≤ x.s * x.a * x.r ^ 3 := by positivity
  have h6 : 0 ≤ x.A ^ 2 * (x.a + x.s) := by positivity
  unfold cost
  linarith only [h1, h2, h3, h4, h5, h6]

private lemma rem_D (hc : c.Good) : x.a * x.D ≤ x.rem := by
  have hr := x.r_one hc
  have ha := x.a_nonneg
  have hD := x.D_nonneg
  have h1 : 1 ≤ x.r ^ 12 := one_le_pow₀ hr
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 ha) hD
  have h3 : 0 ≤ x.a * x.r ^ 6 * Real.sqrt x.e * Real.sqrt x.D := by positivity
  unfold rem
  linarith only [h2, h3]

private lemma cost_le (hc : c.Good) {κ rs zs bs : ℝ}
    (hb : ErrBounds x.R x.ε x.t x.y rs zs bs)
    (hn : NearWave κ x.R x.t x.y x.g) :
    x.cost ≤ errOne c.b x.ε x.t rs zs x.e + errTwo κ x.R c.b x.ε x.t x.y bs x.g +
      errThree κ x.R c.b x.ε x.t x.y x.g := by
  classical
  have hr := x.r_pos hc
  have he := x.e_nonneg
  have hs : x.s ≤ rs := hb.rs
  have hz : x.z ≤ zs := hb.zs
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ x.r ^ 6 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (add_le_add h1 hz) he
  rw [errTwo, if_pos hn, errThree, if_pos hn]
  unfold errOne
  change x.cost ≤ (x.A ^ (3 / 2 : ℝ) + x.r ^ 6 * rs + zs) * x.e + 0 +
    ((x.a ^ 2 * x.r ^ 6 + x.s + x.z) * Real.sqrt x.e +
      x.a ^ 3 * x.r ^ 12 + x.s ^ 2 * x.r ^ 6 + x.s * x.a * x.r ^ 3 +
      x.A ^ 2 * (x.a + x.s))
  unfold cost
  linarith only [h2]

end NearSite

private lemma near_support {c : RefList} (hc : c.Good) {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ₃ ∈ Ioo (0 : ℝ) 1, ∃ T ≥ (2 : ℝ), ∀ q : NearCut, q.δ ≤ δ₃ →
      ∀ x : NearSite c K, T ≤ x.r → x.supported q := by
  have hk : 0 < K := by linarith
  have hB : 0 < c.B := lt_of_lt_of_le zero_lt_one hc.one_le_B
  let L := Real.sqrt c.B + 1
  have hL : 0 < L := by unfold L; positivity
  let δ₃ := min (1 / 2 : ℝ) (K⁻¹ / (4 * L))
  have hd : δ₃ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (by norm_num) (by positivity), ?_⟩
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let J := K + c.B * ‖e1‖
  refine ⟨δ₃, hd, max 2 (2 * K * J), le_max_left _ _, ?_⟩
  intro q hq x hx
  have hr := x.r_pos hc
  have hδ : q.δ ≤ K⁻¹ / (4 * L) := hq.trans (min_le_right _ _)
  have hδ' := (le_div_iff₀ (show 0 < 4 * L by positivity)).mp hδ
  have hθ : Real.sqrt (x.R.θ x.t x.y) ≤ L := by
    unfold L
    exact (Real.sqrt_le_sqrt x.adm.box_θ.2).trans (le_add_of_nonneg_right zero_le_one)
  have hw : 2 * q.δ * Real.sqrt (x.R.θ x.t x.y) ≤ K⁻¹ / 2 := by
    have h := mul_le_mul_of_nonneg_left hθ q.hδ.1.le
    linarith only [h, hδ']
  have hJ : 2 * K * J ≤ x.r := (le_max_right _ _).trans hx
  have hJ' : J ≤ x.r * K⁻¹ / 2 := by
    have h := mul_le_mul_of_nonneg_right hJ (inv_nonneg.mpr hk.le)
    have he : 2 * K * J * K⁻¹ = 2 * J := by
      field_simp
    rw [he] at h
    linarith
  have hcenter : ‖x.R.u x.t x.y • e1 - bulkCenter x.g‖ ≤ J := by
    calc
      _ ≤ ‖x.R.u x.t x.y • e1‖ + ‖bulkCenter x.g‖ := norm_sub_le _ _
      _ = |x.R.u x.t x.y| * ‖e1‖ + ‖bulkCenter x.g‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ c.B * ‖e1‖ + K :=
        add_le_add (mul_le_mul_of_nonneg_right x.adm.box_u (norm_nonneg _)) x.center
      _ = J := by unfold J; ring
  obtain ⟨C, hC, hφ⟩ := phiII_bounds hc q.h₁ q.h₄ q.hδ
  have hz := (hφ x.ε x.R x.t x.y x.adm).2.2.1
  intro v hv
  have hv' : x.r * bulkRadius x.g < ‖v - bulkCenter x.g‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    exact lt_of_not_ge hv
  have htri : ‖v - bulkCenter x.g‖ ≤
      ‖v - x.R.u x.t x.y • e1‖ + ‖x.R.u x.t x.y • e1 - bulkCenter x.g‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (v - x.R.u x.t x.y • e1) (x.R.u x.t x.y • e1 - bulkCenter x.g)
  apply hz v
  change 2 * q.δ * Real.sqrt (x.R.θ x.t x.y) * x.r ≤ ‖v - x.R.u x.t x.y • e1‖
  have hw' := mul_le_mul_of_nonneg_right hw hr.le
  have hr' := mul_le_mul_of_nonneg_left x.rad_lo hr.le
  linarith only [hw', hr', hJ', hcenter, htri, hv']

private lemma near_bounds_mono {C C' r E E' : ℝ} {g : Vec3 → ℝ}
    {a : ℝ} {U : Vec3} {θ : ℝ} (hr : 0 ≤ r) (hC : C ≤ C') (hE : E ≤ E')
    (h : NearBounds C r E g a U θ) : NearBounds C' r E' g a U θ := by
  refine ⟨h.dist.trans ?_, h.ent.trans ?_, h.flux.trans ?_, h.linear.trans ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hr 3)) (Real.sqrt_nonneg _)) hE
  · exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hr 12)) ENNReal.toReal_nonneg) hE
  · exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (pow_nonneg hr 12)) ENNReal.toReal_nonneg) hE
  · exact add_le_add (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) hE

structure NearFit {c : RefList} {K : ℝ} (x : NearSite c K) (L : ℝ) where
  α : ℝ
  U : Vec3
  θ : ℝ
  dist : natDist α U θ ≤ 1 / 2
  temp : natDist α U θ ≤ natTemp / 2
  moments : SameMoments x.r (bulkScale x.g) (maxwellian α U θ)
  bounds : NearBounds L x.r (L * x.A ^ 3) (bulkScale x.g) α U θ
  fast : (∫ v in (Metric.closedBall (0 : Vec3) x.r)ᶜ, ‖v‖ * bulkScale x.g v) ≤
    L * (x.Db + x.A ^ 3)
  pressure : dens x.g * bulkStress x.r x.g U - L * (x.D + x.A ^ 2) ≤ x.Z

namespace NearFit

variable {c : RefList} {K L : ℝ} {x : NearSite c K} (w : NearFit x L)

def M : Vec3 → ℝ :=
  maxwellian (dens x.g * w.α) (bulkCenter x.g + bulkRadius x.g • w.U)
    (bulkRadius x.g ^ 2 * w.θ)

def G (v : Vec3) : ℝ := x.g v - w.M v

private lemma α_pos : 0 < w.α := by
  have h := w.dist
  unfold natDist at h
  linarith [le_abs_self (1 - w.α), abs_sub_comm w.α 1,
    norm_nonneg w.U, abs_nonneg (w.θ - natTemp)]

private lemma θ_pos : 0 < w.θ := by
  have h := w.temp
  unfold natDist at h
  have h' := neg_le_abs (w.θ - natTemp)
  linarith [abs_nonneg (w.α - 1), norm_nonneg w.U, natTemp_pos]

private lemma M_fin : VelFin w.M := by
  have hr := bulkRadius_pos x.fin.nonneg x.mass
  exact tb_maxw_velFin (mul_pos x.mass w.α_pos)
    (mul_pos (pow_pos hr 2) w.θ_pos) _

private lemma G_meas : Measurable w.G := x.fin.meas.sub w.M_fin.meas

end NearFit

private lemma near_pressure_real {K Cp CN L ρ r Db D A E p σ Z : ℝ}
    (hK : 1 ≤ K) (hCp : 1 ≤ Cp) (hCN : 1 ≤ CN)
    (hρ : 0 < ρ) (hρK : ρ ≤ K) (hr : 0 < r) (hrK : r ≤ K)
    (hDb : 0 ≤ Db) (hD : 0 ≤ D) (hDbD : Db ≤ K ^ 3 * D)
    (hA : 0 < A) (hA1 : A ≤ 1) (hE : 0 ≤ E) (hEA : E ≤ A ^ 3)
    (hp : 0 ≤ p)
    (h : p + ρ * σ - Cp * ρ * (1 + ρ * r ^ 2) * (Db + CN * E) ≤ Z)
    (hL : Cp * K * (1 + K * K ^ 2) * (K ^ 3 + CN) ≤ L) :
    ρ * σ - L * (D + A ^ 2) ≤ Z := by
  have hk : 0 < K := by linarith
  have hcp : 0 < Cp := by linarith
  have hcn : 0 < CN := by linarith
  have hA3 : A ^ 3 ≤ A ^ 2 := by
    simpa only [pow_succ, mul_one] using
      mul_le_mul_of_nonneg_left hA1 (sq_nonneg A)
  have h1 : Cp * ρ * (1 + ρ * r ^ 2) ≤ Cp * K * (1 + K * K ^ 2) := by
    gcongr
  have h2 : Db + CN * E ≤ (K ^ 3 + CN) * (D + A ^ 2) := by
    have h3 := mul_le_mul_of_nonneg_left (hEA.trans hA3) hcn.le
    have h4 : 0 ≤ K ^ 3 * A ^ 2 := by positivity
    have h5 : 0 ≤ CN * D := by positivity
    linarith only [hDbD, h3, h4, h5]
  have h3 : Cp * ρ * (1 + ρ * r ^ 2) * (Db + CN * E) ≤ L * (D + A ^ 2) := by
    calc
      _ ≤ Cp * K * (1 + K * K ^ 2) * ((K ^ 3 + CN) * (D + A ^ 2)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Cp * K * (1 + K * K ^ 2) * (K ^ 3 + CN) * (D + A ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL (by positivity)
  linarith only [h, hp, h3]

private lemma near_fit (H : CitedInputs) {c : RefList} (hc : c.Good)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ T ≥ (2 : ℝ), ∃ L ≥ (1 : ℝ), ∀ x : NearSite c K,
      T ≤ x.r → Nonempty (NearFit x L) := by
  obtain ⟨N, hN0, hN⟩ := near_choose_N hc
  obtain ⟨η, hη, hη1, hη2, ⟨T₁, hT₁, C₁, hC₁, hnear⟩, hlimit⟩ :=
    near_equilibrium H
  obtain ⟨ηp, hηp, T₂, hT₂, Cp, hCp, hpress⟩ :=
    press_little H hc.m_pos hc.one_le_B
  obtain ⟨T₃, hT₃, hsmall⟩ := hlimit ηp hηp
  obtain ⟨C₂, hC₂, hn⟩ := hnear N
  obtain ⟨CN, hCN, hp⟩ := hpress N
  obtain ⟨Cf, hCf, hfast⟩ := PressAux.fast_first
  obtain ⟨CfN, hCfN, hf⟩ := hfast N
  let P := Cp * K * (1 + K * K ^ 2) * (K ^ 3 + CN)
  have hk : 0 < K := by linarith
  have hcp : 0 < Cp := by linarith
  have hcn : 0 < CN := by linarith
  have hP : 0 ≤ P := by unfold P; positivity
  let L := C₁ + C₂ + Cf + CfN + P
  have hL : 1 ≤ L := by unfold L; linarith
  have hL₁ : C₁ ≤ L := by unfold L; linarith
  have hL₂ : C₂ ≤ L := by unfold L; linarith
  have hLf : Cf ≤ L := by unfold L; linarith
  have hLfN : CfN ≤ L := by unfold L; linarith
  have hLP : P ≤ L := by unfold L; linarith
  refine ⟨max T₁ (max T₂ T₃), hT₁.trans (le_max_left _ _), L, hL, ?_⟩
  intro x hx
  have hx₁ : T₁ ≤ x.r := (le_max_left _ _).trans hx
  have hx₂ : T₂ ≤ x.r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx₃ : T₃ ≤ x.r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hnorm := isNormal_bulkScale x.fin x.mass
  obtain ⟨α, U, θ, hd, hm, hu, hb⟩ := hn x.r hx₁ (bulkScale x.g) hnorm x.small
  have hdp := hsmall x.r hx₃ (bulkScale x.g) hnorm x.small α U θ hd hm
  have htail : (x.r ^ N)⁻¹ ≤ x.A ^ 3 := near_radius_tail hc hN x.adm
  have hr := x.r_pos hc
  have hA := x.A_pos
  have hE : C₂ * (x.r ^ N)⁻¹ ≤ L * x.A ^ 3 :=
    mul_le_mul hL₂ htail (by positivity) (by linarith)
  have hbounds := near_bounds_mono hr.le hL₁ hE hb
  have hfast' := hf (bulkScale x.g) hnorm x.Db_finite x.r (hT₁.trans hx₁)
  have hfast'' :
      (∫ v in (Metric.closedBall (0 : Vec3) x.r)ᶜ, ‖v‖ * bulkScale x.g v) ≤
        L * (x.Db + x.A ^ 3) := by
    apply hfast'.trans
    rw [mul_add L]
    exact add_le_add (mul_le_mul_of_nonneg_right hLf x.Db_nonneg)
      (mul_le_mul hLfN htail (by positivity) (by linarith))
  have hpr := (hp (x.R.τ x.t x.y) (x.R.θ x.t x.y) x.r
    x.adm.box_τ.1 x.adm.box_τ.2 x.adm.box_θ.1 x.adm.box_θ.2 hx₂
    x.g x.fin x.mass x.small α U θ hdp hm).1
  have hθ : 0 < θ := by
    have h := hd.trans hη2
    unfold natDist at h
    linarith [abs_nonneg (α - 1), norm_nonneg U, neg_le_abs (θ - natTemp), natTemp_pos]
  have hτb := hc.m_pos.trans_le x.adm.box_τ.1
  have hθb := hc.m_pos.trans_le x.adm.box_θ.1
  have hρ := x.mass
  have hrb := bulkRadius_pos x.fin.nonneg x.mass
  have hψ₁ := psiF_nonneg
    (show 0 < dens x.g * bulkRadius x.g ^ 2 * θ /
      (x.R.θ x.t x.y / x.R.τ x.t x.y) by positivity)
  have hψ₂ := psiF_nonneg
    (show 0 < (x.R.τ x.t x.y)⁻¹ / dens x.g by positivity)
  have hgood : 0 ≤ dens x.g * (x.R.θ x.t x.y / x.R.τ x.t x.y) *
      (psiF (dens x.g * bulkRadius x.g ^ 2 * θ / (x.R.θ x.t x.y / x.R.τ x.t x.y)) +
        5 / 3 * psiF ((x.R.τ x.t x.y)⁻¹ / dens x.g)) := by
    positivity
  have hpressure := near_pressure_real hK hCp hCN x.mass x.dens_hi hrb x.rad_hi
    x.Db_nonneg x.D_nonneg (x.Db_le hK) x.A_pos x.A_one
    (show 0 ≤ (x.r ^ N)⁻¹ by positivity) htail hgood hpr hLP
  exact ⟨⟨α, U, θ, hd.trans hη1, hd.trans hη2, hm, hbounds, hfast'', hpressure⟩⟩

def NearDistance {c : RefList} {K L : ℝ} {x : NearSite c K}
    (w : NearFit x L) (P : ℝ) : Prop :=
  (∃ p > (6 : ℝ), weightedSupENNVel p w.G < ⊤) ∧
  (∫ v, ang v * |w.G v|) ≤ P * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3) ∧
  (∫ v in Metric.closedBall (bulkCenter x.g) (x.r * bulkRadius x.g),
    ang v ^ 4 * |w.G v|) ≤ P * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3)

def NearParameters {c : RefList} {K L : ℝ} {x : NearSite c K}
    (w : NearFit x L) (P : ℝ) : Prop :=
  |dens x.g * w.α - (x.R.τ x.t x.y)⁻¹| +
    ‖bulkCenter x.g + bulkRadius x.g • w.U - x.R.u x.t x.y • e1‖ +
    |bulkRadius x.g ^ 2 * w.θ - x.R.θ x.t x.y| ≤
      P * (Real.sqrt x.e + x.A ^ 3)

/-! ### The Maxwellian of the bulk in the units of the gas -/

private lemma near_fit_box {c : RefList} (hc : c.Good) {K : ℝ} (hK : 1 ≤ K) (L : ℝ) :
    ∃ P ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L), ErrDenseAux.ParBox P w.α w.U w.θ ∧
      ErrDenseAux.ParBox P (dens x.g * w.α) (bulkCenter x.g + bulkRadius x.g • w.U) (bulkRadius x.g ^ 2 * w.θ) ∧
      ErrDenseAux.ParBox P (x.R.τ x.t x.y)⁻¹ (x.R.u x.t x.y • e1) (x.R.θ x.t x.y) := by
  have hn := natTemp_pos
  have hm := hc.m_pos
  have hB := hc.one_le_B
  set P₀ := 2 + 2 * natTemp + 2 / natTemp with hP₀
  have hn2 : 0 ≤ 2 / natTemp := by positivity
  have hP₀2 : 2 ≤ P₀ := by linarith
  have hP₀n : 1 ≤ natTemp / 2 * P₀ := by
    have h1 : natTemp / 2 * (2 / natTemp) = 1 := by field_simp
    have h2 : natTemp / 2 * P₀ = natTemp / 2 * (2 + 2 * natTemp) + 1 := by rw [hP₀, mul_add, h1]
    rw [h2]
    have : 0 ≤ natTemp / 2 * (2 + 2 * natTemp) := by positivity
    linarith
  have hk : 0 < K := by linarith
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  set P₁ := P₀ * K ^ 2 with hP₁
  have hP₁0 : P₀ ≤ P₁ := le_mul_of_one_le_right (by linarith) hK2
  have hP₁K : 2 * K ≤ P₁ := by
    calc 2 * K ≤ 2 * K ^ 2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hP₀2 (by positivity)
  have hcm : 0 < c.m⁻¹ := inv_pos.2 hm
  refine ⟨P₁ + (c.B + c.m⁻¹), by linarith, fun x w => ?_⟩
  have hP0 : 0 < P₁ := by linarith
  have hd := w.dist
  have ht := w.temp
  unfold natDist at hd ht
  have a1 := abs_nonneg (w.α - 1)
  have a2 := norm_nonneg w.U
  have a3 := abs_nonneg (w.θ - natTemp)
  have hα1 : 1 / 2 ≤ w.α := by have := neg_abs_le (w.α - 1); linarith
  have hα2 : w.α ≤ 3 / 2 := by have := le_abs_self (w.α - 1); linarith
  have hθ1 : natTemp / 2 ≤ w.θ := by have := neg_abs_le (w.θ - natTemp); linarith
  have hθ2 : w.θ ≤ 3 / 2 * natTemp := by have := le_abs_self (w.θ - natTemp); linarith
  have hU : ‖w.U‖ ≤ 1 / 2 := by linarith
  have hρ1 : 1 ≤ dens x.g * K := by
    have := mul_le_mul_of_nonneg_right x.dens_lo hk.le
    rwa [inv_mul_cancel₀ hk.ne'] at this
  have hr1 : 1 ≤ bulkRadius x.g * K := by
    have := mul_le_mul_of_nonneg_right x.rad_lo hk.le
    rwa [inv_mul_cancel₀ hk.ne'] at this
  have hρ0 := x.mass
  have hr0 := bulkRadius_pos x.fin.nonneg x.mass
  have hρ2 := x.dens_hi
  have hr2 := x.rad_hi
  have hθ0 := w.θ_pos
  have hα0 := w.α_pos
  have hnP : 3 / 2 * natTemp ≤ P₀ := by linarith
  have hPB : P₁ ≤ P₁ + (c.B + c.m⁻¹) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · refine ErrDenseAux.ParBox.mono (P := P₀) ⟨?_, by linarith, by linarith, ?_, by linarith⟩ (by linarith) (by linarith)
    · rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    · rw [inv_le_iff_one_le_mul₀ (by linarith)]
      exact hP₀n.trans (mul_le_mul_of_nonneg_right hθ1 (by linarith))
  · refine ErrDenseAux.ParBox.mono (P := P₁) ⟨?_, ?_, ?_, ?_, ?_⟩ hP0 hPB
    · rw [inv_le_iff_one_le_mul₀ hP0]
      calc (1 : ℝ) ≤ dens x.g * K := hρ1
        _ = dens x.g * (1 / 2) * (2 * K) := by ring
        _ ≤ dens x.g * w.α * P₁ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hα1 hρ0.le) hP₁K (by positivity) (by positivity)
    · calc dens x.g * w.α ≤ K * (3 / 2) := by gcongr
        _ ≤ P₁ := by linarith
    · calc ‖bulkCenter x.g + bulkRadius x.g • w.U‖ ≤ ‖bulkCenter x.g‖ + ‖bulkRadius x.g • w.U‖ := norm_add_le _ _
        _ = ‖bulkCenter x.g‖ + bulkRadius x.g * ‖w.U‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
        _ ≤ K + K * (1 / 2) := by
            have := x.center
            gcongr
        _ ≤ P₁ := by linarith
    · rw [inv_le_iff_one_le_mul₀ hP0]
      have h1 : 1 ≤ bulkRadius x.g ^ 2 * K ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ hr1
      calc (1 : ℝ) ≤ (bulkRadius x.g ^ 2 * K ^ 2) * (natTemp / 2 * P₀) := one_le_mul_of_one_le_of_one_le h1 hP₀n
        _ = bulkRadius x.g ^ 2 * (natTemp / 2) * P₁ := by rw [hP₁]; ring
        _ ≤ _ := by gcongr
    · calc bulkRadius x.g ^ 2 * w.θ ≤ K ^ 2 * (3 / 2 * natTemp) := by gcongr
        _ ≤ K ^ 2 * P₀ := by gcongr
        _ = P₁ := by rw [hP₁]; ring
  · have hτ := x.adm.box_τ
    have hθ := x.adm.box_θ
    have hτ0 : 0 < x.R.τ x.t x.y := hm.trans_le hτ.1
    have hBP : c.B ≤ P₁ + (c.B + c.m⁻¹) := by linarith
    have hinv : (P₁ + (c.B + c.m⁻¹))⁻¹ ≤ c.m := by
      have h1 := inv_anti₀ hcm (by linarith : c.m⁻¹ ≤ P₁ + (c.B + c.m⁻¹))
      rwa [inv_inv] at h1
    refine ⟨(inv_anti₀ (by linarith) hBP).trans (inv_anti₀ hτ0 hτ.2), (inv_anti₀ hm hτ.1).trans (by linarith), ?_,
      hinv.trans hθ.1, hθ.2.trans hBP⟩
    rw [norm_smul, Real.norm_eq_abs, show ‖e1‖ = 1 by simp [e1, stdBasis], mul_one]
    exact x.adm.box_u.trans hBP

/-- The ball `𝖡₀` in the units of the gas. -/
def NearSite.ball {c : RefList} {K : ℝ} (x : NearSite c K) : Set Vec3 :=
  Metric.closedBall (bulkCenter x.g) (x.r * bulkRadius x.g)

private lemma ball_meas {c : RefList} {K : ℝ} (x : NearSite c K) : MeasurableSet x.ball :=
  Metric.isClosed_closedBall.measurableSet

private lemma near_G_scaled {c : RefList} {K L : ℝ} {x : NearSite c K} (w : NearFit x L) (z : Vec3) :
    bulkRadius x.g ^ 3 * w.G (bulkCenter x.g + bulkRadius x.g • z) =
      dens x.g * (bulkScale x.g z - maxwellian w.α w.U w.θ z) := by
  have hr := bulkRadius_pos x.fin.nonneg x.mass
  have h1 := NearAux.maxwellian_scaled (ρ := dens x.g) (α := w.α) hr w.θ_pos (bulkCenter x.g) w.U z
  have h2 : dens x.g * bulkScale x.g z = bulkRadius x.g ^ 3 * x.g (bulkCenter x.g + bulkRadius x.g • z) := by
    unfold bulkScale rescale
    have := x.mass.ne'
    field_simp
  unfold NearFit.G NearFit.M
  rw [mul_sub, h1, mul_sub, h2]

private lemma near_G_pbd {c : RefList} {K L : ℝ} {x : NearSite c K} (w : NearFit x L) :
    ∃ p > (6 : ℝ), ∃ Kp ≥ (0 : ℝ), ErrDenseAux.PBd p Kp x.g ∧ ErrDenseAux.PBd p Kp w.M ∧ ErrDenseAux.PBd p Kp w.G := by
  obtain ⟨p, hp, W, hW, hg⟩ := VelFin.adm x.fin
  have hr := bulkRadius_pos x.fin.nonneg x.mass
  have h1 : 0 < dens x.g * w.α := mul_pos x.mass w.α_pos
  have h2 : 0 < bulkRadius x.g ^ 2 * w.θ := mul_pos (pow_pos hr 2) w.θ_pos
  -- one box that contains the parameters
  set P := 1 + (dens x.g * w.α)⁻¹ + dens x.g * w.α + ‖bulkCenter x.g + bulkRadius x.g • w.U‖ +
    (bulkRadius x.g ^ 2 * w.θ)⁻¹ + bulkRadius x.g ^ 2 * w.θ with hP
  have a1 : 0 < (dens x.g * w.α)⁻¹ := inv_pos.2 h1
  have a2 : 0 < (bulkRadius x.g ^ 2 * w.θ)⁻¹ := inv_pos.2 h2
  have a3 := norm_nonneg (bulkCenter x.g + bulkRadius x.g • w.U)
  have hP1 : 1 ≤ P := by linarith
  obtain ⟨Km, hKm, hM⟩ := ErrDenseAux.maxwellian_pbd hP1 (q := p) (by linarith)
  have hM' := hM (dens x.g * w.α) (bulkCenter x.g + bulkRadius x.g • w.U) (bulkRadius x.g ^ 2 * w.θ)
    ⟨by have := inv_anti₀ a1 (show (dens x.g * w.α)⁻¹ ≤ P by linarith); rwa [inv_inv] at this, by linarith, by linarith,
      by have := inv_anti₀ a2 (show (bulkRadius x.g ^ 2 * w.θ)⁻¹ ≤ P by linarith); rwa [inv_inv] at this, by linarith⟩
  have hgp := ErrDenseAux.PBd.of_adm (by linarith) hg
  exact ⟨p, hp, W + Km, by linarith, hgp.mono (by linarith), ErrDenseAux.PBd.mono hM' (by linarith), hgp.sub hM'⟩

private lemma near_G_ang {c : RefList} {K L : ℝ} {x : NearSite c K} (w : NearFit x L) (k : ℕ) (hk : k ≤ 3) :
    Integrable fun v => ang v ^ k * |w.G v| := by
  obtain ⟨p, hp, Kp, -, -, -, hG⟩ := near_G_pbd w
  have h := hG.integrable (k := (k : ℝ)) (by have : (k : ℝ) ≤ 3 := by exact_mod_cast hk
                                             linarith)
  simpa only [Real.rpow_natCast] using h

private lemma sqrt_D_le {c : RefList} {K : ℝ} (hK : 1 ≤ K) (x : NearSite c K) (hc : c.Good) :
    x.D * x.r ^ 16 ≤ K ^ 3 ∧ Real.sqrt x.D * x.r ^ 8 ≤ K ^ 2 ∧ x.D ≤ K ^ 2 * Real.sqrt x.D ∧
      Real.sqrt x.Db ≤ K ^ 2 * Real.sqrt x.D := by
  have hr := x.r_pos hc
  have hr1 := x.r_one hc
  have hk : 0 < K := by linarith
  have hD0 := x.D_nonneg
  have hDb0 := x.Db_nonneg
  have h1 : x.Db ≤ (x.r ^ 16)⁻¹ := ENNReal.toReal_le_of_le_ofReal (by positivity) x.small
  have h2 : x.D ≤ K ^ 3 * x.Db := by
    rw [x.D_eq]
    have h3 := x.dens_hi
    have h4 := x.rad_hi
    have h5 := x.mass.le
    have h6 := bulkRadius_nonneg x.g
    calc _ ≤ K ^ 2 * K * x.Db := by gcongr
      _ = _ := by ring
  have h3 : x.D * x.r ^ 16 ≤ K ^ 3 := by
    calc _ ≤ K ^ 3 * (x.r ^ 16)⁻¹ * x.r ^ 16 := by gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = K ^ 3 := by field_simp
  have hK34 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have h4 : Real.sqrt x.D * x.r ^ 8 ≤ K ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hD0, ← pow_mul, ← pow_mul]
    exact h3.trans hK34
  refine ⟨h3, h4, ?_, ?_⟩
  · have h5 : Real.sqrt x.D ≤ K ^ 2 := by
      calc Real.sqrt x.D ≤ Real.sqrt x.D * x.r ^ 8 := le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hr1)
        _ ≤ _ := h4
    calc x.D = Real.sqrt x.D * Real.sqrt x.D := (Real.mul_self_sqrt hD0).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
  · rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hD0]
    calc x.Db ≤ K ^ 3 * x.D := x.Db_le hK
      _ ≤ (K ^ 2) ^ 2 * x.D := by rw [← pow_mul]; exact mul_le_mul_of_nonneg_right hK34 hD0

/-- Powers of the radius times `A³` are at most `C A²`. -/
private lemma rad_cube {c : RefList} (hc : c.Good) :
    ∃ C ≥ (1 : ℝ), ∀ {K : ℝ} (x : NearSite c K), ∀ k ≤ (24 : ℕ), x.r ^ k * x.A ^ 3 ≤ C * x.A ^ 2 := by
  obtain ⟨C, hC, h⟩ := radius_pow hc
  refine ⟨C, hC, fun {K} x k hk => ?_⟩
  have hA := x.A_pos
  have h1 := h x.ε ⟨x.adm.ε_pos, x.adm.ε_le⟩ x.t x.adm.t_nonneg k (by omega)
  have h2 : x.A ^ (-((k : ℝ) / 400)) ≤ x.A ^ (-(1 : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_ge hA x.A_one ?_
    have : (k : ℝ) ≤ 24 := by exact_mod_cast hk
    linarith
  rw [Real.rpow_neg_one] at h2
  calc x.r ^ k * x.A ^ 3 ≤ (C * x.A⁻¹) * x.A ^ 3 :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))) (by positivity)
    _ = C * x.A ^ 2 := by field_simp

/-- The integrals of `⟨v⟩ |G|` over the whole space are bounded. -/
private lemma near_G_total {c : RefList} (hc : c.Good) {K : ℝ} (hK : 1 ≤ K) (L : ℝ) :
    ∃ T ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L), (∫ v, ang v * |w.G v|) ≤ T ∧ (∫ v, ang v * x.g v) ≤ T := by
  obtain ⟨P, hP, hbox⟩ := near_fit_box hc hK L
  obtain ⟨C, hC, htail⟩ := NearAux.ball_tail hP hK 0 1
  have hk : 0 < K := by linarith
  refine ⟨K + 2 * C, by linarith, fun x w => ?_⟩
  obtain ⟨-, b1, b2⟩ := hbox x w
  have hr1 : K⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ hK
  obtain ⟨i1, h1, -⟩ := htail _ _ _ b1 0 1 (by simpa using hk.le) hr1 1 le_rfl
  obtain ⟨i2, h2, -⟩ := htail _ _ _ b2 0 1 (by simpa using hk.le) hr1 1 le_rfl
  simp only [pow_one] at i1 h1 i2 h2
  have hS := (x.adm.box_τ)
  have hτ0 : 0 < x.R.τ x.t x.y := hc.m_pos.trans_le hS.1
  have hθ0 : 0 < x.R.θ x.t x.y := hc.m_pos.trans_le x.adm.box_θ.1
  have hgas0 : ∀ v, 0 < x.R.gas x.t x.y v := fun v => maxwellian_pos (inv_pos.2 hτ0) hθ0 _ v
  have hM0 : ∀ v, 0 < w.M v := fun v =>
    maxwellian_pos (mul_pos x.mass w.α_pos) (mul_pos (pow_pos (bulkRadius_pos x.fin.nonneg x.mass) 2) w.θ_pos) _ v
  have i3 : Integrable fun v => ang v ^ 2 * |x.g v - x.R.gas x.t x.y v| :=
    ang_sq_diff_int (S := x.R.state x.t x.y) (inv_pos.2 hτ0) hθ0 x.fin
  have hsq : Real.sqrt (velEnt x.g (x.R.gas x.t x.y)) ≤ 1 := by
    exact Real.sqrt_le_one.2 x.ent1
  have h3 : (∫ v, ang v ^ 2 * |x.g v - x.R.gas x.t x.y v|) ≤ K :=
    x.close.trans (mul_le_of_le_one_right hk.le hsq)
  have hang : ∀ v, ang v ≤ ang v ^ 2 := fun v => by
    have := one_le_ang v; nlinarith
  have hG : ∀ v, ang v * |w.G v| ≤ ang v ^ 2 * |x.g v - x.R.gas x.t x.y v| + ang v * x.R.gas x.t x.y v + ang v * w.M v := by
    intro v
    have ha := ang_pos v
    have h4 : |w.G v| ≤ |x.g v - x.R.gas x.t x.y v| + x.R.gas x.t x.y v + w.M v := by
      have e : w.G v = (x.g v - x.R.gas x.t x.y v) + x.R.gas x.t x.y v + -(w.M v) := by unfold NearFit.G; ring
      rw [e]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg, abs_of_pos (hgas0 v), abs_of_pos (hM0 v)]
    have h5 := mul_le_mul_of_nonneg_left h4 ha.le
    have h6 := mul_le_mul_of_nonneg_right (hang v) (abs_nonneg (x.g v - x.R.gas x.t x.y v))
    linarith
  have hg : ∀ v, ang v * x.g v ≤ ang v ^ 2 * |x.g v - x.R.gas x.t x.y v| + ang v * x.R.gas x.t x.y v := by
    intro v
    have h4 := le_abs_self (x.g v - x.R.gas x.t x.y v)
    have h5 := mul_le_mul_of_nonneg_left h4 (ang_pos v).le
    have h6 := mul_le_mul_of_nonneg_right (hang v) (abs_nonneg (x.g v - x.R.gas x.t x.y v))
    linarith
  have i4 : Integrable fun v => ang v * |w.G v| := by simpa only [pow_one] using near_G_ang w 1 (by norm_num)
  have i5 : Integrable fun v => ang v * x.g v := by
    obtain ⟨p, hp, Kp, -, hg, -, -⟩ := near_G_pbd w
    have := hg.integrable (k := (1 : ℝ)) (by linarith)
    simpa only [Real.rpow_one, abs_of_nonneg (x.fin.nonneg _)] using this
  constructor
  · refine (integral_mono i4 ((i3.add i2).add i1) hG).trans ?_
    rw [integral_add' (i3.add i2) i1, integral_add' i3 i2]
    exact (add_le_add (add_le_add h3 h2) h1).trans (by linarith)
  · refine (integral_mono i5 (i3.add i2) hg).trans ?_
    rw [integral_add' i3 i2]
    exact (add_le_add h3 h2).trans (by linarith)

/-- The fast particles: outside of the ball with the radius `λ R r_b` the integral of `⟨v⟩ |G|` is at most `C (𝔇 + A³)`. -/
private lemma near_tail {c : RefList} (hc : c.Good) {K : ℝ} (hK : 1 ≤ K) (L : ℝ) {l : ℝ} (hl : 0 < l) :
    ∃ P ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L),
      (∫ v in (Metric.closedBall (bulkCenter x.g) (l * x.r * bulkRadius x.g))ᶜ, ang v * |w.G v|) ≤ P * (x.D + x.A ^ 3) := by
  obtain ⟨N, hN0, hN⟩ := near_choose_N hc
  obtain ⟨T, hT, htot⟩ := near_G_total hc hK L
  obtain ⟨Cf, hCf, hfast⟩ := PressAux.fast_first
  obtain ⟨CN, hCN, hf⟩ := hfast N
  obtain ⟨P₀, hP₀, hbox⟩ := near_fit_box hc hK L
  obtain ⟨Ct, hCt, htail⟩ := NearAux.ball_tail hP₀ (le_refl (1 : ℝ)) N 1
  have hk : 0 < K := by linarith
  have hlN : 0 < (l ^ N)⁻¹ := by positivity
  set P := 3 * K ^ 2 * (2 * Cf * K ^ 3 + (2 * CN + Ct) * (l ^ N)⁻¹) + T * (2 / l) ^ N with hP
  have hP1 : 0 ≤ P := by positivity
  refine ⟨1 + P, by linarith, fun x w => ?_⟩
  have hr := x.r_pos hc
  have hA := x.A_pos
  have hD0 := x.D_nonneg
  have hDb0 := x.Db_nonneg
  have hrb := bulkRadius_pos x.fin.nonneg x.mass
  have hrad : (x.r ^ N)⁻¹ ≤ x.A ^ 3 := near_radius_tail hc hN x.adm
  have hDA : 0 ≤ x.D + x.A ^ 3 := by positivity
  have i0 : Integrable fun v => ang v * |w.G v| := by simpa only [pow_one] using near_G_ang w 1 (by norm_num)
  rcases le_total 2 (l * x.r) with h2 | h2
  · rw [NearAux.affine_compl (bulkCenter x.g) hrb (l * x.r)]
    have hnorm := isNormal_bulkScale x.fin x.mass
    have h3 := hf (bulkScale x.g) hnorm x.Db_finite (l * x.r) h2
    obtain ⟨b0, -, -⟩ := hbox x w
    obtain ⟨iM, -, h4⟩ := htail _ _ _ b0 0 1 (by simp) (by norm_num) (l * x.r) (by linarith)
    simp only [pow_one, mul_one] at iM h4
    have hlr : ((l * x.r) ^ N)⁻¹ ≤ (l ^ N)⁻¹ * x.A ^ 3 := by
      rw [mul_pow, mul_inv]
      exact mul_le_mul_of_nonneg_left hrad hlN.le
    have hM0 : ∀ z, 0 < maxwellian w.α w.U w.θ z := maxwellian_pos w.α_pos w.θ_pos _
    have hgm0 := hnorm.nonneg
    have ig : Integrable fun z => ‖z‖ * bulkScale x.g z := tb_norm_int hnorm.fin
    have hpt : ∀ z ∈ (Metric.closedBall (0 : Vec3) (l * x.r))ᶜ,
        ang (bulkCenter x.g + bulkRadius x.g • z) * |w.G (bulkCenter x.g + bulkRadius x.g • z)| ≤
          (bulkRadius x.g ^ 3)⁻¹ * (3 * K ^ 2 * (2 * (‖z‖ * bulkScale x.g z) + ang z * maxwellian w.α w.U w.θ z)) := by
      intro z hz
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have h5 : |w.G (bulkCenter x.g + bulkRadius x.g • z)| =
          (bulkRadius x.g ^ 3)⁻¹ * (dens x.g * |bulkScale x.g z - maxwellian w.α w.U w.θ z|) := by
        have h6 := congrArg abs (near_G_scaled w z)
        rw [abs_mul, abs_mul, abs_of_pos (pow_pos hrb 3), abs_of_pos x.mass] at h6
        rw [← h6]; field_simp
      have h7 := NearAux.ang_affine hK x.center hrb.le x.rad_hi z
      have h8 : |bulkScale x.g z - maxwellian w.α w.U w.θ z| ≤ bulkScale x.g z + maxwellian w.α w.U w.θ z := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (hgm0 z), abs_of_pos (hM0 z)]
      have h9 : ang z ≤ 2 * ‖z‖ := by
        have := ang_sq z
        have h10 := ang_pos z
        nlinarith
      have ha := ang_pos z
      rw [h5]
      have hq0 := x.mass
      have hq1 := hgm0 z
      have hq2 := (hM0 z).le
      calc _ ≤ 3 * K * ang z * ((bulkRadius x.g ^ 3)⁻¹ * (K * (bulkScale x.g z + maxwellian w.α w.U w.θ z))) :=
            mul_le_mul h7 (mul_le_mul_of_nonneg_left (mul_le_mul x.dens_hi h8 (abs_nonneg _) hk.le) (by positivity))
              (by positivity) (by positivity)
        _ = (bulkRadius x.g ^ 3)⁻¹ * (3 * K ^ 2 * (ang z * bulkScale x.g z + ang z * maxwellian w.α w.U w.θ z)) := by ring
        _ ≤ _ := by
            have h11 := mul_le_mul_of_nonneg_right h9 (hgm0 z)
            have : ang z * bulkScale x.g z ≤ 2 * (‖z‖ * bulkScale x.g z) := by linarith
            gcongr
    have hiR : Integrable fun z => (bulkRadius x.g ^ 3)⁻¹ * (3 * K ^ 2 * (2 * (‖z‖ * bulkScale x.g z) +
        ang z * maxwellian w.α w.U w.θ z)) := (((ig.const_mul 2).add iM).const_mul _).const_mul _
    have hnn : ∀ z, 0 ≤ ang (bulkCenter x.g + bulkRadius x.g • z) * |w.G (bulkCenter x.g + bulkRadius x.g • z)| := fun z =>
      mul_nonneg (ang_pos _).le (abs_nonneg _)
    have h5 : (∫ z in (Metric.closedBall (0 : Vec3) (l * x.r))ᶜ,
        ang (bulkCenter x.g + bulkRadius x.g • z) * |w.G (bulkCenter x.g + bulkRadius x.g • z)|) ≤
        (bulkRadius x.g ^ 3)⁻¹ * (3 * K ^ 2 * (2 * (Cf * x.Db + CN * ((l * x.r) ^ N)⁻¹) + Ct * ((l * x.r) ^ N)⁻¹)) := by
      refine (integral_mono_of_nonneg (Eventually.of_forall hnn) hiR.integrableOn
        ((ae_restrict_iff' Metric.isClosed_closedBall.measurableSet.compl).2 (Eventually.of_forall hpt))).trans ?_
      rw [integral_const_mul, integral_const_mul, integral_add (ig.const_mul 2).integrableOn iM.integrableOn, integral_const_mul]
      have h6 : (∫ v in (Metric.closedBall (0 : Vec3) (l * x.r))ᶜ, ‖v‖ * bulkScale x.g v) ≤
        Cf * x.Db + CN * ((l * x.r) ^ N)⁻¹ := h3
      gcongr
    have h6 : bulkRadius x.g ^ 3 * ((bulkRadius x.g ^ 3)⁻¹ * (3 * K ^ 2 * (2 * (Cf * x.Db + CN * ((l * x.r) ^ N)⁻¹) +
        Ct * ((l * x.r) ^ N)⁻¹))) = 3 * K ^ 2 * (2 * Cf * x.Db + (2 * CN + Ct) * ((l * x.r) ^ N)⁻¹) := by
      field_simp
      ring
    refine (mul_le_mul_of_nonneg_left h5 (pow_pos hrb 3).le).trans ?_
    rw [h6]
    have hCNt : 0 ≤ 2 * CN + Ct := by linarith
    calc 3 * K ^ 2 * (2 * Cf * x.Db + (2 * CN + Ct) * ((l * x.r) ^ N)⁻¹)
        ≤ 3 * K ^ 2 * (2 * Cf * (K ^ 3 * x.D) + (2 * CN + Ct) * ((l ^ N)⁻¹ * x.A ^ 3)) := by
          have := x.Db_le hK
          gcongr
      _ ≤ 3 * K ^ 2 * (2 * Cf * K ^ 3 + (2 * CN + Ct) * (l ^ N)⁻¹) * (x.D + x.A ^ 3) := by
          have n1 : 0 ≤ 2 * Cf * K ^ 3 * x.A ^ 3 := by positivity
          have n2 : 0 ≤ (2 * CN + Ct) * (l ^ N)⁻¹ * x.D := by positivity
          have n3 : 2 * Cf * (K ^ 3 * x.D) + (2 * CN + Ct) * ((l ^ N)⁻¹ * x.A ^ 3) ≤
              (2 * Cf * K ^ 3 + (2 * CN + Ct) * (l ^ N)⁻¹) * (x.D + x.A ^ 3) := by linarith
          calc _ ≤ 3 * K ^ 2 * ((2 * Cf * K ^ 3 + (2 * CN + Ct) * (l ^ N)⁻¹) * (x.D + x.A ^ 3)) := by gcongr
            _ = _ := by ring
      _ ≤ (1 + P) * (x.D + x.A ^ 3) := by
          refine mul_le_mul_of_nonneg_right ?_ hDA
          have : 0 ≤ T * (2 / l) ^ N := by positivity
          rw [hP]; linarith
  · have h3 : (∫ v in (Metric.closedBall (bulkCenter x.g) (l * x.r * bulkRadius x.g))ᶜ, ang v * |w.G v|) ≤ T :=
      (setIntegral_le_integral i0 (Eventually.of_forall fun v => mul_nonneg (ang_pos v).le (abs_nonneg _))).trans (htot x w).1
    have h4 : 1 ≤ (2 / l) ^ N * x.A ^ 3 := by
      have h5 : x.r ^ N ≤ (2 / l) ^ N := pow_le_pow_left₀ hr.le (by rw [le_div_iff₀ hl]; linarith) N
      calc (1 : ℝ) = x.r ^ N * (x.r ^ N)⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul h5 hrad (by positivity) (by positivity)
    calc _ ≤ T * 1 := by rw [mul_one]; exact h3
      _ ≤ T * ((2 / l) ^ N * x.A ^ 3) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = T * (2 / l) ^ N * x.A ^ 3 := by ring
      _ ≤ (1 + P) * (x.D + x.A ^ 3) := by
          refine mul_le_mul ?_ (by linarith) (by positivity) (by linarith)
          have : 0 ≤ 3 * K ^ 2 * (2 * Cf * K ^ 3 + (2 * CN + Ct) * (l ^ N)⁻¹) := by positivity
          rw [hP]; linarith

private lemma near_distance {c : RefList} (hc : c.Good)
    {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ P ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L), NearDistance w P := by
  obtain ⟨P₁, hP₁, htail⟩ := near_tail hc hK L (one_pos)
  have hk : 0 < K := by linarith
  set P₂ := (3 * K) ^ 4 * K * (L * K ^ 2 + L) with hP₂
  have hP₂0 : 0 ≤ P₂ := by positivity
  refine ⟨P₂ + P₁ * (K ^ 2 + 1), by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ P₁) (sq_nonneg K)], fun x w => ?_⟩
  have hr := x.r_pos hc
  have hr1 := x.r_one hc
  have hA := x.A_pos
  have hrb := bulkRadius_pos x.fin.nonneg x.mass
  have hsD := Real.sqrt_nonneg x.D
  have hD0 := x.D_nonneg
  obtain ⟨-, -, hD2, hDb⟩ := sqrt_D_le hK x hc
  have hr3 : 1 ≤ x.r ^ 3 := one_le_pow₀ hr1
  have hX : 0 ≤ x.r ^ 3 * Real.sqrt x.D + x.A ^ 3 := by positivity
  obtain ⟨p, hp, Kp, hKp, -, -, hG⟩ := near_G_pbd w
  have i0 : Integrable fun v => ang v * |w.G v| := by simpa only [pow_one] using near_G_ang w 1 (by norm_num)
  have hGi : Integrable fun v => |w.G v| := by
    have := near_G_ang w 0 (by norm_num)
    simpa only [pow_zero, one_mul] using this
  have hcomp : IsCompact (Metric.closedBall (bulkCenter x.g) (x.r * bulkRadius x.g)) := isCompact_closedBall _ _
  have i4 : IntegrableOn (fun v => ang v ^ 4 * |w.G v|) (Metric.closedBall (bulkCenter x.g) (x.r * bulkRadius x.g)) :=
    IntegrableOn.continuousOn_mul (ErrDenseAux.continuous_ang.pow 4).continuousOn hGi.integrableOn hcomp
  -- the integral over the ball
  have hball : (∫ v in Metric.closedBall (bulkCenter x.g) (x.r * bulkRadius x.g), ang v ^ 4 * |w.G v|) ≤
      P₂ * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3) := by
    rw [NearAux.affine_set (bulkCenter x.g) hrb x.r]
    have hnorm := isNormal_bulkScale x.fin x.mass
    have hMi : Integrable (maxwellian w.α w.U w.θ) := PressAux.maxw_int w.α_pos w.θ_pos _
    have hdi : Integrable fun z => |bulkScale x.g z - maxwellian w.α w.U w.θ z| := (hnorm.integrable.sub hMi).abs
    have i5 : IntegrableOn (fun z => ang z ^ 4 * |bulkScale x.g z - maxwellian w.α w.U w.θ z|) (Metric.closedBall (0 : Vec3) x.r) :=
      IntegrableOn.continuousOn_mul (ErrDenseAux.continuous_ang.pow 4).continuousOn hdi.integrableOn (isCompact_closedBall _ _)
    have hpt : ∀ z, ang (bulkCenter x.g + bulkRadius x.g • z) ^ 4 * |w.G (bulkCenter x.g + bulkRadius x.g • z)| ≤
        (bulkRadius x.g ^ 3)⁻¹ * ((3 * K) ^ 4 * K * (ang z ^ 4 * |bulkScale x.g z - maxwellian w.α w.U w.θ z|)) := by
      intro z
      have h5 : |w.G (bulkCenter x.g + bulkRadius x.g • z)| =
          (bulkRadius x.g ^ 3)⁻¹ * (dens x.g * |bulkScale x.g z - maxwellian w.α w.U w.θ z|) := by
        have h6 := congrArg abs (near_G_scaled w z)
        rw [abs_mul, abs_mul, abs_of_pos (pow_pos hrb 3), abs_of_pos x.mass] at h6
        rw [← h6]; field_simp
      have h7 := pow_le_pow_left₀ (ang_pos _).le (NearAux.ang_affine hK x.center hrb.le x.rad_hi z) 4
      have ha := ang_pos z
      rw [h5]
      have hq0 := x.mass
      calc _ ≤ (3 * K * ang z) ^ 4 * ((bulkRadius x.g ^ 3)⁻¹ * (K * |bulkScale x.g z - maxwellian w.α w.U w.θ z|)) :=
            mul_le_mul h7 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right x.dens_hi (abs_nonneg _)) (by positivity))
              (by positivity) (by positivity)
        _ = _ := by ring
    have h8 : (∫ z in Metric.closedBall (0 : Vec3) x.r,
        ang (bulkCenter x.g + bulkRadius x.g • z) ^ 4 * |w.G (bulkCenter x.g + bulkRadius x.g • z)|) ≤
        (bulkRadius x.g ^ 3)⁻¹ * ((3 * K) ^ 4 * K * (L * x.r ^ 3 * Real.sqrt x.Db + L * x.A ^ 3)) := by
      refine (integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (pow_nonneg (ang_pos _).le 4) (abs_nonneg _))
        ((i5.const_mul _).const_mul _) (Eventually.of_forall hpt)).trans ?_
      rw [integral_const_mul, integral_const_mul]
      have := w.bounds.dist
      gcongr
      exact this
    refine (mul_le_mul_of_nonneg_left h8 (pow_pos hrb 3).le).trans ?_
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos hrb 3).ne', one_mul, hP₂]
    have h9 : L * x.r ^ 3 * Real.sqrt x.Db + L * x.A ^ 3 ≤ (L * K ^ 2 + L) * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3) := by
      have n1 : L * x.r ^ 3 * Real.sqrt x.Db ≤ L * x.r ^ 3 * (K ^ 2 * Real.sqrt x.D) := by gcongr
      have n2 : 0 ≤ L * (x.r ^ 3 * Real.sqrt x.D) := by positivity
      have n3 : 0 ≤ L * K ^ 2 * x.A ^ 3 := by positivity
      linarith
    calc _ ≤ (3 * K) ^ 4 * K * ((L * K ^ 2 + L) * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3)) := by gcongr
      _ = _ := by ring
  have hout := htail x w
  rw [one_mul] at hout
  have hDX : x.D + x.A ^ 3 ≤ (K ^ 2 + 1) * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3) := by
    have n1 : K ^ 2 * Real.sqrt x.D ≤ K ^ 2 * (x.r ^ 3 * Real.sqrt x.D) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hsD hr3) (by positivity)
    have n2 : 0 ≤ x.r ^ 3 * Real.sqrt x.D := by positivity
    have n3 : 0 ≤ K ^ 2 * x.A ^ 3 := by positivity
    linarith
  refine ⟨⟨p, hp, hG.sup_lt_top⟩, ?_, ?_⟩
  · have hset : MeasurableSet (Metric.closedBall (bulkCenter x.g) (x.r * bulkRadius x.g)) := Metric.isClosed_closedBall.measurableSet
    rw [← integral_add_compl hset i0]
    have h1 : (∫ v in Metric.closedBall (bulkCenter x.g) (x.r * bulkRadius x.g), ang v * |w.G v|) ≤
        ∫ v in Metric.closedBall (bulkCenter x.g) (x.r * bulkRadius x.g), ang v ^ 4 * |w.G v| := by
      refine integral_mono i0.integrableOn i4 fun v => ?_
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc ang v = ang v ^ 1 := (pow_one _).symm
        _ ≤ ang v ^ 4 := pow_le_pow_right₀ (one_le_ang v) (by norm_num)
    have h2 : P₁ * (x.D + x.A ^ 3) ≤ P₁ * (K ^ 2 + 1) * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hDX (by linarith)
    rw [add_mul]
    exact add_le_add (h1.trans hball) (hout.trans h2)
  · refine hball.trans (mul_le_mul_of_nonneg_right ?_ hX)
    have : 0 ≤ P₁ * (K ^ 2 + 1) := by positivity
    linarith

/-! ### The gas in the ball, continued by the Maxwellian -/

/-- `f` in the ball `𝖡₀` and `M_b` outside of it. The local Maxwellian of this function is `M_b`. -/
def nearB {c : RefList} {K L : ℝ} {x : NearSite c K} (w : NearFit x L) (v : Vec3) : ℝ :=
  w.M v + x.ball.indicator w.G v

private lemma near_smul_apply {s : Set Vec3} {g : Vec3 → ℝ} (hg : IntegrableOn (fun v : Vec3 => g v • v) s) (i : Fin 3) :
    (∫ v in s, g v • v) i = ∫ v in s, g v * v i := by
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hg
  simpa [EuclideanSpace.proj, smul_eq_mul] using hproj.symm

private lemma near_orth {c : RefList} {K L : ℝ} {x : NearSite c K} (w : NearFit x L) :
    (∫ v in x.ball, w.G v) = 0 ∧ (∫ v in x.ball, w.G v • v) = 0 ∧ (∫ v in x.ball, w.G v * ‖v‖ ^ 2) = 0 := by
  have hr := bulkRadius_pos x.fin.nonneg x.mass
  have hr3 := pow_pos hr 3
  set Uc := bulkCenter x.g
  set rb := bulkRadius x.g
  set d : Vec3 → ℝ := fun z => bulkScale x.g z - maxwellian w.α w.U w.θ z with hd
  have hG : ∀ z, w.G (Uc + rb • z) = (rb ^ 3)⁻¹ * (dens x.g * d z) := fun z => by
    have h := near_G_scaled w z
    change w.G (Uc + rb • z) = (rb ^ 3)⁻¹ * (dens x.g * (bulkScale x.g z - maxwellian w.α w.U w.θ z))
    rw [← h]
    exact (inv_mul_cancel_left₀ hr3.ne' _).symm
  obtain ⟨m0, m1, m2⟩ := w.moments
  have hnorm := isNormal_bulkScale x.fin x.mass
  have hMi : Integrable (maxwellian w.α w.U w.θ) := PressAux.maxw_int w.α_pos w.θ_pos _
  have hdi : Integrable d := hnorm.integrable.sub hMi
  have hc : IsCompact (Metric.closedBall (0 : Vec3) x.r) := isCompact_closedBall _ _
  have i0 := hdi.integrableOn (s := Metric.closedBall (0 : Vec3) x.r)
  have i1 : IntegrableOn (fun z => d z • z) (Metric.closedBall (0 : Vec3) x.r) :=
    IntegrableOn.smul_continuousOn i0 continuousOn_id hc
  have i2 : IntegrableOn (fun z => d z * ‖z‖ ^ 2) (Metric.closedBall (0 : Vec3) x.r) :=
    IntegrableOn.mul_continuousOn i0 (continuous_norm.pow 2).continuousOn hc
  -- the coordinates
  have hco : ∀ i : Fin 3, (∫ z in Metric.closedBall (0 : Vec3) x.r, d z * z i) = 0 := by
    intro i
    have h1 := near_smul_apply i1 i
    rw [m1] at h1
    simpa using h1.symm
  have ico : ∀ i : Fin 3, IntegrableOn (fun z => d z * z i) (Metric.closedBall (0 : Vec3) x.r) := fun i =>
    IntegrableOn.mul_continuousOn i0 (by fun_prop) hc
  have h0 : (∫ z in Metric.closedBall (0 : Vec3) x.r, d z) = 0 := m0
  have h2 : (∫ z in Metric.closedBall (0 : Vec3) x.r, d z * ‖z‖ ^ 2) = 0 := m2
  have gen : ∀ φ : Vec3 → ℝ, (∫ v in x.ball, w.G v * φ v) =
      dens x.g * ∫ z in Metric.closedBall (0 : Vec3) x.r, d z * φ (Uc + rb • z) := by
    intro φ
    have h3 := NearAux.affine_set Uc hr x.r (fun v => w.G v * φ v)
    rw [show x.ball = Metric.closedBall Uc (x.r * rb) from rfl, h3, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hG z]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · have h3 := gen fun _ => 1
    simp only [mul_one] at h3
    rw [h3, h0, mul_zero]
  · have hGi : IntegrableOn (fun v => w.G v • v) x.ball := by
      have h3 : Integrable w.G := by
        obtain ⟨p, hp, Kp, -, -, -, hG'⟩ := near_G_pbd w
        exact hG'.integrable_self hp
      exact IntegrableOn.smul_continuousOn h3.integrableOn continuousOn_id (isCompact_closedBall _ _)
    ext i
    rw [near_smul_apply hGi i, gen fun v => v i]
    have h3 : (∫ z in Metric.closedBall (0 : Vec3) x.r, d z * (Uc + rb • z) i) =
        Uc i * (∫ z in Metric.closedBall (0 : Vec3) x.r, d z) + rb * ∫ z in Metric.closedBall (0 : Vec3) x.r, d z * z i := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i0.const_mul _) ((ico i).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h3, h0, hco i]
    simp
  · rw [gen fun v => ‖v‖ ^ 2]
    have h3 : (∫ z in Metric.closedBall (0 : Vec3) x.r, d z * ‖Uc + rb • z‖ ^ 2) =
        ‖Uc‖ ^ 2 * (∫ z in Metric.closedBall (0 : Vec3) x.r, d z) +
          (2 * rb * Uc 0 * (∫ z in Metric.closedBall (0 : Vec3) x.r, d z * z 0) +
            2 * rb * Uc 1 * (∫ z in Metric.closedBall (0 : Vec3) x.r, d z * z 1) +
            2 * rb * Uc 2 * (∫ z in Metric.closedBall (0 : Vec3) x.r, d z * z 2)) +
          rb ^ 2 * ∫ z in Metric.closedBall (0 : Vec3) x.r, d z * ‖z‖ ^ 2 := by
      have j0 := i0.const_mul (‖Uc‖ ^ 2)
      have j1 := (ico 0).const_mul (2 * rb * Uc 0)
      have j2 := (ico 1).const_mul (2 * rb * Uc 1)
      have j3 := (ico 2).const_mul (2 * rb * Uc 2)
      have j4 := i2.const_mul (rb ^ 2)
      have e : (fun z => d z * ‖Uc + rb • z‖ ^ 2) = ((fun z => ‖Uc‖ ^ 2 * d z) + (((fun z => 2 * rb * Uc 0 * (d z * z 0)) +
          (fun z => 2 * rb * Uc 1 * (d z * z 1))) + fun z => 2 * rb * Uc 2 * (d z * z 2))) + fun z => rb ^ 2 * (d z * ‖z‖ ^ 2) := by
        funext z
        have h4 : ‖Uc + rb • z‖ ^ 2 = ‖Uc‖ ^ 2 + 2 * rb * (Uc 0 * z 0 + Uc 1 * z 1 + Uc 2 * z 2) + rb ^ 2 * ‖z‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          ring
        simp only [Pi.add_apply]
        rw [h4]
        ring
      rw [e, integral_add' (j0.add ((j1.add j2).add j3)) j4, integral_add' j0 ((j1.add j2).add j3), integral_add' (j1.add j2) j3,
        integral_add' j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [h3, h0, h2, hco 0, hco 1, hco 2]
    simp

private lemma near_loc {c : RefList} {K L : ℝ} {x : NearSite c K} (w : NearFit x L) {P : ℝ}
    (hb : ErrDenseAux.ParBox P (dens x.g * w.α) (bulkCenter x.g + bulkRadius x.g • w.U) (bulkRadius x.g ^ 2 * w.θ))
    (hP : 1 ≤ P := by assumption) :
    ∃ p > (6 : ℝ), ∃ Kp ≥ (0 : ℝ), ErrDenseAux.LocData p P Kp (nearB w) ∧ dens (nearB w) = dens x.g * w.α ∧
      meanV (nearB w) = bulkCenter x.g + bulkRadius x.g • w.U ∧ tempV (nearB w) = bulkRadius x.g ^ 2 * w.θ := by
  obtain ⟨p, hp, Kp, hKp, hg, hM, hG⟩ := near_G_pbd w
  have hbm := ball_meas x
  have hρ : 0 < dens x.g * w.α := mul_pos x.mass w.α_pos
  have hθ : 0 < bulkRadius x.g ^ 2 * w.θ := mul_pos (pow_pos (bulkRadius_pos x.fin.nonneg x.mass) 2) w.θ_pos
  have hM0 : ∀ v, 0 < w.M v := fun v => maxwellian_pos hρ hθ _ v
  obtain ⟨q1, q2, q3⟩ := LayerAux.mx_params hρ hθ (bulkCenter x.g + bulkRadius x.g • w.U)
  obtain ⟨o0, o1, o2⟩ := near_orth w
  have hIi : ErrDenseAux.PBd p Kp (x.ball.indicator w.G) := by
    refine ⟨w.G_meas.indicator hbm, ?_⟩
    filter_upwards [hG.bd] with v hv
    by_cases h : v ∈ x.ball
    · rw [indicator_of_mem h]; exact hv
    · rw [indicator_of_notMem h, abs_zero]; exact (abs_nonneg _).trans hv
  have hBb : ErrDenseAux.PBd p (Kp + Kp) (nearB w) := hM.add hIi
  have iM := hM.integrable_self hp
  have iI := hIi.integrable_self hp
  have iMs := hM.integrable_smul hp
  have iIs := hIi.integrable_smul hp
  have iMq := hM.integrable_norm_sq hp
  have iIq := hIi.integrable_norm_sq hp
  have hd : dens (nearB w) = dens w.M := by
    unfold dens nearB
    rw [integral_add iM iI, integral_indicator hbm, o0, add_zero]
  have hs : (∫ v, nearB w v • v) = ∫ v, w.M v • v := by
    unfold nearB
    simp only [add_smul]
    rw [integral_add iMs iIs]
    have h1 : (∫ v, x.ball.indicator w.G v • v) = ∫ v in x.ball, w.G v • v := by
      rw [← integral_indicator hbm]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      by_cases h : v ∈ x.ball
      · simp only [indicator_of_mem h]
      · simp only [indicator_of_notMem h, zero_smul]
    rw [h1, o1, add_zero]
  have hm : meanV (nearB w) = meanV w.M := by unfold meanV; rw [hd, hs]
  have hsq : ∀ a : Vec3, (∫ v, ‖v - a‖ ^ 2 * nearB w v) = ∫ v, ‖v - a‖ ^ 2 * w.M v := by
    intro a
    have e : ∀ f : Vec3 → ℝ, Integrable f → Integrable (fun v => f v • v) → Integrable (fun v => f v * ‖v‖ ^ 2) →
        (∫ v, ‖v - a‖ ^ 2 * f v) = (∫ v, f v * ‖v‖ ^ 2) - 2 * inner ℝ a (∫ v, f v • v) + ‖a‖ ^ 2 * ∫ v, f v := by
      intro f h1 h2 h3
      have e0 : (fun v => ‖v - a‖ ^ 2 * f v) = ((fun v => f v * ‖v‖ ^ 2) - fun v => 2 * inner ℝ a (f v • v)) +
          fun v => ‖a‖ ^ 2 * f v := by
        funext v
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm a v]
        ring
      rw [e0, integral_add' (h3.sub ((h2.const_inner a).const_mul 2)) (h1.const_mul _),
        integral_sub' h3 ((h2.const_inner a).const_mul 2), integral_const_mul, integral_const_mul, integral_inner h2 a]
    have hq : (∫ v, nearB w v * ‖v‖ ^ 2) = ∫ v, w.M v * ‖v‖ ^ 2 := by
      unfold nearB
      simp only [add_mul]
      rw [integral_add iMq iIq]
      have h1 : (∫ v, x.ball.indicator w.G v * ‖v‖ ^ 2) = ∫ v in x.ball, w.G v * ‖v‖ ^ 2 := by
        rw [← integral_indicator hbm]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        by_cases h : v ∈ x.ball
        · simp only [indicator_of_mem h]
        · simp only [indicator_of_notMem h, zero_mul]
      rw [h1, o2, add_zero]
    rw [e _ (hBb.integrable_self hp) (hBb.integrable_smul hp) (hBb.integrable_norm_sq hp), e _ iM iMs iMq, hq, hs,
      show (∫ v, nearB w v) = ∫ v, w.M v from hd]
  have ht : tempV (nearB w) = tempV w.M := by unfold tempV; rw [hd, hm, hsq]
  have q1' : dens w.M = dens x.g * w.α := q1
  have q2' : meanV w.M = bulkCenter x.g + bulkRadius x.g • w.U := q2
  have q3' : tempV w.M = bulkRadius x.g ^ 2 * w.θ := q3
  have hlM : locMax (nearB w) = w.M := by unfold locMax; rw [hd, hm, ht, q1', q2', q3']; rfl
  refine ⟨p, hp, Kp + Kp, by linarith, ⟨hp, hP, fun v => ?_, hBb, ?_, ?_⟩, hd.trans q1', hm.trans q2', ht.trans q3'⟩
  · unfold nearB
    by_cases h : v ∈ x.ball
    · rw [indicator_of_mem h]
      have : w.M v + w.G v = x.g v := by unfold NearFit.G; ring
      rw [this]; exact x.fin.nonneg v
    · rw [indicator_of_notMem h, add_zero]; exact (hM0 v).le
  · rw [hlM]; exact hM.mono (by linarith)
  · rw [hd, hm, ht, q1', q2', q3']; exact hb

private lemma near_parameters {c : RefList} (hc : c.Good)
    {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ P ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L), NearParameters w P := by
  obtain ⟨P, hP, hbox⟩ := near_fit_box hc hK L
  obtain ⟨N, hN0, hN⟩ := near_choose_N hc
  obtain ⟨C₂, hC₂, htail⟩ := NearAux.ball_tail hP hK N 2
  obtain ⟨T, hT, htot⟩ := near_G_total hc hK L
  obtain ⟨C, hC, hpar⟩ := ErrDenseAux.parDist_le hP (N := T + C₂) (by linarith)
  have hk : 0 < K := by linarith
  refine ⟨C * (K + 2 * C₂), one_le_mul_of_one_le_of_one_le hC (by linarith), fun x w => ?_⟩
  obtain ⟨-, b1, b2⟩ := hbox x w
  obtain ⟨p, hp, Kp, hKp, hloc, hd, hm, ht⟩ := near_loc w b1
  have hA := x.A_pos
  have hr1 := x.r_one hc
  have hrad : (x.r ^ N)⁻¹ ≤ x.A ^ 3 := near_radius_tail hc hN x.adm
  obtain ⟨i1, h1, t1⟩ := htail _ _ _ b1 (bulkCenter x.g) (bulkRadius x.g) x.center x.rad_lo x.r hr1
  obtain ⟨i2, h2, t2⟩ := htail _ _ _ b2 (bulkCenter x.g) (bulkRadius x.g) x.center x.rad_lo x.r hr1
  have hτ0 : 0 < x.R.τ x.t x.y := hc.m_pos.trans_le x.adm.box_τ.1
  have hθ0 : 0 < x.R.θ x.t x.y := hc.m_pos.trans_le x.adm.box_θ.1
  have hgas0 : ∀ v, 0 < maxwellian (x.R.τ x.t x.y)⁻¹ (x.R.u x.t x.y • e1) (x.R.θ x.t x.y) v := maxwellian_pos (inv_pos.2 hτ0) hθ0 _
  have hM0 : ∀ v, 0 < w.M v := fun v =>
    maxwellian_pos (mul_pos x.mass w.α_pos) (mul_pos (pow_pos (bulkRadius_pos x.fin.nonneg x.mass) 2) w.θ_pos) _ v
  obtain ⟨Km, hKm, hMb⟩ := ErrDenseAux.maxwellian_pbd hP (q := p) (by linarith)
  have hGi : Integrable fun v => ang v * |w.G v| := by simpa only [pow_one] using near_G_ang w 1 (by norm_num)
  have iM1 : Integrable fun v => ang v * w.M v := by
    refine i1.mono' (measurable_ang.mul w.M_fin.meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (hM0 v).le)]
    have := one_le_ang v
    exact mul_le_mul_of_nonneg_right (by nlinarith) (hM0 v).le
  have hw1 : wInt 1 (nearB w) ≤ T + C₂ := by
    unfold wInt
    simp only [Real.rpow_one]
    have hle : ∀ v, ang v * |nearB w v| ≤ ang v * |w.G v| + ang v ^ 2 * w.M v := by
      intro v
      have h3 := one_le_ang v
      have h4 : |nearB w v| ≤ |w.G v| + w.M v := by
        unfold nearB
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos (hM0 v), add_comm]
        refine add_le_add ?_ le_rfl
        by_cases hv : v ∈ x.ball
        · rw [indicator_of_mem hv]
        · rw [indicator_of_notMem hv, abs_zero]; exact abs_nonneg _
      have h5 := mul_le_mul_of_nonneg_left h4 (ang_pos v).le
      have h6 : ang v * w.M v ≤ ang v ^ 2 * w.M v := mul_le_mul_of_nonneg_right (by nlinarith) (hM0 v).le
      linarith
    refine (integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)) (hGi.add i1)
      (Eventually.of_forall hle)).trans ?_
    rw [integral_add' hGi i1]
    exact add_le_add (htot x w).1 h1
  have hbox' : ErrDenseAux.ParBox P (dens (nearB w)) (meanV (nearB w)) (tempV (nearB w)) := hloc.box
  have h3 := hpar p Kp Km (nearB w) _ _ _ hp hloc.bd hloc.nonneg (hMb _ _ _ b2) hbox' b2 hw1
  rw [hd, hm, ht] at h3
  have h4 : wInt 2 (fun v => nearB w v - maxwellian (x.R.τ x.t x.y)⁻¹ (x.R.u x.t x.y • e1) (x.R.θ x.t x.y) v) ≤
      (K + 2 * C₂) * (Real.sqrt x.e + x.A ^ 3) := by
    rw [wInt_two]
    have i3 : Integrable fun v => ang v ^ 2 * |x.g v - x.R.gas x.t x.y v| :=
      ang_sq_diff_int (S := x.R.state x.t x.y) (inv_pos.2 hτ0) hθ0 x.fin
    have hle : ∀ v, ang v ^ 2 * |nearB w v - maxwellian (x.R.τ x.t x.y)⁻¹ (x.R.u x.t x.y • e1) (x.R.θ x.t x.y) v| ≤
        ang v ^ 2 * |x.g v - x.R.gas x.t x.y v| + (x.ballᶜ.indicator (fun v => ang v ^ 2 * w.M v) v +
          x.ballᶜ.indicator (fun v => ang v ^ 2 * maxwellian (x.R.τ x.t x.y)⁻¹ (x.R.u x.t x.y • e1) (x.R.θ x.t x.y) v) v) := by
      intro v
      have ha : 0 ≤ ang v ^ 2 := sq_nonneg _
      by_cases hv : v ∈ x.ball
      · rw [indicator_of_notMem (by simpa using hv), indicator_of_notMem (by simpa using hv), add_zero, add_zero]
        have h5 : nearB w v = x.g v := by unfold nearB; rw [indicator_of_mem hv]; unfold NearFit.G; ring
        rw [h5]
        exact le_rfl
      · rw [indicator_of_mem (by simpa using hv), indicator_of_mem (by simpa using hv)]
        have h5 : nearB w v = w.M v := by unfold nearB; rw [indicator_of_notMem hv, add_zero]
        rw [h5]
        have h6 := abs_sub (w.M v) (maxwellian (x.R.τ x.t x.y)⁻¹ (x.R.u x.t x.y • e1) (x.R.θ x.t x.y) v)
        rw [abs_of_pos (hM0 v), abs_of_pos (hgas0 v)] at h6
        have h7 := mul_le_mul_of_nonneg_left h6 ha
        have h8 : 0 ≤ ang v ^ 2 * |x.g v - x.R.gas x.t x.y v| := mul_nonneg ha (abs_nonneg _)
        linarith
    have hbm := (ball_meas x).compl
    refine (integral_mono_of_nonneg (Eventually.of_forall fun v => mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (i3.add ((i1.indicator hbm).add (i2.indicator hbm))) (Eventually.of_forall hle)).trans ?_
    rw [integral_add' i3 ((i1.indicator hbm).add (i2.indicator hbm)), integral_add' (i1.indicator hbm) (i2.indicator hbm),
      integral_indicator hbm, integral_indicator hbm]
    have h5 : C₂ * (x.r ^ N)⁻¹ ≤ C₂ * x.A ^ 3 := mul_le_mul_of_nonneg_left hrad (by linarith)
    have h6 : (∫ v, ang v ^ 2 * |x.g v - x.R.gas x.t x.y v|) ≤ K * Real.sqrt x.e := x.close
    have n1 : 0 ≤ K * x.A ^ 3 := by positivity
    have n2 : 0 ≤ 2 * C₂ * Real.sqrt x.e := by positivity
    calc _ ≤ K * Real.sqrt x.e + (C₂ * (x.r ^ N)⁻¹ + C₂ * (x.r ^ N)⁻¹) := add_le_add h6 (add_le_add t1 t2)
      _ ≤ _ := by linarith
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
  unfold NearParameters
  unfold ErrDenseAux.parDist at h5
  rw [mul_assoc C]
  exact h5

/-- The correction is continuous and bounded. -/
private lemma near_phi {c : RefList} (hc : c.Good) (q : NearCut) :
    (∀ {K : ℝ} (x : NearSite c K), Continuous (x.φ q)) ∧ ∃ C ≥ (1 : ℝ), ∀ {K : ℝ} (x : NearSite c K) (v : Vec3),
      |x.φ q v| ≤ C * x.a * min (ang v) x.r ^ 3 ∧ |x.φ q v| ≤ C * x.a * x.r ^ 3 := by
  obtain ⟨C, hC, hb⟩ := phiII_bounds hc q.h₁ q.h₄ q.hδ
  refine ⟨fun x => ErrAux.continuous_corrector q.h₁.smooth.continuous q.h₄.smooth.continuous _ _ _ _ _, C, hC, fun {K} x v => ?_⟩
  have h1 : |x.φ q v| ≤ C * x.a * min (ang v) x.r ^ 3 := (hb x.ε x.R x.t x.y x.adm).2.1 v
  have ha := x.a_nonneg
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact pow_le_pow_left₀ (NearAux.min_nonneg_ang (x.r_one hc) v) (min_le_right _ _) 3

private lemma near_form_nonneg {c : RefList} (hc : c.Good) {K : ℝ} (x : NearSite c K) (q : NearCut) {f : Vec3 → ℝ}
    (hf : ∀ v, 0 ≤ f v) : 0 ≤ x.form q f := by
  have hθ : 0 < x.R.θ x.t x.y := hc.m_pos.trans_le x.adm.box_θ.1
  unfold NearSite.form quadForm
  refine mul_nonneg (by positivity) (integral_nonneg fun z => ?_)
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (hf _) (hf _))) (sq_nonneg _)

private lemma near_square {c : RefList} (hc : c.Good)
    {K : ℝ} (hK : 1 ≤ K) (q : NearCut) (x : NearSite c K)
    (hD : entProd x.g ≠ ⊤) :
    x.corr q ≠ ⊤ ∧
    x.D ≤ 2 * (x.corr q).toReal + 2 / c.m * x.form q x.g ∧
    -x.coll q - x.R.θ x.t x.y * x.D ≤
      -(x.R.θ x.t x.y * (x.corr q).toReal) + x.coll q + x.form q x.g := by
  obtain ⟨p, hp, W, hW⟩ := x.fin
  have hθ : 0 < x.R.θ x.t x.y := hc.m_pos.trans_le x.adm.box_θ.1
  obtain ⟨hcont, C, hC, hb⟩ := near_phi hc q
  obtain ⟨h1, h2, h3⟩ := complete_square hp hθ hW (φ := x.φ q) (hcont x).measurable
    (K := C * x.a * x.r ^ 3) (fun v => (hb x v).2) hD
  have hf0 : 0 ≤ x.form q x.g := near_form_nonneg hc x q x.fin.nonneg
  refine ⟨h1, ?_, ?_⟩
  · refine h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hf0))
    exact div_le_div_of_nonneg_left (by norm_num) hc.m_pos x.adm.box_θ.1
  · have h4 : x.R.θ x.t x.y * (x.corr q).toReal ≤ x.R.θ x.t x.y * x.D + 2 * x.coll q + x.form q x.g := h2
    linarith

/-- The integrals with the weights `⟨v⟩` and `⟨v⟩ min(⟨v⟩, R)⁶`. -/
private lemma near_weights {c : RefList} (hc : c.Good) {K : ℝ} (hK : 1 ≤ K) (L : ℝ) {P : ℝ} (hP : 1 ≤ P) :
    ∃ T ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L), NearDistance w P →
      Integrable (fun v => ang v * x.g v) ∧ Integrable (fun v => NearAux.cutW 6 x.r v * x.g v) ∧
      Integrable (fun v => ang v * x.R.gas x.t x.y v) ∧ Integrable (fun v => NearAux.cutW 6 x.r v * x.R.gas x.t x.y v) ∧
      (∫ v, ang v * x.g v) ≤ T ∧ (∫ v, NearAux.cutW 6 x.r v * x.g v) ≤ T ∧
      (∫ v, ang v * x.R.gas x.t x.y v) ≤ T ∧ (∫ v, NearAux.cutW 6 x.r v * x.R.gas x.t x.y v) ≤ T ∧
      Integrable (fun v => ang v * |x.g v - x.R.gas x.t x.y v|) ∧
      Integrable (fun v => NearAux.cutW 6 x.r v * |x.g v - x.R.gas x.t x.y v|) ∧
      (∫ v, ang v * |x.g v - x.R.gas x.t x.y v|) ≤ T * (Real.sqrt x.e + x.r ^ 6 * x.e) ∧
      (∫ v, NearAux.cutW 6 x.r v * |x.g v - x.R.gas x.t x.y v|) ≤ T * (Real.sqrt x.e + x.r ^ 6 * x.e) := by
  obtain ⟨P₀, hP₀, hbox⟩ := near_fit_box hc hK L
  obtain ⟨C₇, hC₇, h7⟩ := NearAux.ball_tail hP₀ hK 0 7
  obtain ⟨T₀, hT₀, htot⟩ := near_G_total hc hK L
  obtain ⟨Pt, hPt, htail⟩ := near_tail hc hK L one_pos
  obtain ⟨Cr, hCr, hrad⟩ := rad_cube hc
  obtain ⟨Cw, hCw, hdist⟩ := NearAux.weighted_dist (Disp.box_pos hc.m_pos hc.one_le_B) (Disp.box_one (m := c.m) hc.one_le_B) 6
  have hk : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  set T := C₇ + T₀ + Cw + (C₇ + P * (K ^ 2 + Cr) + Pt * (K ^ 3 + Cr)) with hT
  have q1 : 0 ≤ P * (K ^ 2 + Cr) := by positivity
  have q2 : 0 ≤ Pt * (K ^ 3 + Cr) := by positivity
  refine ⟨T, by linarith, fun x w hd => ?_⟩
  have hr := x.r_one hc
  have hr0 := x.r_pos hc
  obtain ⟨-, b1, b2⟩ := hbox x w
  have hK1 : K⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ hK
  obtain ⟨i1, m1, -⟩ := h7 _ _ _ b1 0 1 (by simpa using hk.le) hK1 1 le_rfl
  obtain ⟨i2, m2, -⟩ := h7 _ _ _ b2 0 1 (by simpa using hk.le) hK1 1 le_rfl
  have hτ0 : 0 < x.R.τ x.t x.y := hc.m_pos.trans_le x.adm.box_τ.1
  have hθ0 : 0 < x.R.θ x.t x.y := hc.m_pos.trans_le x.adm.box_θ.1
  have hgas0 : ∀ v, 0 < x.R.gas x.t x.y v := fun v => maxwellian_pos (inv_pos.2 hτ0) hθ0 _ v
  have hgasm : Measurable (x.R.gas x.t x.y) := SFlow.gas_meas (x.R.state x.t x.y)
  have hM0 : ∀ v, 0 < w.M v := fun v =>
    maxwellian_pos (mul_pos x.mass w.α_pos) (mul_pos (pow_pos (bulkRadius_pos x.fin.nonneg x.mass) 2) w.θ_pos) _ v
  have hang : ∀ v, ang v ≤ ang v ^ 7 := fun v => by
    calc ang v = ang v ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (one_le_ang v) (by norm_num)
  have hc7 : ∀ v, NearAux.cutW 6 x.r v ≤ ang v ^ 7 := NearAux.cutW_le' 6 hr
  have i2' : Integrable fun v => ang v ^ 7 * x.R.gas x.t x.y v := i2
  have m2' : (∫ v, ang v ^ 7 * x.R.gas x.t x.y v) ≤ C₇ := m2
  have iM0 : Integrable fun v => ang v * x.R.gas x.t x.y v := by
    refine i2'.mono' (measurable_ang.mul hgasm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (hgas0 v).le)]
    exact mul_le_mul_of_nonneg_right (hang v) (hgas0 v).le
  have iM6 : Integrable fun v => NearAux.cutW 6 x.r v * x.R.gas x.t x.y v := by
    refine i2'.mono' ((NearAux.cutW_meas 6 x.r).mul hgasm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (NearAux.cutW_nonneg 6 hr v) (hgas0 v).le)]
    exact mul_le_mul_of_nonneg_right (hc7 v) (hgas0 v).le
  have hS : (x.R.state x.t x.y).InBox (min c.m c.B⁻¹) (max c.B c.m⁻¹) :=
    ⟨(min_le_right _ _).trans (inv_anti₀ hτ0 x.adm.box_τ.2), (inv_anti₀ hc.m_pos x.adm.box_τ.1).trans (le_max_right _ _),
      x.adm.box_u.trans (le_max_left _ _), (min_le_left _ _).trans x.adm.box_θ.1, x.adm.box_θ.2.trans (le_max_left _ _)⟩
  obtain ⟨i6, d6⟩ := hdist _ hS x.g x.fin x.r hr
  have i6' : Integrable fun v => NearAux.cutW 6 x.r v * |x.g v - x.R.gas x.t x.y v| := i6
  have d6' : (∫ v, NearAux.cutW 6 x.r v * |x.g v - x.R.gas x.t x.y v|) ≤ Cw * (Real.sqrt x.e + x.r ^ 6 * x.e) := d6
  have hle0 : ∀ v, ang v ≤ NearAux.cutW 6 x.r v := fun v => by
    unfold NearAux.cutW
    exact le_mul_of_one_le_right (ang_pos v).le (one_le_pow₀ (le_min (one_le_ang v) hr))
  have hdm : Measurable fun v => |x.g v - x.R.gas x.t x.y v| := continuous_abs.measurable.comp (x.fin.meas.sub hgasm)
  have i0 : Integrable fun v => ang v * |x.g v - x.R.gas x.t x.y v| := by
    refine i6'.mono' (measurable_ang.mul hdm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hle0 v) (abs_nonneg _)
  have d0 : (∫ v, ang v * |x.g v - x.R.gas x.t x.y v|) ≤ ∫ v, NearAux.cutW 6 x.r v * |x.g v - x.R.gas x.t x.y v| :=
    integral_mono i0 i6' fun v => mul_le_mul_of_nonneg_right (hle0 v) (abs_nonneg _)
  have ig6 : Integrable fun v => NearAux.cutW 6 x.r v * x.g v := by
    refine (i6'.add iM6).mono' ((NearAux.cutW_meas 6 x.r).mul x.fin.meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (NearAux.cutW_nonneg 6 hr v) (x.fin.nonneg v))]
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (x.g v - x.R.gas x.t x.y v)) (NearAux.cutW_nonneg 6 hr v)
    change _ ≤ NearAux.cutW 6 x.r v * |x.g v - x.R.gas x.t x.y v| + NearAux.cutW 6 x.r v * x.R.gas x.t x.y v
    linarith
  have ig0 : Integrable fun v => ang v * x.g v := by
    refine ig6.mono' (measurable_ang.mul x.fin.meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ang_pos v).le (x.fin.nonneg v))]
    exact mul_le_mul_of_nonneg_right (hle0 v) (x.fin.nonneg v)
  have hsX : 0 ≤ Real.sqrt x.e + x.r ^ 6 * x.e := by have := Real.sqrt_nonneg x.e; have := x.e_nonneg; positivity
  refine ⟨ig0, ig6, iM0, iM6, (htot x w).2.trans (by linarith), ?_, ?_, ?_, i0, i6', ?_, ?_⟩
  · -- the sixth power for the gas: the Maxwellian, the ball and the fast particles
    have hG1 : Integrable fun v => ang v * |w.G v| := by simpa only [pow_one] using near_G_ang w 1 (by norm_num)
    have hbm := ball_meas x
    have hGi : Integrable fun v => |w.G v| := by simpa only [pow_zero, one_mul] using near_G_ang w 0 (by norm_num)
    have i4 : IntegrableOn (fun v => ang v ^ 4 * |w.G v|) x.ball :=
      IntegrableOn.continuousOn_mul (ErrDenseAux.continuous_ang.pow 4).continuousOn hGi.integrableOn (isCompact_closedBall _ _)
    have hle : ∀ v, NearAux.cutW 6 x.r v * x.g v ≤ ang v ^ 7 * w.M v +
        (x.ball.indicator (fun v => x.r ^ 3 * (ang v ^ 4 * |w.G v|)) v + x.ballᶜ.indicator (fun v => x.r ^ 6 * (ang v * |w.G v|)) v) := by
      intro v
      have h1 : x.g v ≤ w.M v + |w.G v| := by
        have := le_abs_self (w.G v)
        have e : w.G v = x.g v - w.M v := rfl
        linarith
      have h2 := NearAux.cutW_nonneg 6 hr v
      have h3 := mul_le_mul_of_nonneg_left h1 h2
      have h4 := mul_le_mul_of_nonneg_right (hc7 v) (hM0 v).le
      have h5 : NearAux.cutW 6 x.r v * |w.G v| ≤ x.ball.indicator (fun v => x.r ^ 3 * (ang v ^ 4 * |w.G v|)) v +
          x.ballᶜ.indicator (fun v => x.r ^ 6 * (ang v * |w.G v|)) v := by
        by_cases hv : v ∈ x.ball
        · rw [indicator_of_mem hv, indicator_of_notMem (by simpa using hv), add_zero, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have k0 := NearAux.min_nonneg_ang hr v
          have k1 : min (ang v) x.r ^ 6 ≤ ang v ^ 3 * x.r ^ 3 := by
            calc min (ang v) x.r ^ 6 = min (ang v) x.r ^ 3 * min (ang v) x.r ^ 3 := by ring
              _ ≤ _ := mul_le_mul (pow_le_pow_left₀ k0 (min_le_left _ _) 3) (pow_le_pow_left₀ k0 (min_le_right _ _) 3)
                  (pow_nonneg k0 3) (pow_nonneg (ang_pos v).le 3)
          unfold NearAux.cutW
          calc _ ≤ ang v * (ang v ^ 3 * x.r ^ 3) := mul_le_mul_of_nonneg_left k1 (ang_pos v).le
            _ = _ := by ring
        · rw [indicator_of_notMem hv, indicator_of_mem (by simpa using hv), zero_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (NearAux.cutW_le 6 hr v) (abs_nonneg _)
      rw [mul_add] at h3
      linarith
    have hiR := i1.add ((IntegrableOn.integrable_indicator (i4.const_mul (x.r ^ 3)) hbm).add ((hG1.const_mul (x.r ^ 6)).indicator hbm.compl))
    refine (integral_mono ig6 hiR hle).trans ?_
    rw [integral_add' i1 ((IntegrableOn.integrable_indicator (i4.const_mul (x.r ^ 3)) hbm).add ((hG1.const_mul (x.r ^ 6)).indicator hbm.compl)),
      integral_add' (IntegrableOn.integrable_indicator (i4.const_mul (x.r ^ 3)) hbm) ((hG1.const_mul (x.r ^ 6)).indicator hbm.compl),
      integral_indicator hbm, integral_indicator hbm.compl, integral_const_mul, integral_const_mul]
    obtain ⟨-, -, hball⟩ := hd
    have hout := htail x w
    rw [one_mul] at hout
    obtain ⟨s1, s2, -, -⟩ := sqrt_D_le hK x hc
    have hA := x.A_pos
    have hsD := Real.sqrt_nonneg x.D
    have hD0 := x.D_nonneg
    have k6 := hrad x 6 (by norm_num)
    have k3 := hrad x 3 (by norm_num)
    have hA2 : x.A ^ 2 ≤ 1 := pow_le_one₀ hA.le x.A_one
    have u1 : x.r ^ 3 * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3) ≤ K ^ 2 + Cr := by
      have v1 : x.r ^ 3 * (x.r ^ 3 * Real.sqrt x.D) ≤ Real.sqrt x.D * x.r ^ 8 := by
        calc _ = Real.sqrt x.D * x.r ^ 6 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by norm_num)) hsD
      have v2 : Cr * x.A ^ 2 ≤ Cr := mul_le_of_le_one_right (by linarith) hA2
      rw [mul_add]; linarith
    have u2 : x.r ^ 6 * (x.D + x.A ^ 3) ≤ K ^ 3 + Cr := by
      have v1 : x.r ^ 6 * x.D ≤ x.D * x.r ^ 16 := by
        calc _ = x.D * x.r ^ 6 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by norm_num)) hD0
      have v2 : Cr * x.A ^ 2 ≤ Cr := mul_le_of_le_one_right (by linarith) hA2
      rw [mul_add]; linarith
    have u3 : x.r ^ 3 * (∫ v in x.ball, ang v ^ 4 * |w.G v|) ≤ P * (K ^ 2 + Cr) := by
      calc _ ≤ x.r ^ 3 * (P * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3)) := mul_le_mul_of_nonneg_left hball (by positivity)
        _ = P * (x.r ^ 3 * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left u1 hP0.le
    have u4 : x.r ^ 6 * (∫ v in x.ballᶜ, ang v * |w.G v|) ≤ Pt * (K ^ 3 + Cr) := by
      calc _ ≤ x.r ^ 6 * (Pt * (x.D + x.A ^ 3)) := mul_le_mul_of_nonneg_left hout (by positivity)
        _ = Pt * (x.r ^ 6 * (x.D + x.A ^ 3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left u2 (by linarith)
    have m1' : (∫ v, ang v ^ 7 * w.M v) ≤ C₇ := m1
    linarith
  · refine ((integral_mono iM0 i2' fun v => mul_le_mul_of_nonneg_right (hang v) (hgas0 v).le).trans m2').trans (by linarith)
  · refine ((integral_mono iM6 i2' fun v => mul_le_mul_of_nonneg_right (hc7 v) (hgas0 v).le).trans m2').trans (by linarith)
  · exact (d0.trans d6').trans (mul_le_mul_of_nonneg_right (by linarith) hsX)
  · exact d6'.trans (mul_le_mul_of_nonneg_right (by linarith) hsX)

private lemma near_form {c : RefList} (hc : c.Good)
    {K L P : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 1 ≤ P) (q : NearCut) :
    ∃ C ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L),
      NearDistance w P →
      x.form q x.g ≤ C * x.a ^ 2 ∧
      x.form q x.g - x.form q (x.R.gas x.t x.y) ≤ C * x.cost := by
  obtain ⟨-, C₀, hC₀, hφb⟩ := near_phi hc q
  have hcont : ∀ x : NearSite c K, Continuous (x.φ q) := fun x => (near_phi hc q).1 x
  obtain ⟨T, hT, hw⟩ := near_weights hc hK L hP
  have hm := hc.m_pos
  have hC₀0 : 0 < C₀ := by linarith
  set S₀ := 33282 * C₀ ^ 2 with hS₀
  set E := (4 * c.m)⁻¹ * (2 * S₀ * (4 * T ^ 2)) with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨1 + 2 * E, by linarith, fun x w hd => ?_⟩
  obtain ⟨ig0, ig6, iM0, iM6, g0, g6, M0, M6, i0, i6, d0, d6⟩ := hw x w hd
  have hr := x.r_one hc
  have ha := x.a_nonneg
  have he0 := x.e_nonneg
  have hθ : 0 < x.R.θ x.t x.y := hc.m_pos.trans_le x.adm.box_θ.1
  have hτ0 : 0 < x.R.τ x.t x.y := hc.m_pos.trans_le x.adm.box_τ.1
  have hgas0 : ∀ v, 0 < x.R.gas x.t x.y v := fun v => maxwellian_pos (inv_pos.2 hτ0) hθ _ v
  have hgasm : Measurable (x.R.gas x.t x.y) := SFlow.gas_meas (x.R.state x.t x.y)
  set S := S₀ * x.a ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  set μ : Vec3 → ℝ := fun v => min (ang v) x.r ^ 6 with hμ
  have hμ0 : ∀ v, 0 ≤ μ v := fun v => pow_nonneg (NearAux.min_nonneg_ang hr v) 6
  have hΨm : Measurable fun z : (Vec3 × Vec3) × Sphere2 => collDiff (x.φ q) z.1.1 z.1.2 z.2.1 ^ 2 :=
    (ErrAux.measurable_collDiff (hcont x).measurable).pow_const 2
  have hΨb : ∀ z : (Vec3 × Vec3) × Sphere2, |collDiff (x.φ q) z.1.1 z.1.2 z.2.1 ^ 2| ≤ S * (μ z.1.1 + μ z.1.2) := by
    intro z
    have h1 := ErrAux.collDiff_sq_le (φ := x.φ q) (L := C₀ * x.a) (Rc := x.r) (m := (3 : ℕ)) (by positivity) hr (by norm_num)
      (by norm_num) (fun v => by simpa only [Real.rpow_natCast] using (hφb x v).1) z.1.1 z.1.2 z.2
    rw [abs_of_nonneg (sq_nonneg _)]
    have e2 : (2 : ℝ) * ((3 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
    rw [e2] at h1
    simp only [Real.rpow_natCast] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hS, hS₀, hμ]; ring
  have hθ4 : (4 * x.R.θ x.t x.y)⁻¹ ≤ (4 * c.m)⁻¹ := inv_anti₀ (by positivity) (by linarith [x.adm.box_θ.1])
  have hθ40 : 0 ≤ (4 * x.R.θ x.t x.y)⁻¹ := by positivity
  have hgabs : ∀ v, |x.g v| = x.g v := fun v => abs_of_nonneg (x.fin.nonneg v)
  have e0 : (fun v => ang v * μ v * x.g v) = fun v => NearAux.cutW 6 x.r v * x.g v := by funext v; rfl
  have e1 : (fun v => ang v * μ v * x.R.gas x.t x.y v) = fun v => NearAux.cutW 6 x.r v * x.R.gas x.t x.y v := by funext v; rfl
  have hT0 : 0 ≤ T := by linarith
  have n0 : 0 ≤ ∫ v, ang v * x.g v := integral_nonneg fun v => mul_nonneg (ang_pos v).le (x.fin.nonneg v)
  have n6 : 0 ≤ ∫ v, NearAux.cutW 6 x.r v * x.g v := integral_nonneg fun v => mul_nonneg (NearAux.cutW_nonneg 6 hr v) (x.fin.nonneg v)
  constructor
  · -- the size
    obtain ⟨-, h1⟩ := ErrAux.bilin_bound (a := x.g) (b := x.g) (μ := μ) hS0 x.fin.meas x.fin.meas hΨm hμ0 hΨb
      (by simpa only [hgabs] using ig0) (by simpa only [hgabs, e0] using ig6) (by simpa only [hgabs] using ig0)
      (by simpa only [hgabs, e0] using ig6)
    simp only [hgabs, e0] at h1
    have h2 : 2 * S * ((∫ v, NearAux.cutW 6 x.r v * x.g v) * (∫ v, ang v * x.g v) +
        (∫ v, ang v * x.g v) * ∫ v, NearAux.cutW 6 x.r v * x.g v) ≤ 2 * S * (4 * T ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h3 : (∫ v, NearAux.cutW 6 x.r v * x.g v) * (∫ v, ang v * x.g v) ≤ T * T := mul_le_mul g6 g0 n0 hT0
      have h4 : 0 ≤ T ^ 2 := sq_nonneg T
      nlinarith
    have h5 : x.form q x.g ≤ (4 * c.m)⁻¹ * (2 * S * (4 * T ^ 2)) := by
      unfold NearSite.form quadForm
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg hθ40]
      exact mul_le_mul hθ4 (h1.trans h2) (abs_nonneg _) (by positivity)
    have h6 : (4 * c.m)⁻¹ * (2 * S * (4 * T ^ 2)) = E * x.a ^ 2 := by rw [hE, hS]; ring
    rw [h6] at h5
    refine h5.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · -- the difference
    have h1 := ErrAux.quad_diff (g := x.g) (M := x.R.gas x.t x.y) (μ := μ) hS0 x.fin.meas hgasm hΨm hμ0 hΨb x.fin.nonneg
      (fun v => (hgas0 v).le) ig0 (by simpa only [e0] using ig6) iM0 (by simpa only [e1] using iM6)
    simp only [e0, e1] at h1
    have e2 : (fun v => ang v * μ v * |x.g v - x.R.gas x.t x.y v|) =
        fun v => NearAux.cutW 6 x.r v * |x.g v - x.R.gas x.t x.y v| := by funext v; rfl
    rw [e2] at h1
    set d₆ := ∫ v, NearAux.cutW 6 x.r v * |x.g v - x.R.gas x.t x.y v| with hd₆
    set d₀ := ∫ v, ang v * |x.g v - x.R.gas x.t x.y v| with hd₀
    have hd₆0 : 0 ≤ d₆ := integral_nonneg fun v => mul_nonneg (NearAux.cutW_nonneg 6 hr v) (abs_nonneg _)
    have hd₀0 : 0 ≤ d₀ := integral_nonneg fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
    set X := Real.sqrt x.e + x.r ^ 6 * x.e with hX
    have hX0 : 0 ≤ X := by have := Real.sqrt_nonneg x.e; have := x.r_pos hc; positivity
    have nM0 : 0 ≤ ∫ v, ang v * x.R.gas x.t x.y v := integral_nonneg fun v => mul_nonneg (ang_pos v).le (hgas0 v).le
    have nM6 : 0 ≤ ∫ v, NearAux.cutW 6 x.r v * x.R.gas x.t x.y v :=
      integral_nonneg fun v => mul_nonneg (NearAux.cutW_nonneg 6 hr v) (hgas0 v).le
    have hTX : 0 ≤ T * X := by positivity
    have h2 : d₆ * (∫ v, ang v * x.g v) + d₀ * (∫ v, NearAux.cutW 6 x.r v * x.g v) +
        ((∫ v, NearAux.cutW 6 x.r v * x.R.gas x.t x.y v) * d₀ + (∫ v, ang v * x.R.gas x.t x.y v) * d₆) ≤ 4 * T ^ 2 * X := by
      have k1 : d₆ * (∫ v, ang v * x.g v) ≤ T * X * T := mul_le_mul d6 g0 n0 hTX
      have k2 : d₀ * (∫ v, NearAux.cutW 6 x.r v * x.g v) ≤ T * X * T := mul_le_mul d0 g6 n6 hTX
      have k3 : (∫ v, NearAux.cutW 6 x.r v * x.R.gas x.t x.y v) * d₀ ≤ T * (T * X) := mul_le_mul M6 d0 hd₀0 hT0
      have k4 : (∫ v, ang v * x.R.gas x.t x.y v) * d₆ ≤ T * (T * X) := mul_le_mul M0 d6 hd₆0 hT0
      linarith
    have h3 : x.form q x.g - x.form q (x.R.gas x.t x.y) ≤ (4 * c.m)⁻¹ * (2 * S * (4 * T ^ 2 * X)) := by
      unfold NearSite.form quadForm
      rw [← mul_sub]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg hθ40]
      exact mul_le_mul hθ4 (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (abs_nonneg _) (by positivity)
    have h4 : (4 * c.m)⁻¹ * (2 * S * (4 * T ^ 2 * X)) = E * (x.a ^ 2 * X) := by rw [hE, hS]; ring
    have h5 : x.a ^ 2 * X ≤ 2 * x.cost := by
      have hs := Real.sqrt_nonneg x.e
      have hes : x.e ≤ Real.sqrt x.e := by
        have h6 : Real.sqrt x.e ≤ 1 := Real.sqrt_le_one.2 x.ent1
        calc x.e = Real.sqrt x.e * Real.sqrt x.e := (Real.mul_self_sqrt he0).symm
          _ ≤ _ := mul_le_of_le_one_left hs h6
      have hr6 : 1 ≤ x.r ^ 6 := one_le_pow₀ hr
      have h7 : X ≤ 2 * (x.r ^ 6 * Real.sqrt x.e) := by
        have k1 : Real.sqrt x.e ≤ x.r ^ 6 * Real.sqrt x.e := le_mul_of_one_le_left hs hr6
        have k2 : x.r ^ 6 * x.e ≤ x.r ^ 6 * Real.sqrt x.e := mul_le_mul_of_nonneg_left hes (by linarith)
        rw [hX]; linarith
      have h8 : x.a ^ 2 * x.r ^ 6 * Real.sqrt x.e ≤ x.cost := by
        have k1 := x.A_pos
        have k2 := x.s_nonneg
        have k3 := x.z_nonneg
        have k4 := x.r_pos hc
        unfold NearSite.cost
        have n1 : 0 ≤ x.A ^ (3 / 2 : ℝ) * x.e := by positivity
        have n2 : 0 ≤ (x.r ^ 6 * x.s + x.z) * x.e := by positivity
        have n3 : 0 ≤ (x.s + x.z) * Real.sqrt x.e := by positivity
        have n4 : 0 ≤ x.a ^ 3 * x.r ^ 12 := by positivity
        have n5 : 0 ≤ x.s ^ 2 * x.r ^ 6 := by positivity
        have n6 : 0 ≤ x.s * x.a * x.r ^ 3 := by positivity
        have n7 : 0 ≤ x.A ^ 2 * (x.a + x.s) := by positivity
        linarith
      calc _ ≤ x.a ^ 2 * (2 * (x.r ^ 6 * Real.sqrt x.e)) := mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
        _ = 2 * (x.a ^ 2 * x.r ^ 6 * Real.sqrt x.e) := by ring
        _ ≤ _ := by linarith
    rw [h4] at h3
    have hcost := x.cost_nonneg hc
    calc _ ≤ E * (2 * x.cost) := h3.trans (mul_le_mul_of_nonneg_left h5 hE0)
      _ ≤ _ := by rw [add_mul, one_mul]; linarith

private lemma near_ref_box {c : RefList} (hc : c.Good) :
    ∃ P ≥ (1 : ℝ), ∀ {K : ℝ} (x : NearSite c K),
      ErrDenseAux.ParBox P (x.R.τ x.t x.y)⁻¹ (x.R.u x.t x.y • e1) (x.R.θ x.t x.y) := by
  have hm := hc.m_pos
  have hB := hc.one_le_B
  have hcm : 0 < c.m⁻¹ := inv_pos.2 hm
  refine ⟨c.B + c.m⁻¹, by linarith, fun {K} x => ?_⟩
  have hτ := x.adm.box_τ
  have hθ := x.adm.box_θ
  have hτ0 : 0 < x.R.τ x.t x.y := hm.trans_le hτ.1
  have hBP : c.B ≤ c.B + c.m⁻¹ := by linarith
  have hinv : (c.B + c.m⁻¹)⁻¹ ≤ c.m := by
    have h1 := inv_anti₀ hcm (by linarith : c.m⁻¹ ≤ c.B + c.m⁻¹)
    rwa [inv_inv] at h1
  refine ⟨(inv_anti₀ (by linarith) hBP).trans (inv_anti₀ hτ0 hτ.2), (inv_anti₀ hm hτ.1).trans (by linarith), ?_,
    hinv.trans hθ.1, hθ.2.trans hBP⟩
  rw [norm_smul, Real.norm_eq_abs, show ‖e1‖ = 1 by simp [e1, stdBasis], mul_one]
  exact x.adm.box_u.trans hBP

private lemma near_transport {c : RefList} (hc : c.Good)
    {K : ℝ} (hK : 1 ≤ K) (q : NearCut) :
    ∃ C ≥ (1 : ℝ), ∀ x : NearSite c K,
      x.refTransport q - x.transport q - x.drift ≤ C * x.cost := by
  obtain ⟨C₀, hC₀, hb⟩ := phiII_bounds hc q.h₁ q.h₄ q.hδ
  obtain ⟨Cw, hCw, hdist⟩ := NearAux.weighted_dist (Disp.box_pos hc.m_pos hc.one_le_B) (Disp.box_one (m := c.m) hc.one_le_B) 3
  obtain ⟨P₀, hP₀, hbox⟩ := near_ref_box hc
  obtain ⟨C₄, hC₄, h4⟩ := NearAux.ball_tail hP₀ hK 0 4
  have hk : 0 < K := by linarith
  have hm := hc.m_pos
  have hB := hc.one_le_B
  set L' := c.m⁻¹ * (1 + c.B) with hL'
  have hcm : 0 < c.m⁻¹ := inv_pos.2 hm
  have hL'0 : 0 ≤ L' := by positivity
  set l := L' + 2 * K with hl
  set E := (1 + l) * (2 * C₀) * Cw + 2 * K * (2 * C₀) * C₄ with hE
  have hE0 : 0 ≤ E := by positivity
  have hKB0 : 0 ≤ K * (1 + c.B) := by positivity
  refine ⟨1 + 2 * E + K * (1 + c.B), by linarith, fun x => ?_⟩
  obtain ⟨hct, hφ, -, hφt, hφy, -, -⟩ := hb x.ε x.R x.t x.y x.adm
  have hr := x.r_one hc
  have hr0 := x.r_pos hc
  have hs0 := x.s_nonneg
  have hz0 := x.z_nonneg
  have he0 := x.e_nonneg
  have hse := Real.sqrt_nonneg x.e
  have hτ0 : 0 < x.R.τ x.t x.y := hm.trans_le x.adm.box_τ.1
  have hθ0 : 0 < x.R.θ x.t x.y := hm.trans_le x.adm.box_θ.1
  have hgas0 : ∀ v, 0 < x.R.gas x.t x.y v := fun v => maxwellian_pos (inv_pos.2 hτ0) hθ0 _ v
  have hgasm : Measurable (x.R.gas x.t x.y) := SFlow.gas_meas (x.R.state x.t x.y)
  have hK1 : K⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ hK
  obtain ⟨i2, m2, -⟩ := h4 _ _ _ (hbox x) 0 1 (by simpa using hk.le) hK1 1 le_rfl
  have i2' : Integrable fun v => ang v ^ 4 * x.R.gas x.t x.y v := i2
  have m2' : (∫ v, ang v ^ 4 * x.R.gas x.t x.y v) ≤ C₄ := m2
  have hS : (x.R.state x.t x.y).InBox (min c.m c.B⁻¹) (max c.B c.m⁻¹) :=
    ⟨(min_le_right _ _).trans (inv_anti₀ hτ0 x.adm.box_τ.2), (inv_anti₀ hm x.adm.box_τ.1).trans (le_max_right _ _),
      x.adm.box_u.trans (le_max_left _ _), (min_le_left _ _).trans x.adm.box_θ.1, x.adm.box_θ.2.trans (le_max_left _ _)⟩
  obtain ⟨i3, d3⟩ := hdist _ hS x.g x.fin x.r hr
  have i3' : Integrable fun v => NearAux.cutW 3 x.r v * |x.g v - x.R.gas x.t x.y v| := i3
  have d3' : (∫ v, NearAux.cutW 3 x.r v * |x.g v - x.R.gas x.t x.y v|) ≤ Cw * (Real.sqrt x.e + x.r ^ 3 * x.e) := d3
  -- density and momentum
  have i5 : Integrable fun v => ang v ^ 2 * |x.g v - x.R.gas x.t x.y v| :=
    ang_sq_diff_int (S := x.R.state x.t x.y) (inv_pos.2 hτ0) hθ0 x.fin
  have hdiff := fun (φ : Vec3 → ℝ) (hφm : Measurable φ) (hφ : ∀ v, |φ v| ≤ 1 * ang v ^ 2) =>
    diff_le_wInt (S := x.R.state x.t x.y) (inv_pos.2 hτ0) hθ0 x.fin hφm zero_le_one hφ
  have hw2 : wInt 2 (fun v => x.g v - (x.R.state x.t x.y).gas v) ≤ K * Real.sqrt x.e := by
    rw [wInt_two]; exact x.close
  have hdens : |dens x.g - (x.R.τ x.t x.y)⁻¹| ≤ K * Real.sqrt x.e := by
    have h1 := hdiff (fun _ => 1) measurable_const one_ang
    simp only [one_mul] at h1
    have h2 : (∫ v, (x.R.state x.t x.y).gas v) = (x.R.τ x.t x.y)⁻¹ := integral_maxwellian hθ0 _
    rw [h2] at h1
    exact h1.trans hw2
  have hmom : |massFlux x.g - (x.R.τ x.t x.y)⁻¹ * x.R.u x.t x.y| ≤ K * Real.sqrt x.e := by
    have h1 := hdiff (fun v => v 0) (tb_coord_cont 0).measurable (fun v => abs_coord_ang v 0)
    rw [one_mul] at h1
    have h2 : (∫ v, v 0 * (x.R.state x.t x.y).gas v) = (x.R.τ x.t x.y)⁻¹ * x.R.u x.t x.y := by
      have h3 := LayerAux.mx_params (inv_pos.2 hτ0) hθ0 (x.R.u x.t x.y • e1)
      have h4 := meanV_apply (velFin_gas (S := x.R.state x.t x.y) (inv_pos.2 hτ0) hθ0) 0
      have h5 : meanV (x.R.state x.t x.y).gas = x.R.u x.t x.y • e1 := h3.2.1
      have h6 : dens (x.R.state x.t x.y).gas = (x.R.τ x.t x.y)⁻¹ := h3.1
      rw [h5, h6, inv_inv] at h4
      have h7 : (x.R.u x.t x.y • e1 : Vec3) 0 = x.R.u x.t x.y := by simp [e1, stdBasis]
      rw [h7] at h4
      rw [h4]; field_simp
    rw [h2] at h1
    exact h1.trans hw2
  have hsq1 : Real.sqrt x.e ≤ 1 := Real.sqrt_le_one.2 x.ent1
  have hKe : K * Real.sqrt x.e ≤ K := mul_le_of_le_one_right hk.le hsq1
  -- the functions
  set φ₁ : Vec3 → ℝ := fun v => deriv (fun t => phiII x.R q.χ₁ q.χ₄ q.δ c.b x.ε t x.y v) x.t with hφ₁
  set φ₂ : Vec3 → ℝ := fun v => deriv (fun y => phiII x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t y v) x.y with hφ₂
  have hcm' : ∀ t y, Measurable fun v => phiII x.R q.χ₁ q.χ₄ q.δ c.b x.ε t y v := fun t y =>
    (ErrAux.continuous_corrector q.h₁.smooth.continuous q.h₄.smooth.continuous _ _ _ _ _).measurable
  have hm1 : Measurable φ₁ := ErrAux.measurable_deriv_param (f := fun t v => phiII x.R q.χ₁ q.χ₄ q.δ c.b x.ε t x.y v)
    (fun t => hcm' t x.y) fun v =>
      DifferentiableAt.comp x.t (f := fun t : ℝ => (t, x.y)) (g := fun z : ℝ × ℝ => phiII x.R q.χ₁ q.χ₄ q.δ c.b x.ε z.1 z.2 v)
        ((hct v).differentiableAt (by norm_num)) (by fun_prop)
  have hm2 : Measurable φ₂ := ErrAux.measurable_deriv_param (f := fun y v => phiII x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t y v)
    (fun y => hcm' x.t y) fun v =>
      DifferentiableAt.comp x.y (f := fun y : ℝ => (x.t, y)) (g := fun z : ℝ × ℝ => phiII x.R q.χ₁ q.χ₄ q.δ c.b x.ε z.1 z.2 v)
        ((hct v).differentiableAt (by norm_num)) (by fun_prop)
  set V : Vec3 → ℝ := fun v => v 0 * dens x.g - massFlux x.g with hV
  set V' : Vec3 → ℝ := fun v => (x.R.τ x.t x.y)⁻¹ * (v 0 - x.R.u x.t x.y) with hV'
  have hVm : Measurable V := ((tb_coord_cont 0).measurable.mul measurable_const).sub measurable_const
  have hVm' : Measurable V' := ((tb_coord_cont 0).measurable.sub measurable_const).const_mul _
  set δ' := 2 * K * Real.sqrt x.e with hδ'
  have hδ : ∀ v, |V v - V' v| ≤ δ' * ang v := by
    intro v
    have h1 := NearAux.ang_ge_one v
    have h2 := ErrAux.abs_coord_le v 0
    have e : V v - V' v = v 0 * (dens x.g - (x.R.τ x.t x.y)⁻¹) + -(massFlux x.g - (x.R.τ x.t x.y)⁻¹ * x.R.u x.t x.y) := by
      rw [hV, hV']; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    have h3 : |v 0| * |dens x.g - (x.R.τ x.t x.y)⁻¹| ≤ ang v * (K * Real.sqrt x.e) :=
      mul_le_mul h2 hdens (abs_nonneg _) (ang_pos v).le
    have h5 : K * Real.sqrt x.e ≤ K * Real.sqrt x.e * ang v := le_mul_of_one_le_right (by positivity) h1
    rw [hδ']; linarith
  have hVb' : ∀ v, |V' v| ≤ L' * ang v := by
    intro v
    have h1 := NearAux.ang_ge_one v
    have h2 := ErrAux.abs_coord_le v 0
    have h3 : |v 0 - x.R.u x.t x.y| ≤ (1 + c.B) * ang v := by
      refine (abs_sub _ _).trans ?_
      have h4 := x.adm.box_u
      have h5 : c.B ≤ c.B * ang v := le_mul_of_one_le_right (by linarith) h1
      linarith
    rw [hV', abs_mul, abs_of_pos (inv_pos.2 hτ0), hL', mul_assoc]
    exact mul_le_mul (inv_anti₀ hm x.adm.box_τ.1) h3 (abs_nonneg _) hcm.le
  have hVb : ∀ v, |V v| ≤ l * ang v := by
    intro v
    have h1 := abs_add_le (V v - V' v) (V' v)
    rw [sub_add_cancel] at h1
    have h2 : δ' * ang v ≤ 2 * K * ang v := mul_le_mul_of_nonneg_right (by rw [hδ']; linarith) (ang_pos v).le
    rw [hl, add_mul]
    linarith [hδ v, hVb' v]
  set Ψ : Vec3 → ℝ := fun v => 2 * C₀ * x.s * min (ang v) x.r ^ 3 with hΨ
  have hΨb : ∀ v, |φ₁ v| + |φ₂ v| ≤ Ψ v := by
    intro v
    have h1 : |φ₁ v| ≤ C₀ * x.s * min (ang v) x.r ^ 3 := hφt v
    have h0 : 0 ≤ min (ang v) x.r ^ 3 := pow_nonneg (NearAux.min_nonneg_ang hr v) 3
    have h2 : |φ₂ v| ≤ C₀ * x.s * min (ang v) x.r ^ 3 :=
      (hφy v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x.rr_le (by linarith)) h0)
    rw [hΨ]; linarith
  have e1' : ∀ f : Vec3 → ℝ, (fun v => ang v * f v * Ψ v) = fun v => 2 * C₀ * x.s * (NearAux.cutW 3 x.r v * f v) := fun f => by
    funext v; rw [hΨ]; unfold NearAux.cutW; ring
  have iM : Integrable fun v => NearAux.cutW 3 x.r v * x.R.gas x.t x.y v := by
    refine i2'.mono' ((NearAux.cutW_meas 3 x.r).mul hgasm).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (NearAux.cutW_nonneg 3 hr v) (hgas0 v).le)]
    exact mul_le_mul_of_nonneg_right (NearAux.cutW_le' 3 hr v) (hgas0 v).le
  have mM : (∫ v, NearAux.cutW 3 x.r v * x.R.gas x.t x.y v) ≤ C₄ :=
    (integral_mono iM i2' fun v => mul_le_mul_of_nonneg_right (NearAux.cutW_le' 3 hr v) (hgas0 v).le).trans m2'
  have ig : Integrable fun v => NearAux.cutW 3 x.r v * x.g v := by
    refine (i3'.add iM).mono' ((NearAux.cutW_meas 3 x.r).mul x.fin.meas).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (NearAux.cutW_nonneg 3 hr v) (x.fin.nonneg v))]
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self (x.g v - x.R.gas x.t x.y v)) (NearAux.cutW_nonneg 3 hr v)
    change _ ≤ NearAux.cutW 3 x.r v * |x.g v - x.R.gas x.t x.y v| + NearAux.cutW 3 x.r v * x.R.gas x.t x.y v
    linarith
  have h1 := ErrAux.transport_diff (g := x.g) (M := x.R.gas x.t x.y) (φ₁ := φ₁) (φ₂ := φ₂) (V := V) (V' := V') (Ψ := Ψ)
    x.fin.meas hgasm x.fin.nonneg (fun v => (hgas0 v).le) hm1 hm2 hVm hVm' hVb hVb' hδ hΨb
    (by rw [e1']; exact ig.const_mul _) (by rw [e1']; exact iM.const_mul _)
    (by rw [e1' fun v => |x.g v - x.R.gas x.t x.y v|]; exact i3'.const_mul _)
  rw [e1' fun v => |x.g v - x.R.gas x.t x.y v|, e1', integral_const_mul, integral_const_mul] at h1
  have h2 : x.refTransport q - x.transport q ≤ (1 + l) * (2 * C₀ * x.s * ∫ v, NearAux.cutW 3 x.r v * |x.g v - x.R.gas x.t x.y v|) +
      δ' * (2 * C₀ * x.s * ∫ v, NearAux.cutW 3 x.r v * x.R.gas x.t x.y v) := by
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
    unfold NearSite.refTransport NearSite.transport phiIIDeriv
    ring
  have hl0 : 0 ≤ 1 + l := by positivity
  have h3 : (1 + l) * (2 * C₀ * x.s * ∫ v, NearAux.cutW 3 x.r v * |x.g v - x.R.gas x.t x.y v|) +
      δ' * (2 * C₀ * x.s * ∫ v, NearAux.cutW 3 x.r v * x.R.gas x.t x.y v) ≤ E * (x.s * Real.sqrt x.e + x.r ^ 6 * x.s * x.e) := by
    have hδ0 : 0 ≤ δ' := by positivity
    have hr36 : x.r ^ 3 ≤ x.r ^ 6 := pow_le_pow_right₀ hr (by norm_num)
    calc _ ≤ (1 + l) * (2 * C₀ * x.s * (Cw * (Real.sqrt x.e + x.r ^ 6 * x.e))) + δ' * (2 * C₀ * x.s * C₄) := by
          have h4 : (∫ v, NearAux.cutW 3 x.r v * |x.g v - x.R.gas x.t x.y v|) ≤ Cw * (Real.sqrt x.e + x.r ^ 6 * x.e) :=
            d3'.trans (by gcongr)
          gcongr
      _ = (1 + l) * (2 * C₀) * Cw * (x.s * Real.sqrt x.e + x.r ^ 6 * x.s * x.e) + 2 * K * (2 * C₀) * C₄ * (x.s * Real.sqrt x.e) := by
          rw [hδ']; ring
      _ ≤ _ := by
          have n1 : 0 ≤ 2 * K * (2 * C₀) * C₄ * (x.r ^ 6 * x.s * x.e) := by positivity
          rw [hE]; linarith
  -- the drift
  have h4 : -x.drift ≤ K * (1 + c.B) * (x.z * Real.sqrt x.e) := by
    have h5 : |massFlux x.g - dens x.g * x.R.u x.t x.y| ≤ K * (1 + c.B) * Real.sqrt x.e := by
      have e : massFlux x.g - dens x.g * x.R.u x.t x.y = (massFlux x.g - (x.R.τ x.t x.y)⁻¹ * x.R.u x.t x.y) +
          -((dens x.g - (x.R.τ x.t x.y)⁻¹) * x.R.u x.t x.y) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul]
      have h6 : |dens x.g - (x.R.τ x.t x.y)⁻¹| * |x.R.u x.t x.y| ≤ K * Real.sqrt x.e * c.B :=
        mul_le_mul hdens x.adm.box_u (abs_nonneg _) (by positivity)
      linarith
    unfold NearSite.drift
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    calc _ ≤ K * (1 + c.B) * Real.sqrt x.e * x.z := mul_le_mul_of_nonneg_right h5 hz0
      _ = _ := by ring
  have hA := x.A_pos
  have ha := x.a_nonneg
  have c1 : x.s * Real.sqrt x.e + x.r ^ 6 * x.s * x.e ≤ x.cost ∧ x.z * Real.sqrt x.e ≤ x.cost := by
    unfold NearSite.cost
    have n1 : 0 ≤ x.A ^ (3 / 2 : ℝ) * x.e := by positivity
    have n2 : 0 ≤ x.z * x.e := by positivity
    have n3 : 0 ≤ x.a ^ 2 * x.r ^ 6 * Real.sqrt x.e := by positivity
    have n4 : 0 ≤ x.a ^ 3 * x.r ^ 12 := by positivity
    have n5 : 0 ≤ x.s ^ 2 * x.r ^ 6 := by positivity
    have n6 : 0 ≤ x.s * x.a * x.r ^ 3 := by positivity
    have n7 : 0 ≤ x.A ^ 2 * (x.a + x.s) := by positivity
    have n8 : 0 ≤ x.z * Real.sqrt x.e := by positivity
    have n9 : 0 ≤ x.s * Real.sqrt x.e := by positivity
    have n10 : 0 ≤ x.r ^ 6 * x.s * x.e := by positivity
    constructor <;> linarith
  have hcost := x.cost_nonneg hc
  have hKB : 0 ≤ K * (1 + c.B) := by positivity
  have h7 := mul_le_mul_of_nonneg_left c1.1 hE0
  have h8 := mul_le_mul_of_nonneg_left c1.2 hKB
  have h9 : (1 + 2 * E + K * (1 + c.B)) * x.cost = x.cost + E * x.cost + E * x.cost + K * (1 + c.B) * x.cost := by ring
  have h10 : 0 ≤ E * x.cost := mul_nonneg hE0 hcost
  rw [h9]
  linarith

private lemma near_cancel {c : RefList} (hc : c.Good)
    {K : ℝ} (q : NearCut) :
    ∃ C ≥ (1 : ℝ), ∀ x : NearSite c K,
      x.form q (x.R.gas x.t x.y) - x.refTransport q ≤ C * x.cost := by
  obtain ⟨C, hC, κ, hκ, hcancel⟩ := phiII_cancel hc q.h₁ q.h₄ q.hδ
  obtain ⟨N, hN0, hN⟩ := near_choose_N hc
  obtain ⟨W, hW, hexp⟩ := near_exp_power hκ hN0
  have hC0 : 0 < C := by linarith
  have hW0 : 0 < W := by linarith
  refine ⟨C * W, one_le_mul_of_one_le_of_one_le hC hW, ?_⟩
  intro x
  have h := hcancel x.ε x.R x.t x.y x.adm
  change |x.refTransport q - x.form q (x.R.gas x.t x.y)| ≤
    C * (x.a + x.R.rr x.t x.y) * Real.exp (-(κ * x.r ^ 2)) at h
  have h1 := hexp x.r (x.r_one hc)
  have h2 : (x.r ^ N)⁻¹ ≤ x.A ^ 3 := near_radius_tail hc hN x.adm
  have h3 : x.A ^ 3 ≤ x.A ^ 2 := by
    simpa only [pow_succ, mul_one] using
      mul_le_mul_of_nonneg_left x.A_one (sq_nonneg x.A)
  have h4 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hW0.le)
  have ha := x.a_nonneg
  have hs := x.s_nonneg
  have hrr := x.R.rr_nonneg x.t x.y
  calc
    x.form q (x.R.gas x.t x.y) - x.refTransport q ≤
        |x.refTransport q - x.form q (x.R.gas x.t x.y)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    _ ≤ C * (x.a + x.R.rr x.t x.y) * Real.exp (-(κ * x.r ^ 2)) := h
    _ ≤ C * (x.a + x.s) * (W * x.A ^ 2) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add_right x.rr_le _) hC0.le)
        h4 (Real.exp_pos _).le (by positivity)
    _ = C * W * (x.A ^ 2 * (x.a + x.s)) := by ring
    _ ≤ C * W * x.cost := mul_le_mul_of_nonneg_left (x.cost_A hc) (by positivity)

private lemma near_bilinear_error {c : RefList} (hc : c.Good)
    {K L P J : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 1 ≤ P) (hJ : 1 ≤ J)
    (q : NearCut) :
    ∃ C ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L),
      NearDistance w P → NearParameters w J → x.supported q →
      x.coll q - 2 * (∫ v, Qbilin (x.R.gas x.t x.y) w.G v * x.φ q v) ≤
        C * (x.cost + x.rem) := by
  obtain ⟨hcont, C₀, hC₀, hφb⟩ := near_phi hc q
  obtain ⟨P₀, hP₀, hbox⟩ := near_fit_box hc hK L
  obtain ⟨Cm, hCm, hmx⟩ := ErrDenseAux.wInt_maxwellian_sub_le hP₀ (k := 1) zero_le_one
  obtain ⟨Cr, hCr, hrad⟩ := rad_cube hc
  have hC₀0 : 0 < C₀ := by linarith
  have hP0 : 0 < P := by linarith
  have hJ0 : 0 < J := by linarith
  have hk : 0 < K := by linarith
  set W := Cm * J with hW
  have hW0 : 0 < W := by positivity
  set E := 8 * C₀ * W * P + 8 * C₀ * P ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  set F := E * (4 + 4 * Cr + 4 * Cr * K ^ 2) with hF
  have hF0 : 0 ≤ F := by positivity
  refine ⟨1 + F, by linarith, fun x w hd hp _ => ?_⟩
  obtain ⟨p, h6p, Kp, hKp, hg, hM, hG⟩ := near_G_pbd w
  obtain ⟨-, b1, b2⟩ := hbox x w
  obtain ⟨Km, hKm, hMb⟩ := ErrDenseAux.maxwellian_pbd hP₀ (q := p) (by linarith)
  have hM' : ErrDenseAux.PBd p Km (x.R.gas x.t x.y) := hMb _ _ _ b2
  have hr := x.r_one hc
  have hr0 := x.r_pos hc
  have ha := x.a_nonneg
  have hA := x.A_pos
  have hsD := Real.sqrt_nonneg x.D
  have hD0 := x.D_nonneg
  have hse := Real.sqrt_nonneg x.e
  have hsq1 : Real.sqrt x.e ≤ 1 := Real.sqrt_le_one.2 x.ent1
  set Ψ := C₀ * x.a * x.r ^ 3 with hΨ
  have hΨ0 : 0 ≤ Ψ := by positivity
  have hψb : ∀ v, |x.φ q v| ≤ Ψ * ang v ^ (0 : ℝ) := fun v => by rw [Real.rpow_zero, mul_one]; exact (hφb x v).2
  have hQ : ∀ v, Q w.M v = 0 := fun v => Q_maxwellian_eq_zero _ _ _ v
  have h1 := ErrDenseAux.collision_expansion hM hM' hG hQ le_rfl (by linarith) hΨ0 (hcont x).measurable hψb
  have e1' : (fun v => w.M v + w.G v) = x.g := by funext v; unfold NearFit.G; ring
  rw [e1'] at h1
  have h2 := ErrDenseAux.abs_collB_le (hM.sub hM') hG le_rfl (by linarith) hΨ0 (hcont x).measurable hψb
  have h3 := ErrDenseAux.abs_collB_le hG hG le_rfl (by linarith) hΨ0 (hcont x).measurable hψb
  rw [zero_add] at h2 h3
  have hG1 : wInt 1 w.G ≤ P * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3) := by
    unfold wInt; simp only [Real.rpow_one]; exact hd.2.1
  have hMd : wInt 1 (fun v => w.M v - x.R.gas x.t x.y v) ≤ W * (Real.sqrt x.e + x.A ^ 3) := by
    refine (hmx _ _ _ _ _ _ b1 b2).trans ?_
    rw [hW, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp (by linarith)
  have hG10 := ErrDenseAux.wInt_nonneg 1 w.G
  have hMd0 := ErrDenseAux.wInt_nonneg 1 (fun v => w.M v - x.R.gas x.t x.y v)
  set Y := x.r ^ 3 * Real.sqrt x.D + x.A ^ 3 with hY
  have hY0 : 0 ≤ Y := by positivity
  have h4 : x.coll q - 2 * (∫ v, Qbilin (x.R.gas x.t x.y) w.G v * x.φ q v) ≤
      E * (x.a * x.r ^ 3 * ((Real.sqrt x.e + x.A ^ 3) * Y + Y ^ 2)) := by
    have h5 : x.coll q = ∫ v, Q x.g v * x.φ q v := rfl
    rw [h5, h1]
    have h6 := (le_abs_self _).trans h2
    have h7 := (le_abs_self _).trans h3
    have h8 : wInt 1 (fun v => w.M v - x.R.gas x.t x.y v) * wInt 1 w.G ≤ W * (Real.sqrt x.e + x.A ^ 3) * (P * Y) :=
      mul_le_mul hMd hG1 hG10 (by positivity)
    have h9 : wInt 1 w.G * wInt 1 w.G ≤ P * Y * (P * Y) := mul_le_mul hG1 hG1 hG10 (by positivity)
    have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 4 * Ψ by positivity)
    have h11 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 4 * Ψ by positivity)
    have e3 : E * (x.a * x.r ^ 3 * ((Real.sqrt x.e + x.A ^ 3) * Y + Y ^ 2)) =
        2 * (4 * Ψ * (W * (Real.sqrt x.e + x.A ^ 3) * (P * Y))) + 4 * Ψ * (P * Y * (P * Y)) +
          (x.a * x.r ^ 3) * (4 * C₀ * P ^ 2 * Y ^ 2 + 8 * C₀ * W * P * Y ^ 2 + 8 * C₀ * P ^ 2 * ((Real.sqrt x.e + x.A ^ 3) * Y)) := by
      rw [hE, hΨ]; ring
    have h12 : 0 ≤ (x.a * x.r ^ 3) * (4 * C₀ * P ^ 2 * Y ^ 2 + 8 * C₀ * W * P * Y ^ 2 +
        8 * C₀ * P ^ 2 * ((Real.sqrt x.e + x.A ^ 3) * Y)) := by positivity
    rw [e3]
    linarith
  -- the products are small
  have h5 : x.a * x.r ^ 3 * ((Real.sqrt x.e + x.A ^ 3) * Y + Y ^ 2) ≤ (4 + 4 * Cr + 4 * Cr * K ^ 2) * (x.cost + x.rem) := by
    obtain ⟨s1, s2, s3, -⟩ := sqrt_D_le hK x hc
    have hsDK : Real.sqrt x.D ≤ K ^ 2 := by
      calc Real.sqrt x.D ≤ Real.sqrt x.D * x.r ^ 8 := le_mul_of_one_le_right hsD (one_le_pow₀ hr)
        _ ≤ _ := s2
    have k3 := hrad x 3 (by norm_num)
    have k6 := hrad x 6 (by norm_num)
    have hA3 : x.A ^ 3 ≤ 1 := pow_le_one₀ hA.le x.A_one
    have hA2 : 0 ≤ x.A ^ 2 := sq_nonneg _
    have hc1 : x.a * x.A ^ 2 ≤ x.cost := by
      have h6 := x.cost_A hc
      have h7 : 0 ≤ x.A ^ 2 * x.s := mul_nonneg hA2 x.s_nonneg
      linarith
    have hc2 : x.a * x.r ^ 6 * Real.sqrt x.e * Real.sqrt x.D ≤ x.rem := by
      unfold NearSite.rem
      have : 0 ≤ x.a * x.r ^ 12 * x.D := by positivity
      linarith
    have hc3 : x.a * x.r ^ 9 * x.D ≤ x.rem := by
      unfold NearSite.rem
      have h6 : 0 ≤ x.a * x.r ^ 6 * Real.sqrt x.e * Real.sqrt x.D := by positivity
      have h7 : x.a * x.r ^ 9 * x.D ≤ x.a * x.r ^ 12 * x.D := by
        have := pow_le_pow_right₀ hr (show 9 ≤ 12 by norm_num)
        gcongr
      linarith
    have hY2 : Y ^ 2 ≤ 2 * (x.r ^ 6 * x.D) + 2 * x.A ^ 3 := by
      have h6 : Y ^ 2 ≤ 2 * (x.r ^ 3 * Real.sqrt x.D) ^ 2 + 2 * (x.A ^ 3) ^ 2 := by
        rw [hY]; nlinarith [sq_nonneg (x.r ^ 3 * Real.sqrt x.D - x.A ^ 3)]
      have h7 : (x.r ^ 3 * Real.sqrt x.D) ^ 2 = x.r ^ 6 * x.D := by rw [mul_pow, Real.sq_sqrt hD0]; ring
      have h8 : (x.A ^ 3) ^ 2 ≤ x.A ^ 3 := by
        have := pow_nonneg hA.le 3
        nlinarith
      rw [h7] at h6
      linarith
    have hr3 : 0 < x.r ^ 3 := by positivity
    have t1 : x.r ^ 3 * ((Real.sqrt x.e + x.A ^ 3) * Y) ≤ x.r ^ 6 * Real.sqrt x.e * Real.sqrt x.D + (2 * Cr + Cr * K ^ 2) * x.A ^ 2 := by
      have e4 : x.r ^ 3 * ((Real.sqrt x.e + x.A ^ 3) * Y) = x.r ^ 6 * Real.sqrt x.e * Real.sqrt x.D +
          Real.sqrt x.e * (x.r ^ 3 * x.A ^ 3) + Real.sqrt x.D * (x.r ^ 6 * x.A ^ 3) + x.A ^ 3 * (x.r ^ 3 * x.A ^ 3) := by rw [hY]; ring
      have u1 : Real.sqrt x.e * (x.r ^ 3 * x.A ^ 3) ≤ 1 * (Cr * x.A ^ 2) := mul_le_mul hsq1 k3 (by positivity) zero_le_one
      have u2 : Real.sqrt x.D * (x.r ^ 6 * x.A ^ 3) ≤ K ^ 2 * (Cr * x.A ^ 2) := mul_le_mul hsDK k6 (by positivity) (by positivity)
      have u3 : x.A ^ 3 * (x.r ^ 3 * x.A ^ 3) ≤ 1 * (Cr * x.A ^ 2) := mul_le_mul hA3 k3 (by positivity) zero_le_one
      rw [e4]; linarith
    have t2 : x.r ^ 3 * Y ^ 2 ≤ 2 * (x.r ^ 9 * x.D) + 2 * Cr * x.A ^ 2 := by
      calc _ ≤ x.r ^ 3 * (2 * (x.r ^ 6 * x.D) + 2 * x.A ^ 3) := mul_le_mul_of_nonneg_left hY2 hr3.le
        _ = 2 * (x.r ^ 9 * x.D) + 2 * (x.r ^ 3 * x.A ^ 3) := by ring
        _ ≤ _ := by linarith
    have hcost := x.cost_nonneg hc
    have hrem := x.rem_nonneg hc
    calc _ = x.a * (x.r ^ 3 * ((Real.sqrt x.e + x.A ^ 3) * Y) + x.r ^ 3 * Y ^ 2) := by ring
      _ ≤ x.a * ((x.r ^ 6 * Real.sqrt x.e * Real.sqrt x.D + (2 * Cr + Cr * K ^ 2) * x.A ^ 2) +
            (2 * (x.r ^ 9 * x.D) + 2 * Cr * x.A ^ 2)) := mul_le_mul_of_nonneg_left (add_le_add t1 t2) ha
      _ = x.a * x.r ^ 6 * Real.sqrt x.e * Real.sqrt x.D + 2 * (x.a * x.r ^ 9 * x.D) +
            (4 * Cr + Cr * K ^ 2) * (x.a * x.A ^ 2) := by ring
      _ ≤ x.rem + 2 * x.rem + (4 * Cr + Cr * K ^ 2) * x.cost := by gcongr
      _ ≤ _ := by
          have n1 : 0 ≤ (4 * Cr + 4 * Cr * K ^ 2) * x.rem := by positivity
          have n2 : 0 ≤ (4 + 3 * Cr * K ^ 2) * x.cost := by positivity
          linarith
  have hS : 0 ≤ x.cost + x.rem := add_nonneg (x.cost_nonneg hc) (x.rem_nonneg hc)
  calc _ ≤ E * ((4 + 4 * Cr + 4 * Cr * K ^ 2) * (x.cost + x.rem)) := h4.trans (mul_le_mul_of_nonneg_left h5 hE0)
    _ = F * (x.cost + x.rem) := by rw [hF]; ring
    _ ≤ _ := by rw [add_mul, one_mul]; linarith

/-- The fast particles of the gas in the coordinates of the wave. -/
private lemma near_fast {c : RefList} (hc : c.Good) {K : ℝ} (hK : 1 ≤ K) (L : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ P ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L),
      (∫ v in {v : Vec3 | κ * x.r ≤ ang v}, ang v * |w.G v|) ≤ P * (x.D + x.A ^ 3) := by
  have hk : 0 < K := by linarith
  have hl : 0 < κ / (2 * K) := by positivity
  obtain ⟨P, hP, htail⟩ := near_tail hc hK L hl
  obtain ⟨T, hT, htot⟩ := near_G_total hc hK L
  obtain ⟨N, hN0, hN⟩ := near_choose_N hc
  set r₀ := 2 * (1 + K) / κ with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hTr : 0 ≤ T * r₀ ^ N := by positivity
  refine ⟨P + T * r₀ ^ N, by linarith, fun x w => ?_⟩
  have hr := x.r_pos hc
  have hA := x.A_pos
  have hD0 := x.D_nonneg
  have hDA : 0 ≤ x.D + x.A ^ 3 := by positivity
  have hrb := bulkRadius_pos x.fin.nonneg x.mass
  have i0 : Integrable fun v => ang v * |w.G v| := by simpa only [pow_one] using near_G_ang w 1 (by norm_num)
  have hnn : ∀ v, 0 ≤ ang v * |w.G v| := fun v => mul_nonneg (ang_pos v).le (abs_nonneg _)
  rcases le_total r₀ x.r with h | h
  · -- the set lies outside of a ball
    have hsub : {v : Vec3 | κ * x.r ≤ ang v} ⊆ (Metric.closedBall (bulkCenter x.g) (κ / (2 * K) * x.r * bulkRadius x.g))ᶜ := by
      intro v hv
      rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm]
      have h1 : κ * x.r ≤ ang v := hv
      have h2 : ang v < 1 + ‖v‖ + κ * x.r * 0 + 1 := by
        have := ang_sq v
        nlinarith [norm_nonneg v, one_le_ang v]
      have h2' : ang v ≤ 1 + ‖v‖ := by
        have := ang_sq v
        nlinarith [norm_nonneg v, one_le_ang v]
      have h3 : ‖v‖ ≤ ‖v - bulkCenter x.g‖ + K := by
        have := norm_add_le (v - bulkCenter x.g) (bulkCenter x.g)
        rw [sub_add_cancel] at this
        exact this.trans (add_le_add le_rfl x.center)
      have h4 : 2 * (1 + K) ≤ κ * x.r := by
        rw [hr₀, div_le_iff₀ hκ] at h
        linarith
      have h5 : κ / (2 * K) * x.r * bulkRadius x.g ≤ κ * x.r / 2 := by
        calc _ ≤ κ / (2 * K) * x.r * K := mul_le_mul_of_nonneg_left x.rad_hi (by positivity)
          _ = _ := by field_simp
      have h6 : κ * x.r / 2 ≤ ‖v - bulkCenter x.g‖ := by linarith
      rcases h5.lt_or_eq with h7 | h7
      · exact h7.trans_le h6
      · by_contra hcon
        push Not at hcon
        have h8 : ‖v - bulkCenter x.g‖ = κ * x.r / 2 := le_antisymm (hcon.trans h5) h6
        have h9 : ang v = 1 + ‖v‖ := by linarith
        have h10 := ang_sq v
        rw [h9] at h10
        have h11 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
        rw [h11] at h9
        have h12 : κ * x.r ≤ 1 := by linarith
        linarith
    calc _ ≤ ∫ v in (Metric.closedBall (bulkCenter x.g) (κ / (2 * K) * x.r * bulkRadius x.g))ᶜ, ang v * |w.G v| :=
          setIntegral_mono_set i0.integrableOn (Eventually.of_forall hnn) (Eventually.of_forall hsub)
      _ ≤ P * (x.D + x.A ^ 3) := htail x w
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hDA
  · have h1 : (∫ v in {v : Vec3 | κ * x.r ≤ ang v}, ang v * |w.G v|) ≤ T :=
      (setIntegral_le_integral i0 (Eventually.of_forall hnn)).trans (htot x w).1
    have h2 : 1 ≤ r₀ ^ N * x.A ^ 3 := by
      have h3 := pow_le_pow_left₀ hr.le h N
      calc (1 : ℝ) = x.r ^ N * (x.r ^ N)⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul h3 (near_radius_tail hc hN x.adm) (by positivity) (by positivity)
    calc _ ≤ T * 1 := by rw [mul_one]; exact h1
      _ ≤ T * (r₀ ^ N * x.A ^ 3) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = T * r₀ ^ N * x.A ^ 3 := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

/-- The source of the correction is at most `C 𝖺 ⟨v⟩³`. -/
private lemma near_source_bound {c : RefList} (hc : c.Good) :
    ∃ S ≥ (1 : ℝ), ∀ {K : ℝ} (x : NearSite c K) (v : Vec3), |chapmanSource x.R x.t x.y v| ≤ S * x.a * ang v ^ 3 := by
  have hm := hc.m_pos
  have hB := hc.one_le_B
  have hC := hc.one_le_C
  have hC0 : 0 < c.C := by linarith
  have hcm : 0 < c.m⁻¹ := inv_pos.2 hm
  set q₀ := 1 + c.B with hq₀
  have hq₀1 : 1 ≤ q₀ := by linarith
  set S := c.m⁻¹ * (2 * q₀ ^ 2) + c.m⁻¹ * (c.C * c.m⁻¹) * (q₀ * (q₀ ^ 2 + 3 * c.B)) with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨1 + S, by linarith, fun {K} x v => ?_⟩
  have hτ0 : 0 < x.R.τ x.t x.y := hm.trans_le x.adm.box_τ.1
  have hθ0 : 0 < x.R.θ x.t x.y := hm.trans_le x.adm.box_θ.1
  have ha := x.a_nonneg
  have hang := one_le_ang v
  have ha0 := ang_pos v
  have hu := x.adm.box_u
  set X := q₀ * ang v with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hq₀1 hang
  have hBa : c.B ≤ c.B * ang v := le_mul_of_one_le_right (by linarith) hang
  have h1 : |v 0 - x.R.u x.t x.y| ≤ X := by
    refine (abs_sub _ _).trans ?_
    have := ErrAux.abs_coord_le v 0
    rw [hX, hq₀]; linarith
  have h2 : ‖v - x.R.u x.t x.y • e1‖ ≤ X := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, show ‖e1‖ = 1 by simp [e1, stdBasis], mul_one]
    have := norm_le_ang v
    rw [hX, hq₀]; linarith
  have h3 : ‖v - x.R.u x.t x.y • e1‖ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : (v 0 - x.R.u x.t x.y) ^ 2 ≤ X ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hn := sq_nonneg ‖v - x.R.u x.t x.y • e1‖
  have hv := sq_nonneg (v 0 - x.R.u x.t x.y)
  have h5 : |(v 0 - x.R.u x.t x.y) ^ 2 - ‖v - x.R.u x.t x.y • e1‖ ^ 2 / 3| ≤ 2 * X ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  have h6 : |‖v - x.R.u x.t x.y • e1‖ ^ 2 / 2 - 5 / 2 * x.R.θ x.t x.y| ≤ X ^ 2 + 3 * c.B := by
    have := x.adm.box_θ.2
    rw [abs_le]; constructor <;> linarith
  have hb : |x.R.b x.t x.y| ≤ c.C * x.a := by
    have h7 := x.adm.slopes
    have := abs_nonneg (deriv (x.R.τ x.t) x.y)
    have := abs_nonneg (x.R.r₀ x.t x.y)
    change _ ≤ c.C * x.R.a x.t x.y
    linarith
  have hτi : (x.R.τ x.t x.y)⁻¹ ≤ c.m⁻¹ := inv_anti₀ hm x.adm.box_τ.1
  have hθi : (x.R.θ x.t x.y)⁻¹ ≤ c.m⁻¹ := inv_anti₀ hm x.adm.box_θ.1
  have hτp : 0 < (x.R.τ x.t x.y)⁻¹ := inv_pos.2 hτ0
  have hθp : 0 < (x.R.θ x.t x.y)⁻¹ := inv_pos.2 hθ0
  have h8 : |x.R.b x.t x.y / x.R.θ x.t x.y| ≤ c.C * x.a * c.m⁻¹ := by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos hθp]
    exact mul_le_mul hb hθi hθp.le (by positivity)
  have p2 : X ^ 2 ≤ q₀ ^ 2 * ang v ^ 3 := by
    rw [hX, mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hang (by norm_num)) (by positivity)
  have p3 : X * (X ^ 2 + 3 * c.B) ≤ q₀ * (q₀ ^ 2 + 3 * c.B) * ang v ^ 3 := by
    have h9 : 3 * c.B ≤ 3 * c.B * ang v ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hang)
    calc X * (X ^ 2 + 3 * c.B) ≤ X * (X ^ 2 + 3 * c.B * ang v ^ 2) := by gcongr
      _ = _ := by rw [hX]; ring
  unfold chapmanSource
  refine (abs_add_le _ _).trans ?_
  have t1 : |(x.R.τ x.t x.y)⁻¹ * x.R.a x.t x.y * ((v 0 - x.R.u x.t x.y) ^ 2 - ‖v - x.R.u x.t x.y • e1‖ ^ 2 / 3)| ≤
      c.m⁻¹ * (2 * q₀ ^ 2) * x.a * ang v ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos hτp, abs_of_nonneg (show 0 ≤ x.R.a x.t x.y from ha)]
    calc _ ≤ c.m⁻¹ * x.a * (2 * X ^ 2) := mul_le_mul (mul_le_mul_of_nonneg_right hτi ha) h5 (abs_nonneg _) (by positivity)
      _ ≤ c.m⁻¹ * x.a * (2 * (q₀ ^ 2 * ang v ^ 3)) := by gcongr
      _ = _ := by ring
  have t2 : |(x.R.τ x.t x.y)⁻¹ * (x.R.b x.t x.y / x.R.θ x.t x.y) * ((v 0 - x.R.u x.t x.y) *
      (‖v - x.R.u x.t x.y • e1‖ ^ 2 / 2 - 5 / 2 * x.R.θ x.t x.y))| ≤
      c.m⁻¹ * (c.C * c.m⁻¹) * (q₀ * (q₀ ^ 2 + 3 * c.B)) * x.a * ang v ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos hτp, abs_mul]
    calc _ ≤ c.m⁻¹ * (c.C * x.a * c.m⁻¹) * (X * (X ^ 2 + 3 * c.B)) :=
          mul_le_mul (mul_le_mul hτi h8 (abs_nonneg _) hcm.le) (mul_le_mul h1 h6 (abs_nonneg _) (by linarith))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ ≤ c.m⁻¹ * (c.C * x.a * c.m⁻¹) * (q₀ * (q₀ ^ 2 + 3 * c.B) * ang v ^ 3) := by gcongr
      _ = _ := by ring
  have n1 : 0 ≤ x.a * ang v ^ 3 := by positivity
  refine (add_le_add t1 t2).trans (le_of_sub_nonneg ?_)
  have e : (1 + S) * x.a * ang v ^ 3 - (c.m⁻¹ * (2 * q₀ ^ 2) * x.a * ang v ^ 3 +
      c.m⁻¹ * (c.C * c.m⁻¹) * (q₀ * (q₀ ^ 2 + 3 * c.B)) * x.a * ang v ^ 3) = x.a * ang v ^ 3 := by rw [hS]; ring
  rw [e]; exact n1

/-- The products of the small numbers are at most `C (cost + rem)`. -/
private lemma near_small_products {c : RefList} (hc : c.Good) {K : ℝ} (hK : 1 ≤ K) :
    ∃ E ≥ (1 : ℝ), ∀ x : NearSite c K,
      x.a * (x.r ^ 3 * (x.D + x.A ^ 3)) ≤ E * (x.cost + x.rem) ∧ x.a * x.A ^ 3 ≤ x.cost + x.rem ∧
      x.a * (x.r ^ 12 * x.D + x.A ^ 3) ≤ E * (x.cost + x.rem) ∧
      x.a * ((Real.sqrt x.e + x.A ^ 3) * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3)) ≤ E * (x.cost + x.rem) := by
  obtain ⟨Cr, hCr, hrad⟩ := rad_cube hc
  have hk : 0 < K := by linarith
  have hCrK : 0 ≤ Cr * K ^ 2 := by positivity
  refine ⟨2 + 3 * Cr + Cr * K ^ 2, by linarith, fun x => ?_⟩
  have hr := x.r_one hc
  have hr0 := x.r_pos hc
  have ha := x.a_nonneg
  have hA := x.A_pos
  have hsD := Real.sqrt_nonneg x.D
  have hD0 := x.D_nonneg
  have hse := Real.sqrt_nonneg x.e
  have hsq1 : Real.sqrt x.e ≤ 1 := Real.sqrt_le_one.2 x.ent1
  obtain ⟨-, s2, -, -⟩ := sqrt_D_le hK x hc
  have hsDK : Real.sqrt x.D ≤ K ^ 2 := by
    calc Real.sqrt x.D ≤ Real.sqrt x.D * x.r ^ 8 := le_mul_of_one_le_right hsD (one_le_pow₀ hr)
      _ ≤ _ := s2
  have k0 := hrad x 0 (by norm_num)
  have k3 := hrad x 3 (by norm_num)
  rw [pow_zero, one_mul] at k0
  have hA3 : x.A ^ 3 ≤ 1 := pow_le_one₀ hA.le x.A_one
  have hA32 : x.A ^ 3 ≤ x.A ^ 2 := pow_le_pow_of_le_one hA.le x.A_one (by norm_num)
  have hcost := x.cost_nonneg hc
  have hrem := x.rem_nonneg hc
  have hc1 : x.a * x.A ^ 2 ≤ x.cost := by
    have h6 := x.cost_A hc
    have h7 : 0 ≤ x.A ^ 2 * x.s := mul_nonneg (sq_nonneg _) x.s_nonneg
    linarith
  have hc2 : x.a * x.r ^ 6 * Real.sqrt x.e * Real.sqrt x.D ≤ x.rem ∧ x.a * x.r ^ 12 * x.D ≤ x.rem := by
    unfold NearSite.rem
    have n1 : 0 ≤ x.a * x.r ^ 12 * x.D := by positivity
    have n2 : 0 ≤ x.a * x.r ^ 6 * Real.sqrt x.e * Real.sqrt x.D := by positivity
    constructor <;> linarith
  have hS : 0 ≤ x.cost + x.rem := add_nonneg hcost hrem
  have hCK : 0 ≤ Cr * K ^ 2 := by positivity
  have hcA3 : x.a * x.A ^ 3 ≤ x.cost := (mul_le_mul_of_nonneg_left hA32 ha).trans hc1
  have hr3A : x.a * (x.r ^ 3 * x.A ^ 3) ≤ Cr * x.cost := by
    calc _ ≤ x.a * (Cr * x.A ^ 2) := mul_le_mul_of_nonneg_left k3 ha
      _ = Cr * (x.a * x.A ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc1 (by linarith)
  have hCc : 0 ≤ Cr * x.cost := by positivity
  have hCr' : 0 ≤ Cr * x.rem := by positivity
  have hKc : 0 ≤ Cr * K ^ 2 * x.cost := by positivity
  have hKr : 0 ≤ Cr * K ^ 2 * x.rem := by positivity
  have hexpand : (2 + 3 * Cr + Cr * K ^ 2) * (x.cost + x.rem) = 2 * x.cost + 2 * x.rem + 3 * (Cr * x.cost) + 3 * (Cr * x.rem) +
      Cr * K ^ 2 * x.cost + Cr * K ^ 2 * x.rem := by ring
  refine ⟨?_, by linarith, ?_, ?_⟩
  · have h1 : x.a * (x.r ^ 3 * x.D) ≤ x.rem := by
      refine le_trans ?_ hc2.2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by norm_num)) hD0) ha
    have e1 : x.a * (x.r ^ 3 * (x.D + x.A ^ 3)) = x.a * (x.r ^ 3 * x.D) + x.a * (x.r ^ 3 * x.A ^ 3) := by ring
    rw [e1, hexpand]; linarith
  · have e1 : x.a * (x.r ^ 12 * x.D + x.A ^ 3) = x.a * x.r ^ 12 * x.D + x.a * x.A ^ 3 := by ring
    rw [e1, hexpand]; linarith [hc2.2]
  · have h1 : x.a * (Real.sqrt x.e * (x.r ^ 3 * Real.sqrt x.D)) ≤ x.rem := by
      refine le_trans ?_ hc2.1
      calc _ = x.a * x.r ^ 3 * (Real.sqrt x.e * Real.sqrt x.D) := by ring
        _ ≤ x.a * x.r ^ 6 * (Real.sqrt x.e * Real.sqrt x.D) := by
            have := pow_le_pow_right₀ hr (show 3 ≤ 6 by norm_num)
            gcongr
        _ = _ := by ring
    have h2 : x.a * (Real.sqrt x.e * x.A ^ 3) ≤ x.cost := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) hcA3
      exact mul_le_of_le_one_left (by positivity) hsq1
    have h3 : x.a * (x.A ^ 3 * (x.r ^ 3 * Real.sqrt x.D)) ≤ K ^ 2 * (Cr * x.cost) := by
      calc _ = Real.sqrt x.D * (x.a * (x.r ^ 3 * x.A ^ 3)) := by ring
        _ ≤ K ^ 2 * (Cr * x.cost) := mul_le_mul hsDK hr3A (by positivity) (by positivity)
    have h4 : x.a * (x.A ^ 3 * x.A ^ 3) ≤ x.cost := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) hcA3
      exact mul_le_of_le_one_left (by positivity) hA3
    have e1 : x.a * ((Real.sqrt x.e + x.A ^ 3) * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3)) =
        x.a * (Real.sqrt x.e * (x.r ^ 3 * Real.sqrt x.D)) + x.a * (Real.sqrt x.e * x.A ^ 3) +
          x.a * (x.A ^ 3 * (x.r ^ 3 * Real.sqrt x.D)) + x.a * (x.A ^ 3 * x.A ^ 3) := by ring
    rw [e1, hexpand]; linarith

/-- The linear moments of `f` over the ball: the stress and the heat flux in the units of the gas. -/
private lemma near_linear {c : RefList} (hc : c.Good) {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ Q ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L),
      |bulkStress x.r x.g w.U| ≤ Q * (Real.sqrt x.D + x.A ^ 3) ∧
      |∫ v in x.ball, x.g v * ErrDenseAux.third (bulkCenter x.g + bulkRadius x.g • w.U) v| ≤ Q * (Real.sqrt x.D + x.A ^ 3) ∧
      |entFlux x.g + (2 * (bulkRadius x.g ^ 2 * w.θ))⁻¹ *
        ∫ v in x.ball, x.g v * ErrDenseAux.third (bulkCenter x.g + bulkRadius x.g • w.U) v| ≤ Q * (x.r ^ 12 * x.D + x.A ^ 3) := by
  have hk : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  refine ⟨K ^ 4 * L * K ^ 2 + K ^ 4 * L + K ^ 2 * L * K ^ 3, by
    have h1 : 1 ≤ K ^ 4 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) hL
    have h2 : 0 ≤ K ^ 4 * L * K ^ 2 := by positivity
    have h3 : 0 ≤ K ^ 2 * L * K ^ 3 := by positivity
    linarith, fun x w => ?_⟩
  have hrb := bulkRadius_pos x.fin.nonneg x.mass
  have hρ := x.mass
  have hA := x.A_pos
  have hD0 := x.D_nonneg
  have hsD := Real.sqrt_nonneg x.D
  have hr0 := x.r_pos hc
  have hr := x.r_one hc
  have hθ := w.θ_pos
  obtain ⟨-, -, -, hDb⟩ := sqrt_D_le hK x hc
  set Uc := bulkCenter x.g with hUc
  set rb := bulkRadius x.g with hrbd
  -- the change of variables
  have hgs : ∀ z, x.g (Uc + rb • z) = (rb ^ 3)⁻¹ * (dens x.g * bulkScale x.g z) := fun z => by
    unfold bulkScale rescale
    rw [← hUc, ← hrbd]
    field_simp
  have hco : ∀ (z : Vec3) (i : Fin 3), (Uc + rb • z) i - (Uc + rb • w.U) i = rb * (z i - w.U i) := fun z i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hno : ∀ z : Vec3, ‖Uc + rb • z - (Uc + rb • w.U)‖ ^ 2 = rb ^ 2 * ‖z - w.U‖ ^ 2 := fun z => by
    rw [show Uc + rb • z - (Uc + rb • w.U) = rb • (z - w.U) by rw [smul_sub]; abel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  set I₁ := ∫ v in Metric.closedBall (0 : Vec3) x.r, ((v 0 - w.U 0) ^ 2 - ‖v - w.U‖ ^ 2 / 3) * bulkScale x.g v with hI₁
  set I₂ := ∫ v in Metric.closedBall (0 : Vec3) x.r, (v 0 - w.U 0) * ‖v - w.U‖ ^ 2 * bulkScale x.g v with hI₂
  have e1 : bulkStress x.r x.g w.U = dens x.g * rb ^ 2 * I₁ := by
    unfold bulkStress
    simp only [← hUc, ← hrbd]
    rw [NearAux.affine_set Uc hrb x.r, hI₁, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hco, hno, hgs]
    field_simp
  have e2 : (∫ v in x.ball, x.g v * ErrDenseAux.third (Uc + rb • w.U) v) = dens x.g * rb ^ 3 * I₂ := by
    unfold NearSite.ball ErrDenseAux.third
    rw [NearAux.affine_set Uc hrb x.r, hI₂, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hco, hno, hgs]
    field_simp
  have hlin := w.bounds.linear
  have hfl := w.bounds.flux
  have b1 : |I₂| ≤ L * Real.sqrt x.Db + L * x.A ^ 3 := by
    have := abs_nonneg I₁
    have h2 : |I₂| + |I₁| + (|∫ v in Metric.closedBall (0 : Vec3) x.r, (v 0 - w.U 0) * (v 1 - w.U 1) * bulkScale x.g v| +
      |∫ v in Metric.closedBall (0 : Vec3) x.r, (v 0 - w.U 0) * (v 2 - w.U 2) * bulkScale x.g v|) ≤ L * Real.sqrt x.Db + L * x.A ^ 3 := hlin
    have h3 := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) x.r, (v 0 - w.U 0) * (v 1 - w.U 1) * bulkScale x.g v)
    have h4 := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) x.r, (v 0 - w.U 0) * (v 2 - w.U 2) * bulkScale x.g v)
    linarith
  have b2 : |I₁| ≤ L * Real.sqrt x.Db + L * x.A ^ 3 := by
    have := abs_nonneg I₂
    have h2 : |I₂| + |I₁| + (|∫ v in Metric.closedBall (0 : Vec3) x.r, (v 0 - w.U 0) * (v 1 - w.U 1) * bulkScale x.g v| +
      |∫ v in Metric.closedBall (0 : Vec3) x.r, (v 0 - w.U 0) * (v 2 - w.U 2) * bulkScale x.g v|) ≤ L * Real.sqrt x.Db + L * x.A ^ 3 := hlin
    have h3 := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) x.r, (v 0 - w.U 0) * (v 1 - w.U 1) * bulkScale x.g v)
    have h4 := abs_nonneg (∫ v in Metric.closedBall (0 : Vec3) x.r, (v 0 - w.U 0) * (v 2 - w.U 2) * bulkScale x.g v)
    linarith
  have hY : L * Real.sqrt x.Db + L * x.A ^ 3 ≤ (L * K ^ 2 + L) * (Real.sqrt x.D + x.A ^ 3) := by
    have n1 : L * Real.sqrt x.Db ≤ L * (K ^ 2 * Real.sqrt x.D) := mul_le_mul_of_nonneg_left hDb hL0.le
    have n2 : 0 ≤ L * Real.sqrt x.D := by positivity
    have n3 : 0 ≤ L * K ^ 2 * x.A ^ 3 := by positivity
    linarith
  have hKs : ∀ j ≤ 3, dens x.g * rb ^ j ≤ K ^ 4 := fun j hj => by
    calc dens x.g * rb ^ j ≤ K * K ^ j := mul_le_mul x.dens_hi (pow_le_pow_left₀ hrb.le x.rad_hi j) (by positivity) hk.le
      _ = K ^ (j + 1) := by ring
      _ ≤ K ^ 4 := pow_le_pow_right₀ hK (by omega)
  have hYs : 0 ≤ Real.sqrt x.D + x.A ^ 3 := by positivity
  have hK5 : 0 ≤ K ^ 2 * L * K ^ 3 := by positivity
  have gen : ∀ (j : ℕ) (I : ℝ), j ≤ 3 → |I| ≤ L * Real.sqrt x.Db + L * x.A ^ 3 →
      |dens x.g * rb ^ j * I| ≤ (K ^ 4 * L * K ^ 2 + K ^ 4 * L + K ^ 2 * L * K ^ 3) * (Real.sqrt x.D + x.A ^ 3) := by
    intro j I hj hI
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ K ^ 4 * ((L * K ^ 2 + L) * (Real.sqrt x.D + x.A ^ 3)) := mul_le_mul (hKs j hj) (hI.trans hY) (abs_nonneg _) (by positivity)
      _ = (K ^ 4 * L * K ^ 2 + K ^ 4 * L) * (Real.sqrt x.D + x.A ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hYs
  refine ⟨by rw [e1]; exact gen 2 I₁ (by norm_num) b2, by rw [e2]; exact gen 3 I₂ le_rfl b1, ?_⟩
  have e3 : entFlux x.g = dens x.g * rb * entFlux (bulkScale x.g) := entFlux_rescale x.fin x.mass Uc hrb
  have e4 : entFlux x.g + (2 * (rb ^ 2 * w.θ))⁻¹ * (∫ v in x.ball, x.g v * ErrDenseAux.third (Uc + rb • w.U) v) =
      dens x.g * rb * (entFlux (bulkScale x.g) + (2 * w.θ)⁻¹ * I₂) := by
    rw [e2, e3]; field_simp
  rw [e4, abs_mul, abs_of_nonneg (by positivity)]
  have hDbD := x.Db_le hK
  calc _ ≤ K ^ 2 * (L * x.r ^ 12 * x.Db + L * x.A ^ 3) := by
        refine mul_le_mul ?_ hfl (abs_nonneg _) (by positivity)
        calc dens x.g * rb ≤ K * K := mul_le_mul x.dens_hi x.rad_hi hrb.le hk.le
          _ = K ^ 2 := by ring
    _ ≤ K ^ 2 * (L * x.r ^ 12 * (K ^ 3 * x.D) + L * x.A ^ 3) := by gcongr
    _ ≤ _ := by
        have hr12 : 0 ≤ x.r ^ 12 * x.D := by positivity
        have n0 : K ^ 2 * L ≤ K ^ 4 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hL0.le
        have n1 : K ^ 2 * L * x.A ^ 3 ≤ K ^ 4 * L * x.A ^ 3 := mul_le_mul_of_nonneg_right n0 (by positivity)
        have n2 : 0 ≤ (K ^ 4 * L * K ^ 2 + K ^ 4 * L) * (x.r ^ 12 * x.D) := by positivity
        have n3 : 0 ≤ (K ^ 4 * L * K ^ 2 + K ^ 2 * L * K ^ 3) * x.A ^ 3 := by positivity
        linarith

private lemma near_source_error {c : RefList} (hc : c.Good)
    {K L P J C κ : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 1 ≤ P) (hJ : 1 ≤ J)
    (hC : 1 ≤ C) (hκ : 0 < κ) :
    ∃ B ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L),
      NearDistance w P → NearParameters w J →
      ∀ ζ : Vec3 → ℝ, Measurable ζ →
        (∀ v, |ζ v| ≤ C * x.a * ang v ^ 4 *
          ((if κ * x.r ≤ ang v then 1 else 0) + Real.exp (-(κ * x.r ^ 2)))) →
        (∀ v, |chapmanSource x.R x.t x.y v - ζ v| ≤
          C * x.a * ang v * x.r ^ 3 + |chapmanSource x.R x.t x.y v| *
            (if κ * x.r ≤ ang v then 0 else 1)) →
        x.flux + (∫ v, w.G v * (chapmanSource x.R x.t x.y v - ζ v)) -
          x.a * (dens x.g * bulkStress x.r x.g w.U) ≤ B * (x.cost + x.rem) := by
  have hk : 0 < K := by linarith
  have hm := hc.m_pos
  have hB := hc.one_le_B
  have hcC := hc.one_le_C
  have hP0 : 0 < P := by linarith
  have hJ0 : 0 < J := by linarith
  have hC0 : 0 < C := by linarith
  have hcm : 0 < c.m⁻¹ := inv_pos.2 hm
  obtain ⟨P₀, hP₀, hbox⟩ := near_fit_box hc hK L
  obtain ⟨N, hN0, hN⟩ := near_choose_N hc
  obtain ⟨T₁, hT₁, htail₁⟩ := near_tail hc hK L one_pos
  obtain ⟨T₂, hT₂, htail₂⟩ := near_fast hc hK L hκ
  obtain ⟨Ct, hCt, hMt⟩ := NearAux.ball_tail hP₀ hK N 3
  obtain ⟨Cκ, hCκ, hexp⟩ := near_exp_power hκ hN0
  obtain ⟨S, hS, hsrc⟩ := near_source_bound hc
  obtain ⟨E, hE, hprod⟩ := near_small_products hc hK
  obtain ⟨Q, hQ, hlin⟩ := near_linear hc hK hL
  have hE0 : 0 < E := by linarith
  have hQ0 : 0 < Q := by linarith
  have hP₀0 : 0 < P₀ := by linarith
  have hcC0 : 0 < c.C := by linarith
  -- the constants of the parts
  set Z₁ := T₁ * (C + S * κ ^ 2) * E with hZ₁
  set Z₂ := C * (27 * K ^ 3) * T₂ * E + C * Cκ * P * (K ^ 2 + 1) with hZ₂
  set mt := 2 * (1 + P₀) ^ 3 * Ct with hmt
  set Z₃ := K * Q * E + c.m⁻¹ * mt + c.C * Q * (c.m⁻¹ * K + K * (J * (c.m⁻¹ * P₀))) * E +
    c.m⁻¹ * (c.C * c.m⁻¹) * (2 * J * P * E + mt) + K * c.C * Q * E with hZ₃
  have hmt0 : 0 < mt := by positivity
  have hZ₁0 : 0 ≤ Z₁ := by positivity
  have hZ₂0 : 0 ≤ Z₂ := by positivity
  have hZ₃0 : 0 ≤ Z₃ := by positivity
  refine ⟨1 + (Z₁ + Z₂ + Z₃), by linarith, ?_⟩
  intro x w hd hp ζ hζm hζ₁ hζ₂
  obtain ⟨pr1, pr2, pr3, pr4⟩ := hprod x
  have hsum : 0 ≤ x.cost + x.rem := add_nonneg (x.cost_nonneg hc) (x.rem_nonneg hc)
  obtain ⟨-, b1, b2⟩ := hbox x w
  obtain ⟨p, h6p, Kp, hKp, hloc, hld, hlm, hlt⟩ := near_loc w b1
  have hr := x.r_one hc
  have hr0 := x.r_pos hc
  have ha := x.a_nonneg
  have hA := x.A_pos
  have hD0 := x.D_nonneg
  have hsD := Real.sqrt_nonneg x.D
  have hse := Real.sqrt_nonneg x.e
  have hA3 : 0 < x.A ^ 3 := by positivity
  have hrad : (x.r ^ N)⁻¹ ≤ x.A ^ 3 := near_radius_tail hc hN x.adm
  have hτ0 : 0 < x.R.τ x.t x.y := hm.trans_le x.adm.box_τ.1
  have hθ0 : 0 < x.R.θ x.t x.y := hm.trans_le x.adm.box_θ.1
  have hrb := bulkRadius_pos x.fin.nonneg x.mass
  have hbm := ball_meas x
  set chap := chapmanSource x.R x.t x.y with hchap
  have hchm : Measurable chap := by
    rw [hchap]; unfold chapmanSource; fun_prop
  have hch : ∀ v, |chap v| ≤ S * x.a * ang v ^ 3 := fun v => hsrc x v
  have hGm := w.G_meas
  have i3 := near_G_ang w 3 le_rfl
  have i1 : Integrable fun v => ang v * |w.G v| := by simpa only [pow_one] using near_G_ang w 1 (by norm_num)
  have hang13 : ∀ v, ang v ≤ ang v ^ 3 := fun v => by
    calc ang v = ang v ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (one_le_ang v) (by norm_num)
  have iG : ∀ (f : Vec3 → ℝ) (q : ℝ), Measurable f → (∀ v, |f v| ≤ q * ang v ^ 3) → Integrable fun v => w.G v * f v := by
    intro f q hf hq
    refine (i3.const_mul q).mono' (hGm.mul hf).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ |w.G v| * (q * ang v ^ 3) := mul_le_mul_of_nonneg_left (hq v) (abs_nonneg _)
      _ = _ := by ring
  have hdm : Measurable fun v => chap v - ζ v := hchm.sub hζm
  have hdb : ∀ v, |chap v - ζ v| ≤ (C * x.a * x.r ^ 3 + S * x.a) * ang v ^ 3 := by
    intro v
    refine (hζ₂ v).trans ?_
    have h1 : |chap v| * (if κ * x.r ≤ ang v then 0 else 1) ≤ |chap v| := by
      split_ifs
      · rw [mul_zero]; exact abs_nonneg _
      · rw [mul_one]
    have h2 : C * x.a * ang v * x.r ^ 3 ≤ C * x.a * x.r ^ 3 * ang v ^ 3 := by
      calc _ = C * x.a * x.r ^ 3 * ang v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hang13 v) (by positivity)
    have h3 := hch v
    rw [add_mul]
    exact add_le_add h2 (h1.trans h3)
  have hζb : ∀ v, |ζ v| ≤ (C * x.a * x.r ^ 3 + 2 * (S * x.a)) * ang v ^ 3 := by
    intro v
    have h1 := abs_sub (chap v) (chap v - ζ v)
    rw [sub_sub_cancel] at h1
    have := hdb v
    have := hch v
    linarith
  have iC := iG chap _ hchm hch
  have iζ := iG ζ _ hζm hζb
  have id' := iG _ _ hdm hdb
  -- the splitting
  have hsplit : (∫ v, w.G v * (chap v - ζ v)) = (∫ v in x.ball, w.G v * chap v) - (∫ v in x.ball, w.G v * ζ v) +
      ∫ v in x.ballᶜ, w.G v * (chap v - ζ v) := by
    rw [← integral_add_compl hbm id', ← integral_sub iC.integrableOn iζ.integrableOn]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    ring
  -- the first part: outside of the ball
  have hpart₁ : |∫ v in x.ballᶜ, w.G v * (chap v - ζ v)| ≤ Z₁ * (x.cost + x.rem) := by
    have h1 : ∀ v, |w.G v * (chap v - ζ v)| ≤ x.a * x.r ^ 3 * (C + S * κ ^ 2) * (ang v * |w.G v|) := by
      intro v
      rw [abs_mul]
      have h2 : |chap v - ζ v| ≤ x.a * x.r ^ 3 * (C + S * κ ^ 2) * ang v := by
        refine (hζ₂ v).trans ?_
        have h3 : |chap v| * (if κ * x.r ≤ ang v then 0 else 1) ≤ S * κ ^ 2 * x.a * x.r ^ 3 * ang v := by
          split_ifs with h
          · rw [mul_zero]; have := ang_pos v; positivity
          · rw [mul_one]
            have h4 : ang v ≤ κ * x.r := (not_le.1 h).le
            have h5 : ang v ^ 2 ≤ κ ^ 2 * x.r ^ 3 := by
              calc ang v ^ 2 ≤ (κ * x.r) ^ 2 := pow_le_pow_left₀ (ang_pos v).le h4 2
                _ = κ ^ 2 * x.r ^ 2 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by norm_num)) (by positivity)
            calc |chap v| ≤ S * x.a * (ang v ^ 2 * ang v) := (hch v).trans (le_of_eq (by ring))
              _ ≤ S * x.a * (κ ^ 2 * x.r ^ 3 * ang v) := by have := ang_pos v; gcongr
              _ = _ := by ring
        have e1 : x.a * x.r ^ 3 * (C + S * κ ^ 2) * ang v = C * x.a * ang v * x.r ^ 3 + S * κ ^ 2 * x.a * x.r ^ 3 * ang v := by ring
        rw [e1]; exact add_le_add le_rfl h3
      calc _ ≤ |w.G v| * (x.a * x.r ^ 3 * (C + S * κ ^ 2) * ang v) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = _ := by ring
    have h2 := norm_integral_le_of_norm_le (μ := volume.restrict x.ballᶜ) (i1.const_mul (x.a * x.r ^ 3 * (C + S * κ ^ 2))).integrableOn
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact h1 v)
    rw [Real.norm_eq_abs, integral_const_mul] at h2
    have h3 := htail₁ x w
    rw [one_mul] at h3
    calc _ ≤ x.a * x.r ^ 3 * (C + S * κ ^ 2) * (T₁ * (x.D + x.A ^ 3)) := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = T₁ * (C + S * κ ^ 2) * (x.a * (x.r ^ 3 * (x.D + x.A ^ 3))) := by ring
      _ ≤ T₁ * (C + S * κ ^ 2) * (E * (x.cost + x.rem)) := mul_le_mul_of_nonneg_left pr1 (by positivity)
      _ = _ := by rw [hZ₁]; ring
  -- the second part: the remainder of the source in the ball
  have hpart₂ : |∫ v in x.ball, w.G v * ζ v| ≤ Z₂ * (x.cost + x.rem) := by
    set ex := Real.exp (-(κ * x.r ^ 2)) with hex
    have hex0 : 0 < ex := Real.exp_pos _
    have hexA : ex ≤ Cκ * x.A ^ 3 := (hexp x.r hr).trans (mul_le_mul_of_nonneg_left hrad (by linarith))
    have hFm : MeasurableSet {v : Vec3 | κ * x.r ≤ ang v} := measurableSet_le measurable_const measurable_ang
    have hGi : Integrable fun v => |w.G v| := by simpa only [pow_zero, one_mul] using near_G_ang w 0 (by norm_num)
    have i4 : IntegrableOn (fun v => ang v ^ 4 * |w.G v|) x.ball :=
      IntegrableOn.continuousOn_mul (ErrDenseAux.continuous_ang.pow 4).continuousOn hGi.integrableOn (isCompact_closedBall _ _)
    have h1 : ∀ v ∈ x.ball, |w.G v * ζ v| ≤ C * x.a * (27 * K ^ 3) * x.r ^ 3 *
        ({v : Vec3 | κ * x.r ≤ ang v}.indicator (fun v => ang v * |w.G v|) v) + C * x.a * ex * (ang v ^ 4 * |w.G v|) := by
      intro v hv
      have h2 : ang v ≤ 3 * K * x.r := by
        have h3 : ‖v - bulkCenter x.g‖ ≤ x.r * bulkRadius x.g := by
          have : v ∈ Metric.closedBall (bulkCenter x.g) (x.r * bulkRadius x.g) := hv
          rwa [Metric.mem_closedBall, dist_eq_norm] at this
        have h4 : ‖v‖ ≤ ‖v - bulkCenter x.g‖ + ‖bulkCenter x.g‖ := by
          have := norm_add_le (v - bulkCenter x.g) (bulkCenter x.g)
          rwa [sub_add_cancel] at this
        have h5 : x.r * bulkRadius x.g ≤ x.r * K := mul_le_mul_of_nonneg_left x.rad_hi hr0.le
        have h6 : ang v ≤ 1 + ‖v‖ := by
          have := ang_sq v
          nlinarith [norm_nonneg v, one_le_ang v]
        have h7 := x.center
        have h8 : K ≤ K * x.r := le_mul_of_one_le_right hk.le hr
        have h9 : 1 ≤ K * x.r := hK.trans h8
        linarith
      have h3 : ang v ^ 4 ≤ 27 * K ^ 3 * x.r ^ 3 * ang v := by
        calc ang v ^ 4 = ang v ^ 3 * ang v := by ring
          _ ≤ (3 * K * x.r) ^ 3 * ang v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ang_pos v).le h2 3) (ang_pos v).le
          _ = _ := by ring
      have hz := hζ₁ v
      rw [abs_mul]
      have hG0 := abs_nonneg (w.G v)
      have ha4 : 0 ≤ ang v ^ 4 := pow_nonneg (ang_pos v).le 4
      by_cases hF : κ * x.r ≤ ang v
      · rw [indicator_of_mem (show v ∈ {v : Vec3 | κ * x.r ≤ ang v} from hF)]
        rw [if_pos hF] at hz
        calc _ ≤ |w.G v| * (C * x.a * ang v ^ 4 * (1 + ex)) := mul_le_mul_of_nonneg_left hz hG0
          _ = C * x.a * |w.G v| * ang v ^ 4 + C * x.a * ex * (ang v ^ 4 * |w.G v|) := by ring
          _ ≤ C * x.a * |w.G v| * (27 * K ^ 3 * x.r ^ 3 * ang v) + C * x.a * ex * (ang v ^ 4 * |w.G v|) := by gcongr
          _ = _ := by ring
      · rw [indicator_of_notMem (show v ∉ {v : Vec3 | κ * x.r ≤ ang v} from hF), mul_zero, zero_add]
        rw [if_neg hF, zero_add] at hz
        calc _ ≤ |w.G v| * (C * x.a * ang v ^ 4 * ex) := mul_le_mul_of_nonneg_left hz hG0
          _ = _ := by ring
    have j1 := ((i1.indicator hFm).const_mul (C * x.a * (27 * K ^ 3) * x.r ^ 3)).integrableOn (s := x.ball)
    have j2 := i4.const_mul (C * x.a * ex)
    have h2 := norm_integral_le_of_norm_le (μ := volume.restrict x.ball) (j1.add j2)
      ((ae_restrict_iff' hbm).2 (Eventually.of_forall fun v hv => by rw [Real.norm_eq_abs]; exact h1 v hv))
    rw [Real.norm_eq_abs, integral_add' j1 j2, integral_const_mul, integral_const_mul] at h2
    have h3 : (∫ v in x.ball, {v : Vec3 | κ * x.r ≤ ang v}.indicator (fun v => ang v * |w.G v|) v) ≤ T₂ * (x.D + x.A ^ 3) := by
      refine (setIntegral_le_integral (i1.indicator hFm) (Eventually.of_forall fun v =>
        indicator_nonneg (fun v _ => mul_nonneg (ang_pos v).le (abs_nonneg _)) v)).trans ?_
      rw [integral_indicator hFm]
      exact htail₂ x w
    have h4 : (∫ v in x.ball, ang v ^ 4 * |w.G v|) ≤ P * (K ^ 2 + 1) := by
      refine hd.2.2.trans (mul_le_mul_of_nonneg_left ?_ hP0.le)
      obtain ⟨-, s2, -, -⟩ := sqrt_D_le hK x hc
      have h5 : x.r ^ 3 * Real.sqrt x.D ≤ Real.sqrt x.D * x.r ^ 8 := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by norm_num)) hsD
      have h6 : x.A ^ 3 ≤ 1 := pow_le_one₀ hA.le x.A_one
      linarith
    calc _ ≤ C * x.a * (27 * K ^ 3) * x.r ^ 3 * (T₂ * (x.D + x.A ^ 3)) + C * x.a * (Cκ * x.A ^ 3) * (P * (K ^ 2 + 1)) := by
          refine h2.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) ?_)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexA (by positivity)) h4
            (integral_nonneg fun v => mul_nonneg (pow_nonneg (ang_pos v).le 4) (abs_nonneg _)) (by positivity)
      _ = C * (27 * K ^ 3) * T₂ * (x.a * (x.r ^ 3 * (x.D + x.A ^ 3))) + C * Cκ * P * (K ^ 2 + 1) * (x.a * x.A ^ 3) := by ring
      _ ≤ C * (27 * K ^ 3) * T₂ * (E * (x.cost + x.rem)) + C * Cκ * P * (K ^ 2 + 1) * (x.cost + x.rem) := by gcongr
      _ = _ := by rw [hZ₂]; ring
  -- the third part: the source itself and the flux
  have hpart₃ : x.flux + (∫ v in x.ball, w.G v * chap v) - x.a * (dens x.g * bulkStress x.r x.g w.U) ≤ Z₃ * (x.cost + x.rem) := by
    obtain ⟨ls, lq, lf⟩ := hlin x w
    set U' := bulkCenter x.g + bulkRadius x.g • w.U with hU'
    set θ' := bulkRadius x.g ^ 2 * w.θ with hθ'
    set u := x.R.u x.t x.y with hu
    set ρb := (x.R.τ x.t x.y)⁻¹ with hρb
    set θb := x.R.θ x.t x.y with hθb
    set bb := x.R.b x.t x.y with hbb
    set σb := bulkStress x.r x.g w.U with hσb
    set qb := ∫ v in x.ball, x.g v * ErrDenseAux.third U' v with hqb
    have hρ := x.mass
    have hρK := x.dens_hi
    have hθ'0 : 0 < θ' := mul_pos (pow_pos hrb 2) w.θ_pos
    have hρb0 : 0 < ρb := inv_pos.2 hτ0
    have hρbm : ρb ≤ c.m⁻¹ := inv_anti₀ hm x.adm.box_τ.1
    have hθbi : θb⁻¹ ≤ c.m⁻¹ := inv_anti₀ hm x.adm.box_θ.1
    have hθ'i : θ'⁻¹ ≤ P₀ := by have h := inv_anti₀ (inv_pos.2 hP₀0) b1.θ_ge; rwa [inv_inv] at h
    have hbbC : |bb| ≤ c.C * x.a := by
      have h7 := x.adm.slopes
      have h8 := abs_nonneg (deriv (x.R.τ x.t) x.y)
      have h9 := abs_nonneg (x.R.r₀ x.t x.y)
      change _ ≤ c.C * x.R.a x.t x.y
      linarith
    have hMpos : ∀ v, 0 < w.M v := fun v => maxwellian_pos (mul_pos x.mass w.α_pos) hθ'0 _ v
    -- the function `G` in the ball
    have hlM : locMax (nearB w) = w.M := by unfold locMax; rw [hld, hlm, hlt]; rfl
    have hGB : ∀ v, nearB w v - locMax (nearB w) v = x.ball.indicator w.G v := fun v => by rw [hlM]; unfold nearB; ring
    have hset : ∀ f : Vec3 → ℝ, (∫ v, (nearB w v - locMax (nearB w) v) * f v) = ∫ v in x.ball, w.G v * f v := by
      intro f
      rw [← integral_indicator hbm]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [hGB]
      by_cases h : v ∈ x.ball
      · simp only [indicator_of_mem h]
      · simp only [indicator_of_notMem h, zero_mul]
    have hpoly : ∀ a₀ d0 d1 d2 c₀ : ℝ, (∫ v in x.ball, w.G v * (a₀ + d0 * v 0 + d1 * v 1 + d2 * v 2 + c₀ * ‖v‖ ^ 2)) = 0 := fun a₀ d0 d1 d2 c₀ => by
      rw [← hset]; exact hloc.orth_poly a₀ d0 d1 d2 c₀
    have hpm : ∀ a₀ d0 d1 d2 c₀ : ℝ, IntegrableOn (fun v => w.G v * (a₀ + d0 * v 0 + d1 * v 1 + d2 * v 2 + c₀ * ‖v‖ ^ 2)) x.ball := by
      intro a₀ d0 d1 d2 c₀
      refine (iG _ (|a₀| + |d0| + |d1| + |d2| + |c₀|) (by fun_prop) fun v => ?_).integrableOn
      have g1 := one_le_ang v
      have g3 : ∀ j ≤ 3, ang v ^ j ≤ ang v ^ 3 := fun j hj => pow_le_pow_right₀ g1 hj
      have k0 : (1 : ℝ) ≤ ang v ^ 3 := one_le_pow₀ g1
      have k1 : ∀ i : Fin 3, |v i| ≤ ang v ^ 3 := fun i => (ErrAux.abs_coord_le v i).trans (hang13 v)
      have k2 : ‖v‖ ^ 2 ≤ ang v ^ 3 := (pow_le_pow_left₀ (norm_nonneg v) (norm_le_ang v) 2).trans (g3 2 (by norm_num))
      have l0 := mul_le_mul_of_nonneg_left k0 (abs_nonneg a₀)
      have l1 := mul_le_mul_of_nonneg_left (k1 0) (abs_nonneg d0)
      have l2 := mul_le_mul_of_nonneg_left (k1 1) (abs_nonneg d1)
      have l3 := mul_le_mul_of_nonneg_left (k1 2) (abs_nonneg d2)
      have l4 := mul_le_mul_of_nonneg_left k2 (abs_nonneg c₀)
      have q1 := abs_add_le (a₀ + d0 * v 0 + d1 * v 1 + d2 * v 2) (c₀ * ‖v‖ ^ 2)
      have q2 := abs_add_le (a₀ + d0 * v 0 + d1 * v 1) (d2 * v 2)
      have q3 := abs_add_le (a₀ + d0 * v 0) (d1 * v 1)
      have q4 := abs_add_le a₀ (d0 * v 0)
      rw [abs_mul] at q2 q3 q4
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)] at q1
      linarith
    set st : Vec3 → ℝ := fun v => (v 0 - U' 0) ^ 2 - ‖v - U'‖ ^ 2 / 3 with hst
    have hstm : Measurable st := by rw [hst]; fun_prop
    have h3m : ∀ V : Vec3, Measurable (ErrDenseAux.third V) := ErrDenseAux.measurable_third
    have hU'P : ‖U'‖ ≤ P₀ := b1.U_le
    have huP : ‖u • e1‖ ≤ P₀ := b2.U_le
    have h1P : 1 ≤ 1 + P₀ := by linarith
    have hstb : ∀ v, |st v| ≤ 2 * (1 + P₀) ^ 3 * ang v ^ 3 := by
      intro v
      have g1 := ErrDenseAux.abs_sub_apply_le hU'P v
      have g2 := ErrDenseAux.norm_sub_le_ang hU'P v
      have g3 : (v 0 - U' 0) ^ 2 ≤ ((1 + P₀) * ang v) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) g1 2
      have g4 : ‖v - U'‖ ^ 2 ≤ ((1 + P₀) * ang v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) g2 2
      have g5 : ((1 + P₀) * ang v) ^ 2 ≤ (1 + P₀) ^ 3 * ang v ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h1P (one_le_ang v)) (by norm_num)
      have g6 := sq_nonneg (v 0 - U' 0)
      have g7 := sq_nonneg ‖v - U'‖
      rw [hst, abs_le]; constructor <;> linarith
    have h3b : ∀ V : Vec3, ‖V‖ ≤ P₀ → ∀ v, |ErrDenseAux.third V v| ≤ 2 * (1 + P₀) ^ 3 * ang v ^ 3 := by
      intro V hV v
      have g := ErrDenseAux.abs_third_le hV v
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at g
      refine g.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (ang_pos v).le 3))
      have : 0 ≤ (1 + P₀) ^ 3 := by positivity
      linarith
    -- the tails of the Maxwellian
    obtain ⟨iMt, -, tMt⟩ := hMt _ _ _ b1 (bulkCenter x.g) (bulkRadius x.g) x.center x.rad_lo x.r hr
    have hMf : ∀ f : Vec3 → ℝ, Measurable f → (∀ v, |f v| ≤ 2 * (1 + P₀) ^ 3 * ang v ^ 3) → (∫ v, w.M v * f v) = 0 →
        Integrable (fun v => w.M v * f v) ∧ |∫ v in x.ball, w.M v * f v| ≤ mt * x.A ^ 3 := by
      intro f hf hfb h0
      have k1 : ∀ v, |w.M v * f v| ≤ 2 * (1 + P₀) ^ 3 * (ang v ^ 3 * w.M v) := fun v => by
        rw [abs_mul, abs_of_pos (hMpos v)]
        calc _ ≤ w.M v * (2 * (1 + P₀) ^ 3 * ang v ^ 3) := mul_le_mul_of_nonneg_left (hfb v) (hMpos v).le
          _ = _ := by ring
      have k2 : Integrable fun v => w.M v * f v :=
        (iMt.const_mul (2 * (1 + P₀) ^ 3)).mono' (w.M_fin.meas.mul hf).aestronglyMeasurable
          (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact k1 v)
      refine ⟨k2, ?_⟩
      have k3 := integral_add_compl hbm k2
      rw [h0] at k3
      have k4 : (∫ v in x.ball, w.M v * f v) = -∫ v in x.ballᶜ, w.M v * f v := by linarith
      rw [k4, abs_neg]
      have k5 := norm_integral_le_of_norm_le (μ := volume.restrict x.ballᶜ) (iMt.const_mul (2 * (1 + P₀) ^ 3)).integrableOn
        (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact k1 v)
      rw [Real.norm_eq_abs, integral_const_mul] at k5
      calc _ ≤ 2 * (1 + P₀) ^ 3 * (Ct * (x.r ^ N)⁻¹) := k5.trans (mul_le_mul_of_nonneg_left tMt (by positivity))
        _ ≤ 2 * (1 + P₀) ^ 3 * (Ct * x.A ^ 3) := by gcongr
        _ = _ := by rw [hmt]; ring
    have hM0t : (∫ v, w.M v * ErrDenseAux.third U' v) = 0 := ErrDenseAux.integral_maxwellian_odd _ _ _
    have hM0s : (∫ v, w.M v * st v) = 0 := by
      have k1 := ErrDenseAux.integral_maxwellian_coord_sq (mul_pos x.mass w.α_pos) hθ'0 U'
      obtain ⟨p1, p2, p3⟩ := LayerAux.mx_params (mul_pos x.mass w.α_pos) hθ'0 U'
      have k2 := PressAux.vf_temp_eq (f := w.M) (by change 0 < dens (maxwellian _ _ _); rw [p1]; exact mul_pos x.mass w.α_pos)
      have k3 : (∫ v, ‖v - U'‖ ^ 2 * w.M v) = 3 * (dens x.g * w.α) * θ' := by
        have e1 : meanV w.M = U' := p2
        have e2 : dens w.M = dens x.g * w.α := p1
        have e3 : tempV w.M = θ' := p3
        rw [e1, e2, e3] at k2; exact k2
      have k4 : Integrable fun v => w.M v * (v 0 - U' 0) ^ 2 := by
        refine (iMt.const_mul ((1 + P₀) ^ 3)).mono' (w.M_fin.meas.mul (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun v => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hMpos v), abs_of_nonneg (sq_nonneg _)]
        have g1 := ErrDenseAux.abs_sub_apply_le hU'P v
        have g3 : (v 0 - U' 0) ^ 2 ≤ ((1 + P₀) * ang v) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) g1 2
        have g5 : ((1 + P₀) * ang v) ^ 2 ≤ (1 + P₀) ^ 3 * ang v ^ 3 := by
          rw [← mul_pow]
          exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h1P (one_le_ang v)) (by norm_num)
        calc _ ≤ w.M v * ((1 + P₀) ^ 3 * ang v ^ 3) := mul_le_mul_of_nonneg_left (g3.trans g5) (hMpos v).le
          _ = (1 + P₀) ^ 3 * (ang v ^ 3 * w.M v) := by ring
      have k5 : Integrable fun v => ‖v - U'‖ ^ 2 * w.M v := PressAux.vf_sub_sq w.M_fin U'
      have e1 : (fun v => w.M v * st v) = (fun v => w.M v * (v 0 - U' 0) ^ 2) - fun v => 3⁻¹ * (‖v - U'‖ ^ 2 * w.M v) := by
        funext v; simp only [Pi.sub_apply, hst]; ring
      rw [e1, integral_sub' k4 (k5.const_mul _), integral_const_mul, k3]
      have k6 : (∫ v, w.M v * (v 0 - U' 0) ^ 2) = dens x.g * w.α * θ' := k1
      rw [k6]; ring
    obtain ⟨jS, tS⟩ := hMf st hstm hstb hM0s
    obtain ⟨jT, tT⟩ := hMf _ (h3m U') (h3b U' hU'P) hM0t
    have jGs := (iG st _ hstm hstb).integrableOn (s := x.ball)
    have jGt := (iG _ _ (h3m U') (h3b U' hU'P)).integrableOn (s := x.ball)
    have jGu := (iG _ _ (h3m (u • e1)) (h3b (u • e1) huP)).integrableOn (s := x.ball)
    have hgG : ∀ v, x.g v = w.M v + w.G v := fun v => by unfold NearFit.G; ring
    set mS := ∫ v in x.ball, w.M v * st v with hmS
    set mT := ∫ v in x.ball, w.M v * ErrDenseAux.third U' v with hmT
    have eS : (∫ v in x.ball, w.G v * st v) = σb - mS := by
      have k : σb = mS + ∫ v in x.ball, w.G v * st v := by
        rw [hmS, ← integral_add jS.integrableOn jGs, hσb]
        unfold bulkStress
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only [hst]
        rw [hgG v]; ring
      linarith
    have eT : (∫ v in x.ball, w.G v * ErrDenseAux.third U' v) = qb - mT := by
      have k : qb = mT + ∫ v in x.ball, w.G v * ErrDenseAux.third U' v := by
        rw [hmT, ← integral_add jT.integrableOn jGt, hqb]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        simp only []
        rw [hgG v]; ring
      linarith
    -- the change of the center
    set δt := (∫ v in x.ball, w.G v * ErrDenseAux.third (u • e1) v) - ∫ v in x.ball, w.G v * ErrDenseAux.third U' v with hδt
    have hδtb : |δt| ≤ 2 * J * P * ((Real.sqrt x.e + x.A ^ 3) * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3)) := by
      have k1 := hloc.third_diff hU'P huP
      rw [hset, hset] at k1
      have k2 : ‖U' - u • e1‖ ≤ J * (Real.sqrt x.e + x.A ^ 3) := by
        have h7 := hp
        unfold NearParameters at h7
        have h8 := abs_nonneg (dens x.g * w.α - (x.R.τ x.t x.y)⁻¹)
        have h9 := abs_nonneg (bulkRadius x.g ^ 2 * w.θ - x.R.θ x.t x.y)
        linarith
      have k3 : wInt 2 (fun v => nearB w v - locMax (nearB w) v) ≤ P * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3) := by
        rw [wInt_two]
        have hGi : Integrable fun v => |w.G v| := by simpa only [pow_zero, one_mul] using near_G_ang w 0 (by norm_num)
        have i4 : IntegrableOn (fun v => ang v ^ 4 * |w.G v|) x.ball :=
          IntegrableOn.continuousOn_mul (ErrDenseAux.continuous_ang.pow 4).continuousOn hGi.integrableOn (isCompact_closedBall _ _)
        have i2 := (near_G_ang w 2 (by norm_num)).integrableOn (s := x.ball)
        have k4 : (∫ v, ang v ^ 2 * |nearB w v - locMax (nearB w) v|) = ∫ v in x.ball, ang v ^ 2 * |w.G v| := by
          rw [← integral_indicator hbm]
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          simp only [hGB]
          by_cases h : v ∈ x.ball
          · simp only [indicator_of_mem h]
          · simp only [indicator_of_notMem h, abs_zero, mul_zero]
        rw [k4]
        refine (integral_mono i2 i4 fun v => ?_).trans hd.2.2
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_ang v) (by norm_num)) (abs_nonneg _)
      calc _ ≤ 2 * ‖U' - u • e1‖ * wInt 2 (fun v => nearB w v - locMax (nearB w) v) := k1
        _ ≤ 2 * (J * (Real.sqrt x.e + x.A ^ 3)) * (P * (x.r ^ 3 * Real.sqrt x.D + x.A ^ 3)) :=
            mul_le_mul (by linarith) k3 (ErrDenseAux.wInt_nonneg _ _) (by positivity)
        _ = _ := by ring
    -- the source as a sum
    have hu0 : (u • e1 : Vec3) 0 = u := by simp [e1, stdBasis]
    have hform : ∀ v, chap v = ρb * x.a * st v + ρb * bb / (2 * θb) * ErrDenseAux.third (u • e1) v +
        ((ρb * x.a * (u ^ 2 * (2 / 3) - (U' 0 ^ 2 - ‖U'‖ ^ 2 / 3)) + ρb * (bb / θb) * (5 / 2 * θb * u)) +
          (ρb * x.a * (-(4 / 3) * u + 2 * U' 0 - 2 / 3 * U' 0) - ρb * (bb / θb) * (5 / 2 * θb)) * v 0 +
          ρb * x.a * (-(2 / 3) * U' 1) * v 1 + ρb * x.a * (-(2 / 3) * U' 2) * v 2 + 0 * ‖v‖ ^ 2) := by
      intro v
      have k1 : ‖v - U'‖ ^ 2 = ‖v‖ ^ 2 - 2 * (v 0 * U' 0 + v 1 * U' 1 + v 2 * U' 2) + ‖U'‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, PiLp.sub_apply]
        ring
      have k2 := norm_sub_e1_sq v u
      have k3 : chap v = ρb * x.a * ((v 0 - u) ^ 2 - ‖v - u • e1‖ ^ 2 / 3) +
          ρb * (bb / θb) * ((v 0 - u) * (‖v - u • e1‖ ^ 2 / 2 - 5 / 2 * θb)) := rfl
      rw [k3]
      simp only [hst]
      unfold ErrDenseAux.third
      rw [hu0, k1, k2]
      field_simp
      ring
    have hI : (∫ v in x.ball, w.G v * chap v) = ρb * x.a * (σb - mS) + ρb * bb / (2 * θb) * (qb - mT + δt) := by
      have k1 : (fun v => w.G v * chap v) = ((fun v => ρb * x.a * (w.G v * st v)) +
          fun v => ρb * bb / (2 * θb) * (w.G v * ErrDenseAux.third (u • e1) v)) +
          fun v => w.G v * ((ρb * x.a * (u ^ 2 * (2 / 3) - (U' 0 ^ 2 - ‖U'‖ ^ 2 / 3)) + ρb * (bb / θb) * (5 / 2 * θb * u)) +
          (ρb * x.a * (-(4 / 3) * u + 2 * U' 0 - 2 / 3 * U' 0) - ρb * (bb / θb) * (5 / 2 * θb)) * v 0 +
          ρb * x.a * (-(2 / 3) * U' 1) * v 1 + ρb * x.a * (-(2 / 3) * U' 2) * v 2 + 0 * ‖v‖ ^ 2) := by
        funext v
        simp only [Pi.add_apply]
        rw [hform v]; ring
      rw [k1, integral_add' ((jGs.const_mul _).add (jGu.const_mul _)) (hpm _ _ _ _ _), hpoly, add_zero,
        integral_add' (jGs.const_mul _) (jGu.const_mul _), integral_const_mul, integral_const_mul, eS]
      have k2 : (∫ v in x.ball, w.G v * ErrDenseAux.third (u • e1) v) = qb - mT + δt := by rw [hδt, eT]; ring
      rw [k2]
    -- the density
    have hdens : |dens x.g - ρb| ≤ K * Real.sqrt x.e := by
      have h1 := diff_le_wInt (S := x.R.state x.t x.y) (inv_pos.2 hτ0) hθ0 x.fin (φ := fun _ => 1) measurable_const zero_le_one one_ang
      simp only [one_mul] at h1
      have h2 : (∫ v, (x.R.state x.t x.y).gas v) = ρb := integral_maxwellian hθ0 _
      have hw2 : wInt 2 (fun v => x.g v - (x.R.state x.t x.y).gas v) ≤ K * Real.sqrt x.e := by
        rw [wInt_two]; exact x.close
      rw [h2] at h1
      exact h1.trans hw2
    have htemp : |θ' - θb| ≤ J * (Real.sqrt x.e + x.A ^ 3) := by
      have h7 := hp
      unfold NearParameters at h7
      have h8 := abs_nonneg (dens x.g * w.α - (x.R.τ x.t x.y)⁻¹)
      have h9 := norm_nonneg (bulkCenter x.g + bulkRadius x.g • w.U - x.R.u x.t x.y • e1)
      linarith
    set X := Real.sqrt x.e + x.A ^ 3 with hX
    set Y := x.r ^ 3 * Real.sqrt x.D + x.A ^ 3 with hY
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have hsX : Real.sqrt x.e ≤ X := by rw [hX]; linarith
    have hDY : Real.sqrt x.D + x.A ^ 3 ≤ Y := by
      have := le_mul_of_one_le_left hsD (one_le_pow₀ hr (n := 3))
      rw [hY]; linarith
    set ε₁ := entFlux x.g + (2 * θ')⁻¹ * qb with hε₁
    have hfluxe : x.flux = dens x.g * bb * (ε₁ - (2 * θ')⁻¹ * qb) := by
      rw [hε₁]; unfold NearSite.flux; ring
    have hquot : |ρb / θb - dens x.g / θ'| ≤ (c.m⁻¹ * K + K * (J * (c.m⁻¹ * P₀))) * X := by
      have e1 : ρb / θb - dens x.g / θ' = -(θb⁻¹ * (dens x.g - ρb)) + dens x.g * ((θ' - θb) * (θb⁻¹ * θ'⁻¹)) := by
        field_simp; ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hθ0), abs_of_pos hρ,
        abs_of_pos (mul_pos (inv_pos.2 hθ0) (inv_pos.2 hθ'0))]
      have k1 : θb⁻¹ * |dens x.g - ρb| ≤ c.m⁻¹ * (K * X) :=
        mul_le_mul hθbi (hdens.trans (mul_le_mul_of_nonneg_left hsX hk.le)) (abs_nonneg _) hcm.le
      have k2 : dens x.g * (|θ' - θb| * (θb⁻¹ * θ'⁻¹)) ≤ K * (J * X * (c.m⁻¹ * P₀)) := by
        have h1 := (inv_pos.2 hθ0).le
        have h2 := (inv_pos.2 hθ'0).le
        exact mul_le_mul hρK (mul_le_mul htemp (mul_le_mul hθbi hθ'i h2 hcm.le) (mul_nonneg h1 h2) (by positivity))
          (mul_nonneg (abs_nonneg _) (mul_nonneg h1 h2)) hk.le
      calc _ ≤ c.m⁻¹ * (K * X) + K * (J * X * (c.m⁻¹ * P₀)) := add_le_add k1 k2
        _ = _ := by ring
    have hmain : x.flux + (∫ v in x.ball, w.G v * chap v) - x.a * (dens x.g * σb) =
        -(x.a * ((dens x.g - ρb) * σb)) + -(ρb * x.a * mS) + bb * (qb * (1 / 2 * (ρb / θb - dens x.g / θ'))) +
          ρb * (bb * θb⁻¹) * (1 / 2 * (δt - mT)) + dens x.g * bb * ε₁ := by
      rw [hI, hfluxe]; field_simp; ring
    rw [hmain]
    have hXY : x.a * (X * Y) ≤ E * (x.cost + x.rem) := pr4
    have hσY : |σb| ≤ Q * Y := ls.trans (mul_le_mul_of_nonneg_left hDY hQ0.le)
    have hqY : |qb| ≤ Q * Y := lq.trans (mul_le_mul_of_nonneg_left hDY hQ0.le)
    have w1 : -(x.a * ((dens x.g - ρb) * σb)) ≤ K * Q * E * (x.cost + x.rem) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_of_nonneg ha, abs_mul]
      calc _ ≤ x.a * (K * X * (Q * Y)) := by
            refine mul_le_mul_of_nonneg_left ?_ ha
            exact mul_le_mul (hdens.trans (mul_le_mul_of_nonneg_left hsX hk.le)) hσY (abs_nonneg _) (by positivity)
        _ = K * Q * (x.a * (X * Y)) := by ring
        _ ≤ K * Q * (E * (x.cost + x.rem)) := mul_le_mul_of_nonneg_left hXY (by positivity)
        _ = _ := by ring
    have w2 : -(ρb * x.a * mS) ≤ c.m⁻¹ * mt * (x.cost + x.rem) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg hρb0.le ha)]
      calc _ ≤ c.m⁻¹ * x.a * (mt * x.A ^ 3) := mul_le_mul (mul_le_mul_of_nonneg_right hρbm ha) tS (abs_nonneg _) (by positivity)
        _ = c.m⁻¹ * mt * (x.a * x.A ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left pr2 (by positivity)
    have w3 : bb * (qb * (1 / 2 * (ρb / θb - dens x.g / θ'))) ≤
        c.C * Q * (c.m⁻¹ * K + K * (J * (c.m⁻¹ * P₀))) * E * (x.cost + x.rem) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      have k1 : |1 / 2 * (ρb / θb - dens x.g / θ')| ≤ (c.m⁻¹ * K + K * (J * (c.m⁻¹ * P₀))) * X := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have := abs_nonneg (ρb / θb - dens x.g / θ')
        linarith
      calc _ ≤ c.C * x.a * (Q * Y * ((c.m⁻¹ * K + K * (J * (c.m⁻¹ * P₀))) * X)) :=
            mul_le_mul hbbC (mul_le_mul hqY k1 (abs_nonneg _) (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        _ = c.C * Q * (c.m⁻¹ * K + K * (J * (c.m⁻¹ * P₀))) * (x.a * (X * Y)) := by ring
        _ ≤ c.C * Q * (c.m⁻¹ * K + K * (J * (c.m⁻¹ * P₀))) * (E * (x.cost + x.rem)) := mul_le_mul_of_nonneg_left hXY (by positivity)
        _ = _ := by ring
    have w4 : ρb * (bb * θb⁻¹) * (1 / 2 * (δt - mT)) ≤ c.m⁻¹ * (c.C * c.m⁻¹) * (2 * J * P * E + mt) * (x.cost + x.rem) := by
      refine (le_abs_self _).trans ?_
      have k1 : |ρb * (bb * θb⁻¹)| ≤ c.m⁻¹ * (c.C * x.a * c.m⁻¹) := by
        rw [abs_mul, abs_mul, abs_of_pos hρb0, abs_of_pos (inv_pos.2 hθ0)]
        exact mul_le_mul hρbm (mul_le_mul hbbC hθbi (inv_pos.2 hθ0).le (by positivity))
          (mul_nonneg (abs_nonneg _) (inv_pos.2 hθ0).le) hcm.le
      have k2 : |1 / 2 * (δt - mT)| ≤ 2 * J * P * (X * Y) + mt * x.A ^ 3 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 := abs_sub δt mT
        have h2 := abs_nonneg δt
        have h3 := abs_nonneg mT
        linarith
      rw [abs_mul]
      calc _ ≤ c.m⁻¹ * (c.C * x.a * c.m⁻¹) * (2 * J * P * (X * Y) + mt * x.A ^ 3) := mul_le_mul k1 k2 (abs_nonneg _) (by positivity)
        _ = c.m⁻¹ * (c.C * c.m⁻¹) * (2 * J * P * (x.a * (X * Y)) + mt * (x.a * x.A ^ 3)) := by ring
        _ ≤ c.m⁻¹ * (c.C * c.m⁻¹) * (2 * J * P * (E * (x.cost + x.rem)) + mt * (x.cost + x.rem)) := by gcongr
        _ = _ := by ring
    have w5 : dens x.g * bb * ε₁ ≤ K * c.C * Q * E * (x.cost + x.rem) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hρ]
      calc _ ≤ K * (c.C * x.a) * (Q * (x.r ^ 12 * x.D + x.A ^ 3)) :=
            mul_le_mul (mul_le_mul hρK hbbC (abs_nonneg _) hk.le) lf (abs_nonneg _) (by positivity)
        _ = K * c.C * Q * (x.a * (x.r ^ 12 * x.D + x.A ^ 3)) := by ring
        _ ≤ K * c.C * Q * (E * (x.cost + x.rem)) := mul_le_mul_of_nonneg_left pr3 (by positivity)
        _ = _ := by ring
    have e9 : Z₃ * (x.cost + x.rem) = K * Q * E * (x.cost + x.rem) + c.m⁻¹ * mt * (x.cost + x.rem) +
        c.C * Q * (c.m⁻¹ * K + K * (J * (c.m⁻¹ * P₀))) * E * (x.cost + x.rem) +
        c.m⁻¹ * (c.C * c.m⁻¹) * (2 * J * P * E + mt) * (x.cost + x.rem) + K * c.C * Q * E * (x.cost + x.rem) := by rw [hZ₃]; ring
    rw [e9]
    exact add_le_add (add_le_add (add_le_add (add_le_add w1 w2) w3) w4) w5
  have h1 := neg_abs_le (∫ v in x.ball, w.G v * ζ v)
  have h2 := le_abs_self (∫ v in x.ballᶜ, w.G v * (chap v - ζ v))
  rw [hsplit]
  have e1 : (1 + (Z₁ + Z₂ + Z₃)) * (x.cost + x.rem) = (x.cost + x.rem) + Z₁ * (x.cost + x.rem) + Z₂ * (x.cost + x.rem) +
      Z₃ * (x.cost + x.rem) := by ring
  rw [e1]
  linarith

private lemma near_quadratic (H : CitedInputs) {c : RefList} (hc : c.Good)
    {K L P J : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 1 ≤ P) (hJ : 1 ≤ J)
    (q : NearCut) :
    ∃ C ≥ (1 : ℝ), ∀ (x : NearSite c K) (w : NearFit x L),
      NearDistance w P → NearParameters w J → x.supported q →
      x.flux + x.coll q - x.a * (dens x.g * bulkStress x.r x.g w.U) ≤
        C * (x.cost + x.rem) := by
  obtain ⟨C, hC, κ, hκ, hlin⟩ := phiII_linear H hc q.h₁ q.h₄ q.hδ
  obtain ⟨B₁, hB₁, hbil⟩ := near_bilinear_error hc hK hL hP hJ q
  obtain ⟨B₂, hB₂, hsrc⟩ := near_source_error hc hK hL hP hJ hC hκ
  refine ⟨B₁ + B₂, by linarith, ?_⟩
  intro x w hd hp hs
  obtain ⟨ζ, hm, hz, hz', heq⟩ := hlin x.ε x.R x.t x.y x.adm
  have h1 := hbil x w hd hp hs
  have h2 := hsrc x w hd hp ζ hm hz hz'
  have h3 := heq w.G w.G_meas hd.1
  change 2 * (∫ v, Qbilin (x.R.gas x.t x.y) w.G v * x.φ q v) =
    ∫ v, w.G v * (chapmanSource x.R x.t x.y v - ζ v) at h3
  rw [h3] at h1
  linarith only [h1, h2]

private lemma near_pressure_error {c : RefList} (hc : c.Good)
    {K L : ℝ} (hL : 1 ≤ L) (x : NearSite c K) (w : NearFit x L) :
    x.a * (dens x.g * bulkStress x.r x.g w.U) - x.a * x.Z ≤
      L * (x.cost + x.rem) := by
  have ha := x.a_nonneg
  have hs := x.s_nonneg
  have h1 := mul_le_mul_of_nonneg_left w.pressure ha
  have h2 : x.a * x.A ^ 2 ≤ x.cost := by
    have h := x.cost_A hc
    have h' : 0 ≤ x.A ^ 2 * x.s := by positivity
    linarith only [h, h']
  have h3 := x.rem_D hc
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (show 0 ≤ L by linarith)
  linarith only [h1, h4]

private lemma near_balance (H : CitedInputs) {c : RefList} (hc : c.Good)
    {K : ℝ} (hK : 1 ≤ K) (q : NearCut) :
    ∃ T ≥ (2 : ℝ), ∃ B ≥ (1 : ℝ), ∀ x : NearSite c K,
      T ≤ x.r → x.supported q → entProd x.g ≠ ⊤ →
        x.corr q ≠ ⊤ ∧
        x.D ≤ 2 * (x.corr q).toReal + B * x.a ^ 2 ∧
        pointT x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t x.y x.g -
          x.R.θ x.t x.y * x.D ≤
            -(x.R.θ x.t x.y * (x.corr q).toReal) + B * (x.cost + x.rem) := by
  obtain ⟨T, hT, L, hL, hfit⟩ := near_fit H hc hK
  obtain ⟨P, hP, hd⟩ := near_distance hc hK hL
  obtain ⟨J, hJ, hp⟩ := near_parameters hc hK hL
  obtain ⟨C₁, hC₁, hform⟩ := near_form hc hK hL hP q
  obtain ⟨C₂, hC₂, htr⟩ := near_transport hc hK q
  obtain ⟨C₃, hC₃, hcan⟩ := near_cancel (K := K) hc q
  obtain ⟨C₄, hC₄, hquad⟩ := near_quadratic H hc hK hL hP hJ q
  let F := 2 / c.m * C₁
  have hm := hc.m_pos
  have hC₁' : 0 < C₁ := by linarith
  have hF : 0 ≤ F := by unfold F; positivity
  let B := F + L + C₁ + C₂ + C₃ + C₄
  have hB : 1 ≤ B := by unfold B; linarith
  have hFB : F ≤ B := by unfold B; linarith
  refine ⟨T, hT, B, hB, ?_⟩
  intro x hx hs hD
  obtain ⟨w⟩ := hfit x hx
  have hd' := hd x w
  have hp' := hp x w
  obtain ⟨hfinite, hprod, hsq⟩ := near_square hc hK q x hD
  obtain ⟨hf₁, hf₂⟩ := hform x w hd'
  have ht := htr x
  have hcancel := hcan x
  have hq := hquad x w hd' hp' hs
  have hpr := near_pressure_error hc hL x w
  refine ⟨hfinite, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hf₁ (show 0 ≤ 2 / c.m by positivity)
    have h2 := mul_le_mul_of_nonneg_right hFB (sq_nonneg x.a)
    unfold F at h2
    linarith only [hprod, h1, h2]
  · have heq :
        pointT x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t x.y x.g =
          -(x.a * x.Z) + x.flux - x.coll q - x.transport q - x.drift :=
      pointT_eq x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t x.y x.g
    rw [heq]
    have hcost := x.cost_nonneg hc
    have hrem := x.rem_nonneg hc
    have h0 := mul_nonneg hF (add_nonneg hcost hrem)
    have h1 := mul_nonneg (show 0 ≤ C₁ + C₂ + C₃ by linarith) hrem
    unfold B
    linarith only [hsq, hf₂, ht, hcancel, hq, hpr, h0, h1]

private lemma near_sqrt_production {D X a B : ℝ}
    (hX : 0 ≤ X) (ha : 0 ≤ a) (hB : 1 ≤ B)
    (hD : D ≤ 2 * X + B * a ^ 2) :
    Real.sqrt D ≤ 2 * Real.sqrt X + B * a := by
  have hb : 0 ≤ B := by linarith
  have hB' : B ≤ B ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hB' (sq_nonneg a)
  have h2 : 0 ≤ Real.sqrt X * (B * a) := by positivity
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [hD, h1, h2, hX, Real.sq_sqrt hX]

private lemma near_young {m B X q : ℝ} (hm : 0 < m) (hX : 0 ≤ X) :
    2 * B * q * Real.sqrt X ≤ m / 4 * X + 4 * B ^ 2 / m * q ^ 2 := by
  apply le_of_mul_le_mul_left _ hm
  have h1 : m * (4 * B ^ 2 / m * q ^ 2) = 4 * B ^ 2 * q ^ 2 := by
    field_simp
  have h2 := congrArg (fun z : ℝ => m ^ 2 * z) (Real.sq_sqrt hX)
  linarith only [sq_nonneg (m * Real.sqrt X - 4 * B * q), h1, h2]

private lemma near_absorb_real {m B D X a p q E W : ℝ}
    (hm : 0 < m) (hB : 1 ≤ B) (hX : 0 ≤ X) (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hD : D ≤ 2 * X + B * a ^ 2) (hsmall : B * p ≤ m / 8)
    (he : p * a ^ 2 + q * a ≤ E) (hw : q ^ 2 ≤ W * E) :
    B * (p * D + q * Real.sqrt D) ≤
      m / 2 * X + (B ^ 2 + 4 * B ^ 2 / m * W) * E := by
  have hb : 0 ≤ B := by linarith
  have h1 := mul_le_mul_of_nonneg_left hD (mul_nonneg hb hp)
  have h2 := mul_le_mul_of_nonneg_left
    (near_sqrt_production hX ha hB hD) (mul_nonneg hb hq)
  have h3 := mul_le_mul_of_nonneg_right hsmall hX
  have h4 := near_young (B := B) (q := q) hm hX
  have h5 := mul_le_mul_of_nonneg_left he (sq_nonneg B)
  have h6 := mul_le_mul_of_nonneg_left hw (show 0 ≤ 4 * B ^ 2 / m by positivity)
  linarith only [h1, h2, h3, h4, h5, h6]

private lemma near_radius_slope {c : RefList} (hc : c.Good) {K : ℝ} :
    ∃ P ≥ (1 : ℝ), ∀ x : NearSite c K,
      x.a * x.r ^ 12 ≤ c.C * P * Real.sqrt x.A ∧
      x.a ^ 2 * x.r ^ 12 ≤ c.C ^ 2 * P * x.A ^ (3 / 2 : ℝ) := by
  obtain ⟨P, hP, hp⟩ := radius_pow hc
  have hP0 : 0 < P := by linarith
  have hC : 0 < c.C := lt_of_lt_of_le zero_lt_one hc.one_le_C
  refine ⟨P, hP, ?_⟩
  intro x
  have hA := x.A_pos
  have hr := x.r_pos hc
  have h1 : x.r ^ 12 ≤ P * x.A ^ (-((12 : ℝ) / 400)) := by
    have h := hp x.ε ⟨x.adm.ε_pos, x.adm.ε_le⟩ x.t x.adm.t_nonneg 12 (by norm_num)
    simp only [Nat.cast_ofNat] at h
    exact h
  have h2 : x.r ^ 12 ≤ P * x.A ^ (-(1 / 2 : ℝ)) := by
    apply h1.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hA x.A_one (by norm_num)) hP0.le
  have he₁ : x.A * x.A ^ (-(1 / 2 : ℝ)) = Real.sqrt x.A := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = x.A ^ (1 : ℝ) * x.A ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hA]; norm_num
  have he₂ : x.A ^ 2 * x.A ^ (-(1 / 2 : ℝ)) = x.A ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast x.A 2, ← Real.rpow_add hA]
    norm_num
  constructor
  · calc
      _ ≤ c.C * x.A * (P * x.A ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul x.a_le h2 (by positivity) (by positivity)
      _ = c.C * P * (x.A * x.A ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [he₁]
  · calc
      _ ≤ (c.C * x.A) ^ 2 * (P * x.A ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul (pow_le_pow_left₀ x.a_nonneg x.a_le 2) h2
          (by positivity) (by positivity)
      _ = c.C ^ 2 * P * (x.A ^ 2 * x.A ^ (-(1 / 2 : ℝ))) := by ring
      _ = _ := by rw [he₂]

private lemma near_absorb {c : RefList} (hc : c.Good) {K B : ℝ} (hB : 1 ≤ B) :
    ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ x : NearSite c K,
      x.ε ≤ ε₀ → ∀ X ≥ (0 : ℝ), x.D ≤ 2 * X + B * x.a ^ 2 →
        B * x.rem ≤ c.m / 2 * X + C * x.cost := by
  obtain ⟨P, hP, hp⟩ := near_radius_slope (K := K) hc
  have hb : 0 < B := by linarith
  have hP0 : 0 < P := by linarith
  have hm := hc.m_pos
  have hC : 0 < c.C := lt_of_lt_of_le zero_lt_one hc.one_le_C
  let d := c.m / (8 * B * (c.C * P))
  have hd : 0 < d := by unfold d; positivity
  let W := c.C ^ 2 * P
  have hw : 0 ≤ W := by unfold W; positivity
  let C := B ^ 2 + 4 * B ^ 2 / c.m * W
  have hC' : 1 ≤ C := by
    have h1 : 1 ≤ B ^ 2 := one_le_pow₀ hB
    have h2 : 0 ≤ 4 * B ^ 2 / c.m * W := by positivity
    unfold C
    linarith
  refine ⟨min 1 (d ^ 2), ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩,
    C, hC', ?_⟩
  intro x hε X hX hD
  have hr := x.r_pos hc
  have ha := x.a_nonneg
  have he := x.e_nonneg
  have hA := x.A_pos
  have hAd : x.A ≤ d ^ 2 := x.A_le.trans (hε.trans (min_le_right _ _))
  have hsqrt : Real.sqrt x.A ≤ d := by
    exact (Real.sqrt_le_iff).mpr ⟨hd.le, hAd⟩
  have h1 := (hp x).1
  have h2 := (hp x).2
  have hsmall : B * (x.a * x.r ^ 12) ≤ c.m / 8 := by
    have h3 := mul_le_mul_of_nonneg_left h1 hb.le
    have h4 := mul_le_mul_of_nonneg_left hsqrt
      (show 0 ≤ B * (c.C * P) by positivity)
    have h5 : B * (c.C * P) * d = c.m / 8 := by
      unfold d
      field_simp
      <;> ring
    linarith only [h3, h4, h5]
  have hq : (x.a * x.r ^ 6 * Real.sqrt x.e) ^ 2 ≤ W * x.cost := by
    have h3 := mul_le_mul_of_nonneg_right h2 he
    have h4 := mul_le_mul_of_nonneg_left (x.cost_e hc) hw
    calc
      _ = x.a ^ 2 * x.r ^ 12 * x.e := by
        rw [mul_pow, Real.sq_sqrt he]
        ring
      _ ≤ c.C ^ 2 * P * x.A ^ (3 / 2 : ℝ) * x.e := h3
      _ = W * (x.A ^ (3 / 2 : ℝ) * x.e) := by unfold W; ring
      _ ≤ _ := h4
  exact near_absorb_real hm hB hX ha
    (show 0 ≤ x.a * x.r ^ 12 by positivity)
    (show 0 ≤ x.a * x.r ^ 6 * Real.sqrt x.e by positivity)
    hD hsmall (x.cost_sq hc) hq

private lemma near_prod_enn {D X : ℝ≥0∞} {B a : ℝ}
    (hD : D ≠ ⊤) (hX : X ≠ ⊤) (hB : 0 ≤ B)
    (h : D.toReal ≤ 2 * X.toReal + B * a ^ 2) :
    D ≤ 2 * X + ENNReal.ofReal (B * a ^ 2) := by
  have h2 : (2 : ℝ≥0∞) * X ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hX
  have h3 : (2 : ℝ≥0∞) * X + ENNReal.ofReal (B * a ^ 2) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h2, ENNReal.ofReal_ne_top⟩
  apply (ENNReal.toReal_le_toReal hD h3).mp
  rw [ENNReal.toReal_add h2 ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simpa using h

private lemma near_finish (H : CitedInputs) {c : RefList} (hc : c.Good)
    {K : ℝ} (hK : 1 ≤ K) (q : NearCut) {T : ℝ} (hT : 2 ≤ T)
    (hsupp : ∀ x : NearSite c K, T ≤ x.r → x.supported q) :
    ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ c₃ > (0 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ x : NearSite c K, x.ε ≤ ε₁ → ∀ κ rs zs bs : ℝ,
        ErrBounds x.R x.ε x.t x.y rs zs bs → NearWave κ x.R x.t x.y x.g →
        PointBound c₃ C κ x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t x.y rs zs bs x.g ∧
          entProd x.g ≤ 2 * sharpProd κ x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t x.y x.g +
            ENNReal.ofReal (C * x.a ^ 2) := by
  classical
  obtain ⟨T₁, hT₁, B, hB, hbalance⟩ := near_balance H hc hK q
  obtain ⟨ε₂, hε₂, hlarge⟩ :=
    near_radius_large hc (hT.trans (le_max_left T T₁))
  obtain ⟨ε₃, hε₃, C, hC, habs⟩ := near_absorb (K := K) hc hB
  have hm := hc.m_pos
  have hBC : 1 ≤ B + C := by linarith
  refine ⟨min ε₂ ε₃, ⟨lt_min hε₂.1 hε₃.1, (min_le_left _ _).trans hε₂.2⟩,
    c.m / 2, by positivity, B + C, hBC, ?_⟩
  intro x hε κ rs zs bs hb hn
  have hlarge' : max T T₁ ≤ x.r :=
    hlarge x.ε x.R x.t x.y x.adm (hε.trans (min_le_left _ _))
  have hs := hsupp x ((le_max_left _ _).trans hlarge')
  have hD : entProd x.g ≠ ⊤ := by
    rw [entProd_bulkScale x.fin x.mass]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top x.Db_finite
  obtain ⟨hfinite, hprod, hbal⟩ :=
    hbalance x ((le_max_right _ _).trans hlarge') hs hD
  have hsharp :
      sharpProd κ x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t x.y x.g = x.corr q := by
    rw [sharpProd, if_pos ⟨hn, x.small⟩]
    rfl
  have hX : 0 ≤ (x.corr q).toReal := ENNReal.toReal_nonneg
  have hab := habs x (hε.trans (min_le_right _ _)) _ hX hprod
  have hθ := mul_le_mul_of_nonneg_right x.adm.box_θ.1 hX
  have herr := mul_le_mul_of_nonneg_left (x.cost_le hc hb hn)
    (show 0 ≤ B + C by linarith)
  constructor
  · intro _
    rw [hsharp]
    refine ⟨hfinite, ?_⟩
    change pointT x.R q.χ₁ q.χ₄ q.δ c.b x.ε x.t x.y x.g -
        x.R.θ x.t x.y * x.D ≤
      -(c.m / 2 * (x.corr q).toReal) +
        (B + C) * (errOne c.b x.ε x.t rs zs x.e +
          errTwo κ x.R c.b x.ε x.t x.y bs x.g +
          errThree κ x.R c.b x.ε x.t x.y x.g)
    linarith only [hbal, hab, hθ, herr]
  · rw [hsharp]
    apply near_prod_enn hD hfinite (by linarith)
    have h1 := mul_le_mul_of_nonneg_right (show B ≤ B + C by linarith) (sq_nonneg x.a)
    change x.D ≤ 2 * (x.corr q).toReal + (B + C) * x.a ^ 2
    linarith only [hprod, h1]

end

/-- Case 3: little entropy production, and the gas is near the wave. Here `δ₂` has to be small, so that `φ` vanishes outside of the
ball in Lemma 7.6. -/
theorem point_near (H : CitedInputs) {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁)
    (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) :
    ∃ κ₁ ∈ Ioc (0 : ℝ) 1, ∀ κ₀ ∈ Ioc 0 κ₁, ∃ δ₃ ∈ Ioo (0 : ℝ) 1, ∀ δ₂ ∈ Ioc 0 δ₃, ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ c₃ > (0 : ℝ),
      ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ε ≤ ε₁ →
        ∀ rs zs bs : ℝ, ErrBounds R ε t y rs zs bs → ∀ g : Vec3 → ℝ, VelFin g → 0 < dens g →
          entProd (bulkScale g) ≤ ENNReal.ofReal (radR c.b ε t ^ 16)⁻¹ → NearWave κ₀ R t y g →
            PointBound c₃ C κ₀ R χ₁ χ₄ δ₂ c.b ε t y rs zs bs g ∧
              entProd g ≤ 2 * sharpProd κ₀ R χ₁ χ₄ δ₂ c.b ε t y g + ENNReal.ofReal (C * R.a t y ^ 2) := by
  obtain ⟨κ₁, hκ₁, K₁, hK₁, hbox⟩ := near_box hc
  obtain ⟨K₂, hK₂, hmom⟩ := point_moments hc
  let K := max K₁ K₂
  have hK : 1 ≤ K := hK₁.trans (le_max_left _ _)
  have hk₁ : K₁ ≤ K := le_max_left _ _
  have hk₂ : K₂ ≤ K := le_max_right _ _
  have hk₁0 : 0 < K₁ := by linarith
  have hinv : K⁻¹ ≤ K₁⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hk₁0 hk₁
  obtain ⟨δ₃, hδ₃, T, hT, hsupp⟩ := near_support hc hK
  refine ⟨κ₁, hκ₁, ?_⟩
  intro κ₀ hκ₀
  refine ⟨δ₃, hδ₃, ?_⟩
  intro δ₂ hδ₂
  let q : NearCut := ⟨χ₁, χ₄, δ₂, h₁, h₄, hδ₂.1, hδ₂.2.trans_lt hδ₃.2⟩
  obtain ⟨ε₁, hε₁, c₃, hc₃, C, hC, hfinish⟩ :=
    near_finish H hc hK q hT (hsupp q hδ₂.2)
  refine ⟨ε₁, hε₁, c₃, hc₃, C, hC, ?_⟩
  intro ε R t y hR hε rs zs bs hb g hg hρ hsmall hn
  have hn' : NearWave κ₁ R t y g := le_trans hn hκ₀.2
  obtain ⟨hd₁, hd₂, hr₁, hr₂, hu, ht₁, ht₂⟩ := hbox ε R t y hR g hg hn'
  obtain ⟨he, _, _, hclose⟩ := hmom ε R t y hR g hg
  have he1 : velEnt g (R.gas t y) ≤ 1 := le_trans hn' hκ₁.2
  have hclose' : (∫ v, ang v ^ 2 * |g v - R.gas t y v|) ≤
      K * Real.sqrt (velEnt g (R.gas t y)) :=
    (hclose he1).trans (mul_le_mul_of_nonneg_right hk₂ (Real.sqrt_nonneg _))
  let x : NearSite c K := {
    ε := ε
    R := R
    t := t
    y := y
    g := g
    adm := hR
    fin := hg
    mass := hρ
    small := hsmall
    dens_lo := hinv.trans hd₁
    dens_hi := hd₂.trans hk₁
    rad_lo := hinv.trans hr₁
    rad_hi := hr₂.trans hk₁
    center := hu.trans hk₁
    temp_lo := hinv.trans ht₁
    temp_hi := ht₂.trans hk₁
    ent0 := he
    ent1 := he1
    close := hclose'
  }
  exact hfinish x hε κ₀ rs zs bs hb hn

end GasFollowsEuler
