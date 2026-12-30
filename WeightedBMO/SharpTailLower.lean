import WeightedBMO.SharpTailTwoPoint
import Mathlib.Analysis.SpecialFunctions.Stirling

open Filter Topology
open scoped ENNReal

namespace WeightedBMO

/-- The Poisson point mass from the two-point lower-bound construction. -/
noncomputable def sharpPoissonMass (a : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-(1 / a)) * (1 / a)^r / (r.factorial : ℝ)

theorem sharpPoissonMass_eq_stirling {a : ℝ} (ha : 0 < a) {r : ℕ} (hr : 0 < r) :
    sharpPoissonMass a r =
      Real.exp (-(psi ((r : ℝ) * a) / a)) /
        (Stirling.stirlingSeq r * Real.sqrt (2 * r)) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have he : -(psi ((r : ℝ) * a) / a) =
      -(1 / a) + (r : ℝ) * (1 - Real.log ((r : ℝ) * a)) := by
    unfold psi
    field_simp [ha.ne']
    ring
  have hratio : Real.exp (1 - Real.log ((r : ℝ) * a)) * ((r : ℝ) / Real.exp 1) = 1 / a := by
    rw [Real.exp_sub, Real.exp_log (mul_pos hr' ha)]
    field_simp [ha.ne', hr'.ne', (Real.exp_pos 1).ne']
    ring
  have hf : 0 < (r.factorial : ℝ) := by positivity
  have hs : 0 < Real.sqrt (2 * r : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hp : 0 < ((r : ℝ) / Real.exp 1)^r := pow_pos (div_pos hr' (Real.exp_pos _)) _
  rw [sharpPoissonMass, he, Real.exp_add, Real.exp_nat_mul, ← hratio, mul_pow, Stirling.stirlingSeq]
  field_simp [hf.ne', hs.ne', hp.ne']
  ring

/-- The unrestricted lower bound allows equality at a given cost size by
taking the limit of slightly larger cost sizes. -/
theorem twoPoint_poisson_le_PstarAll {a u : ℝ} {r : ℕ} (ha : 0 < a) (hu : 0 < u)
    (hcross : u * (1 + a) ≤ r * a) :
    ENNReal.ofReal (sharpPoissonMass a r) ≤ PstarAll.{0} u := by
  have hru : u < (r : ℝ) := by nlinarith [mul_pos hu ha]
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hA : Tendsto (fun n => a + δ n) atTop (𝓝 a) :=
    by simpa only [add_zero] using hδ.const_add a
  have hcont : ContinuousAt (fun b : ℝ => sharpPoissonMass b r) a := by
    unfold sharpPoissonMass
    fun_prop (disch := first | exact ha.ne' | positivity)
  apply le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcont.tendsto.comp hA))
  intro n
  have hd : 0 < δ n := by dsimp [δ]; positivity
  have hpos : 0 < a + δ n := add_pos ha hd
  have hh : u * (1 + (a + δ n)) < r * (a + δ n) := by
    nlinarith [mul_pos (sub_pos.mpr hru) hd]
  exact (twoPoint_poisson_le_PstarAllC hpos hu.le hh).trans (PstarAllC_le_PstarAll _ _)

private theorem rate_at_count {u a s : ℝ} (hz : u * (1 + a) / a = s) :
    Iu u a = s * Real.log (u * (1 + a)) - s + 1 / a := by
  rw [← hz]
  unfold Iu psi
  ring

/-- Rounding the optimal count at the saddle increases the exponent by at most
aᵤ²/u. This estimate uses the supporting-line bound for log. -/
theorem rounded_sharp_rate {u d : ℝ} (hu : 1 < u) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    let s := u + u / au u + d
    let a := u / (s - u)
    0 ≤ Iu u a - u * xu u ∧ Iu u a - u * xu u ≤ (au u)^2 / u := by
  let a₀ := au u
  let s₀ := u + u / a₀
  let s := s₀ + d
  let a := u / (s - u)
  let z := u * (1 + a)
  let z₀ := u * (1 + a₀)
  have hu0 : 0 < u := zero_lt_one.trans hu
  have ha₀ : 0 < a₀ := au_pos hu
  have hsu : 0 < s - u := by dsimp [s, s₀]; linarith [div_pos hu0 ha₀]
  have ha : 0 < a := div_pos hu0 hsu
  have hz : 0 < z := mul_pos hu0 (by linarith)
  have hz₀ : 0 < z₀ := mul_pos hu0 (by linarith)
  have hza : z / a = s := by
    dsimp [z, a]
    field_simp [hsu.ne', hu0.ne']
  have hz₀a : z₀ / a₀ = s₀ := by dsimp [z₀, s₀]; field_simp [ha₀.ne']; ring
  have hlog : Real.log z₀ = xu u := by
    rw [show z₀ = Real.exp (xu u) from u_mul_one_add_au hu, Real.log_exp]
  have hx : xu u - 1 + 1 / u = a₀ := by simp [a₀, au, one_div]
  have hinv : 1 / a - 1 / a₀ = d / u := by
    dsimp [a, s, s₀]
    field_simp [ha₀.ne', hu0.ne', hsu.ne']
    ring
  have hgap : Iu u a - Iu u a₀ = s * Real.log (z / z₀) + d * a₀ := by
    rw [rate_at_count hza, rate_at_count hz₀a, Real.log_div hz.ne' hz₀.ne', hlog]
    have hs : s - s₀ = d := by dsimp [s]; ring
    calc
      _ = s * (Real.log z - xu u) + (s - s₀) * (xu u - 1) + (1 / a - 1 / a₀) := by ring
      _ = _ := by rw [hs, hinv, ← hx]; ring
  have hb : 0 < 1 + d * a₀ / u := by positivity
  have hcalc : s * (z / z₀ - 1) + d * a₀ =
      (d^2 * a₀^2 / u) * (a₀ / (1 + a₀)) * (1 / (1 + d * a₀ / u)) := by
    have hs' : s = u + u / a₀ + d := rfl
    have hsu' : u / a₀ + d ≠ 0 := (add_pos_of_pos_of_nonneg (div_pos hu0 ha₀) hd).ne'
    have hadd : 0 < 1 + a₀ := by linarith
    dsimp [z, z₀, a]
    rw [hs']
    have hsub : u + u / a₀ + d - u = u / a₀ + d := by ring
    rw [hsub]
    field_simp [ha₀.ne', hu0.ne', hadd.ne', hsu', hb.ne']
    ring
  have hbound : (d^2 * a₀^2 / u) * (a₀ / (1 + a₀)) * (1 / (1 + d * a₀ / u)) ≤ a₀^2 / u := by
    have h1 : a₀ / (1 + a₀) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h2 : 1 / (1 + d * a₀ / u) ≤ 1 := (div_le_one hb).2
      (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ (a₀^2 / u) * 1 * 1 := by
        have hh : d^2 ≤ 1 := by nlinarith
        have h1' : d^2 * a₀^2 / u ≤ a₀^2 / u := by
          apply div_le_div_of_nonneg_right _ hu0.le
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (sq_nonneg a₀)
        exact mul_le_mul (mul_le_mul h1' h1 (by positivity) (by positivity)) h2
          (by positivity) (by positivity)
      _ = _ := by ring
  change 0 ≤ Iu u a - u * xu u ∧ Iu u a - u * xu u ≤ a₀^2 / u
  rw [← Iu_au hu]
  refine ⟨sub_nonneg.mpr (Iu_le_au hu ha), ?_⟩
  rw [hgap]
  calc
    _ ≤ s * (z / z₀ - 1) + d * a₀ := by
      have hs : 0 ≤ s := by dsimp [s, s₀]; positivity
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hz hz₀)) hs) _
    _ ≤ _ := hcalc.le.trans hbound

/-- The first integer at or above the optimal fractional count. -/
noncomputable def sharpRoundCount (u : ℝ) : ℕ := ⌈u + u / au u⌉₊

/-- The cost that makes the rounded count hit the threshold exactly. -/
noncomputable def sharpRoundCost (u : ℝ) : ℝ := u / ((sharpRoundCount u : ℝ) - u)

private noncomputable def sharpRoundGap (u : ℝ) : ℝ := Iu u (sharpRoundCost u) - u * xu u

private theorem sharpRoundCount_bounds {u : ℝ} (hu : 1 < u) :
    u + u / au u ≤ (sharpRoundCount u : ℝ) ∧
      (sharpRoundCount u : ℝ) < u + u / au u + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by have := au_pos hu; positivity)⟩

private theorem sharpRoundCount_gt {u : ℝ} (hu : 1 < u) : u < (sharpRoundCount u : ℝ) :=
  (lt_add_of_pos_right u (div_pos (zero_lt_one.trans hu) (au_pos hu))).trans_le
    (sharpRoundCount_bounds hu).1

private theorem sharpRoundCost_pos {u : ℝ} (hu : 1 < u) : 0 < sharpRoundCost u :=
  div_pos (zero_lt_one.trans hu) (sub_pos.mpr (sharpRoundCount_gt hu))

private theorem sharpRoundGap_bounds {u : ℝ} (hu : 1 < u) :
    0 ≤ sharpRoundGap u ∧ sharpRoundGap u ≤ (au u)^2 / u := by
  let d := (sharpRoundCount u : ℝ) - (u + u / au u)
  have h := rounded_sharp_rate (d := d) hu (sub_nonneg.mpr (sharpRoundCount_bounds hu).1)
    (by dsimp [d]; linarith [(sharpRoundCount_bounds hu).2])
  have heq : u + u / au u + d = (sharpRoundCount u : ℝ) := by dsimp [d]; ring
  dsimp only at h
  change 0 ≤ Iu u (u / (u + u / au u + d - u)) - u * xu u ∧
    Iu u (u / (u + u / au u + d - u)) - u * xu u ≤ (au u)^2 / u at h
  rwa [heq] at h

private theorem xu_tendsto_atTop : Tendsto xu atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_atTop.1 Real.tendsto_log_atTop) b, eventually_gt_atTop (1 : ℝ)] with u hb hu
  exact hb.trans (log_lt_xu hu).le

private theorem au_tendsto_atTop : Tendsto au atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [(tendsto_atTop.1 xu_tendsto_atTop) (b + 1), eventually_gt_atTop (1 : ℝ)] with u hb hu
  have h0 : 0 ≤ u⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hu).le
  unfold au
  linarith

private theorem sharpRoundCount_tendsto_atTop : Tendsto sharpRoundCount atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b : ℝ), eventually_gt_atTop (1 : ℝ)] with u hb hu
  exact_mod_cast hb.trans (sharpRoundCount_gt hu).le

private theorem sharpRoundCount_ratio_tendsto_one :
    Tendsto (fun u => (sharpRoundCount u : ℝ) / u) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun u : ℝ => 1 / au u) atTop (𝓝 0) := au_tendsto_atTop.const_div_atTop 1
  have h₂ : Tendsto (fun u : ℝ => 1 / u) atTop (𝓝 0) := tendsto_id.const_div_atTop 1
  have hup : Tendsto (fun u : ℝ => 1 + 1 / au u + 1 / u) atTop (𝓝 1) := by
    simpa only [add_zero] using (h₁.const_add 1).add h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    exact (le_div_iff₀ (zero_lt_one.trans hu)).mpr (by simpa using (sharpRoundCount_gt hu).le)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    have hu0 := zero_lt_one.trans hu
    apply (div_le_iff₀ hu0).mpr
    calc
      _ ≤ u + u / au u + 1 := (sharpRoundCount_bounds hu).2.le
      _ = (1 + 1 / au u + 1 / u) * u := by field_simp [hu0.ne', (au_pos hu).ne']; ring

private theorem sharpRoundGap_tendsto_zero : Tendsto sharpRoundGap atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (xu_tendsto_atTop.const_div_atTop 48)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu using (sharpRoundGap_bounds hu).1
  · filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_atTop.1 xu_tendsto_atTop) 1]
      with u hu hx
    have hu0 := zero_lt_one.trans hu
    have hx0 := xu_pos hu
    have hxu : 1 ≤ u * xu u := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hx)]
    have hpow := Real.pow_div_factorial_le_exp (xu u) hx0.le 4
    rw [exp_xu hu] at hpow
    norm_num at hpow
    have h4 : xu u ^ 4 ≤ 48 * (u * xu u) := by linarith
    have h3 : xu u ^ 3 ≤ 48 * u := by
      apply le_of_not_gt
      intro hbad
      have hh := mul_lt_mul_of_pos_right hbad hx0
      nlinarith
    have hau : au u ≤ xu u := by
      unfold au
      have hi : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu.le
      linarith
    calc
      sharpRoundGap u ≤ (au u)^2 / u := (sharpRoundGap_bounds hu).2
      _ ≤ (xu u)^2 / u := by
        apply div_le_div_of_nonneg_right _ hu0.le
        gcongr
        exact (au_pos hu).le
      _ ≤ 48 / xu u := (div_le_div_iff₀ hu0 hx0).mpr (by convert h3 using 1)

/-- The unrestricted sharp lower asymptotic in multiplicative form. -/
theorem sharpTail_unbounded_lower_asymptotic :
    ∃ L : ℝ → ℝ, Tendsto L atTop (𝓝 1) ∧ ∀ u > 1,
      ENNReal.ofReal (L u * (Real.exp (-(u * xu u)) / Real.sqrt (2 * Real.pi * u))) ≤
        PstarAll.{0} u := by
  let L u := Real.sqrt (Real.pi / ((sharpRoundCount u : ℝ) / u)) /
    Stirling.stirlingSeq (sharpRoundCount u) * Real.exp (-sharpRoundGap u)
  refine ⟨L, ?_, ?_⟩
  · have hπ : Tendsto (fun u => Real.pi / ((sharpRoundCount u : ℝ) / u)) atTop
        (𝓝 (Real.pi / 1)) := tendsto_const_nhds.div sharpRoundCount_ratio_tendsto_one one_ne_zero
    have hnum := Real.continuous_sqrt.continuousAt.tendsto.comp hπ
    have hden := Stirling.tendsto_stirlingSeq_sqrt_pi.comp sharpRoundCount_tendsto_atTop
    have hpos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hrat := hnum.div hden hpos.ne'
    have hgap := Real.continuous_exp.continuousAt.tendsto.comp sharpRoundGap_tendsto_zero.neg
    simpa only [L, div_one, div_self hpos.ne', neg_zero, Real.exp_zero, one_mul] using hrat.mul hgap
  · intro u hu
    let r := sharpRoundCount u
    let a := sharpRoundCost u
    have hu0 := zero_lt_one.trans hu
    have hr' : 0 < (r : ℝ) := hu0.trans (sharpRoundCount_gt hu)
    have hr : 0 < r := by exact_mod_cast hr'
    have ha : 0 < a := sharpRoundCost_pos hu
    have hd : 0 < (r : ℝ) - u := sub_pos.mpr (sharpRoundCount_gt hu)
    have he : u * (1 + a) = (r : ℝ) * a := by
      dsimp [a, sharpRoundCost, r]
      field_simp [hd.ne']
      ring
    have hlow := twoPoint_poisson_le_PstarAll ha hu0 he.le
    rw [sharpPoissonMass_eq_stirling ha hr, ← he] at hlow
    change ENNReal.ofReal (Real.exp (-Iu u a) /
      (Stirling.stirlingSeq r * Real.sqrt (2 * r))) ≤ PstarAll u at hlow
    convert hlow using 2
    have he' : Real.exp (-sharpRoundGap u) * Real.exp (-(u * xu u)) = Real.exp (-Iu u a) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [sharpRoundGap, a]
      ring
    have hs : Real.sqrt (Real.pi / ((r : ℝ) / u)) =
        Real.sqrt (2 * Real.pi * u) / Real.sqrt (2 * r) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [hu0.ne', hr'.ne']
      ring
    dsimp only [L]
    rw [← show r = sharpRoundCount u from rfl, hs, ← he']
    have hcancel (x y z g l : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
        x / y / z * g * (l / x) = (g * l) / (z * y) := by
      field_simp
      ring
    have hst := Stirling.stirlingSeq'_pos (r - 1)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hr)] at hst
    exact hcancel _ _ _ _ _ (Real.sqrt_pos.mpr (by positivity)).ne'
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (r : ℝ))).ne' hst.ne'

private theorem psi_sub_le_sub_mul_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    psi y - psi x ≤ (y - x) * Real.log y := by
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne', show x * (y / x - 1) = y - x by field_simp [hx.ne']] at hh
  unfold psi
  nlinarith

/-- A polynomial-loss lower bound for the extremal tail with fixed cost cap. -/
theorem sharpTail_bounded_polynomial_lower {c : ℝ} (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∀ u ≥ 1, ENNReal.ofReal (Real.exp (-Iu u c) / (C * u^2)) ≤ PstarAllC.{0} c u := by
  let Q := 2 + 1 / c
  let B := Stirling.stirlingSeq 1 * Real.sqrt (2 * Q)
  let C := (1 + 2 * c) * B
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hB : 0 < B := mul_pos (Stirling.stirlingSeq'_pos 0) (Real.sqrt_pos.mpr (by positivity))
  have hC : 0 < C := mul_pos (by positivity) hB
  refine ⟨C, hC, fun u hu => ?_⟩
  let x := u * (1 + c)
  let r := ⌊x / c⌋₊ + 1
  let y := (r : ℝ) * c
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hx1 : 1 ≤ x := by dsimp [x]; nlinarith [mul_pos hu0 hc]
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hr : 0 < r := Nat.succ_pos _
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  have hxy : x < y := (div_lt_iff₀ hc).mp (by simpa only [r, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (x / c))
  have hy : 0 < y := hx.trans hxy
  have hry : (r : ℝ) ≤ x / c + 1 := by
    exact_mod_cast add_le_add_right (Nat.floor_le (by positivity : 0 ≤ x / c)) (1 : ℝ)
  have hyc : y - x ≤ c := by
    have hh := mul_le_mul_of_nonneg_right hry hc.le
    rw [add_mul, div_mul_cancel₀ _ hc.ne', one_mul] at hh
    change (r : ℝ) * c - x ≤ c
    linarith
  have hyu : y ≤ (1 + 2 * c) * u := by
    dsimp [x] at hyc
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) hc.le]
  have hrQ : (r : ℝ) ≤ Q * u := by
    dsimp [x, Q] at *
    have hx' : u * (1 + c) / c = u / c + u := by field_simp [hc.ne']; ring
    rw [hx'] at hry
    linarith [show (2 + 1 / c) * u = 2 * u + u / c by ring]
  have hSpos : 0 < Stirling.stirlingSeq r := by
    have hh := Stirling.stirlingSeq'_pos (r - 1)
    rwa [Nat.sub_add_cancel (Nat.succ_le_of_lt hr)] at hh
  have hS : Stirling.stirlingSeq r ≤ Stirling.stirlingSeq 1 := by
    have hh := Stirling.stirlingSeq'_antitone (Nat.zero_le (r - 1))
    simpa only [Function.comp_apply, Nat.sub_add_cancel (Nat.succ_le_of_lt hr)] using hh
  have hroot : Real.sqrt (2 * (r : ℝ)) ≤ Real.sqrt (2 * Q) * u := by
    rw [← Real.sqrt_sq hu0.le, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Q)]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (mul_nonneg hQ.le hu0.le) (sub_nonneg.mpr hu)]
  have hdenom : Stirling.stirlingSeq r * Real.sqrt (2 * r) ≤ B * u := by
    dsimp [B]
    rw [mul_assoc]
    exact mul_le_mul hS hroot (Real.sqrt_nonneg _) (Stirling.stirlingSeq'_pos 0).le
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg (hx1.trans hxy.le)
  have hψ : psi y / c ≤ Iu u c + Real.log y := by
    have hh := psi_sub_le_sub_mul_log hx hy
    have hh' := mul_le_mul_of_nonneg_right hyc hlogy
    unfold Iu
    change _ ≤ psi x / c + _
    calc
      _ ≤ (psi x + c * Real.log y) / c := div_le_div_of_nonneg_right
        (by linarith [hh.trans hh']) hc.le
      _ = _ := by field_simp [hc.ne']; ring
  have hpoint := twoPoint_poisson_le_PstarAllC hc hu0.le hxy
  change ENNReal.ofReal (sharpPoissonMass c r) ≤ _ at hpoint
  rw [sharpPoissonMass_eq_stirling hc hr] at hpoint
  apply le_trans _ hpoint
  apply ENNReal.ofReal_le_ofReal
  have hyden : y * (Stirling.stirlingSeq r * Real.sqrt (2 * r)) ≤ C * u^2 := by
    calc
      _ ≤ ((1 + 2 * c) * u) * (B * u) :=
        mul_le_mul hyu hdenom (by positivity) (by positivity)
      _ = _ := by dsimp [C]; ring
  calc
    _ ≤ Real.exp (-Iu u c) / (y * (Stirling.stirlingSeq r * Real.sqrt (2 * r))) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hyden
    _ = (Real.exp (-Iu u c) / y) / (Stirling.stirlingSeq r * Real.sqrt (2 * r)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← Real.exp_log hy, ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith)

/-- The bounded-cap part of the sharp-tail theorem, with an explicit eventual
logarithmic error bound. -/
theorem sharpTail_bounded_log_asymptotic {c : ℝ} (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ᶠ u in atTop,
      0 ≤ -Real.log ((PstarAllC.{0} c u).toReal) - Iu u c ∧
      -Real.log ((PstarAllC.{0} c u).toReal) - Iu u c ≤ K * Real.log u := by
  obtain ⟨C, hC, hlow⟩ := sharpTail_bounded_polynomial_lower hc
  refine ⟨2 + |Real.log C|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1), (tendsto_atTop.1 au_tendsto_atTop) c]
      with u hu huc
  have hu1 : 1 < u := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hu
  have hu0 := zero_lt_one.trans hu1
  have hlog : 1 ≤ Real.log u := by
    simpa using Real.log_le_log (Real.exp_pos 1) hu
  have hupper := PstarAllC_le_exp.{0} hu1 hc
  rw [min_eq_left huc] at hupper
  have hfin : PstarAllC.{0} c u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hl := ENNReal.toReal_mono hfin (hlow u hu1.le)
  have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
  have hp : 0 < Real.exp (-Iu u c) / (C * u^2) := by positivity
  rw [ENNReal.toReal_ofReal hp.le] at hl
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hU
  have hLl := Real.log_le_log hp hl
  have hUl := Real.log_le_log (hp.trans_le hl) hU
  rw [Real.log_div (Real.exp_pos _).ne' (by positivity),
    Real.log_mul hC.ne' (pow_ne_zero _ hu0.ne'), Real.log_pow, Real.log_exp] at hLl
  rw [Real.log_exp] at hUl
  have hh := mul_le_mul_of_nonneg_left hlog (abs_nonneg (Real.log C))
  constructor
  · linarith
  · norm_num at hLl
    have hlogC : Real.log C ≤ |Real.log C| * Real.log u :=
      (le_abs_self (Real.log C)).trans (by simpa only [mul_one] using hh)
    nlinarith

end WeightedBMO
