import WeightedBMO.RealJohnNirenberg

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace WeightedBMO

/-- Initial-weight BMO with bound B. The denominator is the weight at
the first stopping time. -/
def WeightedBMOOn {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℝ m) (v vLeft φ : Ω → ℝ → ℝ) (a T B : ℝ) :=
  0 ≤ B ∧ ∀ (S U : Ω → ℝ) (hS : IsStoppingTime ℱ S), IsStoppingTime ℱ U →
    (∀ ω, a ≤ S ω) → (∀ ω, S ω ≤ U ω) → (∀ ω, U ω ≤ T) →
    ∀ G : Set Ω, MeasurableSet[hS.measurableSpace] G →
      (∫⁻ ω in G, ENNReal.ofReal (|v ω (U ω) - vLeft ω (S ω)| / φ ω (S ω)) ∂μ) ≤
        ENNReal.ofReal B * μ G

/-- The least nonnegative uniform bound for all stopped oscillation tests. -/
noncomputable def oscillationModulus {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℝ m) (v vLeft φ : Ω → ℝ → ℝ) (s t : ℝ) :=
  sInf {c | 0 ≤ c ∧ StoppedOscillationBound μ ℱ v vLeft φ s t c}

/-- A weighted BMO bound in event form dominates the stopped oscillation test
with the running supremum of the weight in the denominator. -/
theorem stoppedBound_of_bmo {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ m} {v vLeft φ : Ω → ℝ → ℝ} {a T s t B : ℝ}
    (h : WeightedBMOOn μ ℱ v vLeft φ a T B) (ha : a ≤ s) (ht : t ≤ T)
    (hp : ∀ ω u, u ∈ Icc a T → 0 < φ ω u) (hw : ∀ ω, BddAbove (φ ω '' Icc a T)) :
    StoppedOscillationBound μ ℱ v vLeft φ s t B := by
  intro S U hS hU hs hsu hu G hG
  apply le_trans (lintegral_mono _) (h.2 S U hS hU (fun ω => ha.trans (hs ω)) hsu
    (fun ω => (hu ω).trans ht) G hG)
  intro ω
  have hl := ha.trans (hs ω)
  have hh := (hu ω).trans ht
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (abs_nonneg _)
    (hp ω _ ⟨hl,(hsu ω).trans hh⟩) (le_intervalSup ((hw ω).mono (image_mono (Icc_subset_Icc hl hh)))
      (left_mem_Icc.mpr (hsu ω))))

private theorem stoppedBound_of_modulus {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℝ m} {v vLeft φ : Ω → ℝ → ℝ} {s t B c : ℝ}
    (hB : 0 ≤ B) (hb : StoppedOscillationBound μ ℱ v vLeft φ s t B)
    (hc : oscillationModulus μ ℱ v vLeft φ s t ≤ c) : StoppedOscillationBound μ ℱ v vLeft φ s t c := by
  intro S U hS hU hs hsu hu G hG
  let I := ∫⁻ ω in G, ENNReal.ofReal (|v ω (U ω) - vLeft ω (S ω)| / intervalSup (φ ω) (S ω) (U ω)) ∂μ
  have hi : I ≤ ENNReal.ofReal B * μ G := hb S U hS hU hs hsu hu G hG
  have hfin := hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  by_cases hG0 : μ G = 0
  · simpa only [hG0,mul_zero] using hi.trans_eq (by simp [hG0] : ENNReal.ofReal B * μ G = ENNReal.ofReal c * μ G)
  have hpos := ENNReal.toReal_pos hG0 (measure_ne_top μ G)
  have hlow : I.toReal / (μ G).toReal ≤ oscillationModulus μ ℱ v vLeft φ s t := by
    unfold oscillationModulus
    apply le_csInf (s := {d | 0 ≤ d ∧ StoppedOscillationBound μ ℱ v vLeft φ s t d}) ⟨B,hB,hb⟩
    intro d hd
    have he := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ G)).ne
      (hd.2 S U hS hU hs hsu hu G hG)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.1] at he
    exact (div_le_iff₀ hpos).2 he
  have hreal := (div_le_iff₀ hpos).1 (hlow.trans hc)
  have hc0 : 0 ≤ c := (div_nonneg ENNReal.toReal_nonneg hpos.le).trans (hlow.trans hc)
  change I ≤ _
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_toReal (measure_ne_top μ G),
    ← ENNReal.ofReal_mul hc0]
  exact ENNReal.ofReal_le_ofReal hreal

/-- A real càdlàg path on a compact time interval is bounded. -/
theorem cadlag_bounded {f : ℝ → ℝ} {a T : ℝ}
    (hc : ∀ u ∈ Ico a T, ContinuousWithinAt f (Ici u) u)
    (hl : ∀ u ∈ Ioc a T, ∃ l, Tendsto f (𝓝[<] u) (𝓝 l)) :
    BddAbove ((fun u => |f u|) '' Icc a T) := by
  apply isCompact_Icc.induction_on (p := fun s => BddAbove ((fun u => |f u|) '' s))
  · simp
  · exact fun _ _ h hb => hb.mono (image_mono h)
  · intro s t hs ht
    simpa [image_union] using hs.union ht
  intro x hx
  obtain ⟨l, hleft⟩ : ∃ l : ℝ, ∀ᶠ u in 𝓝[Icc a T ∩ Iio x] x, |f u| ≤ l := by
    rcases hx.1.eq_or_lt with he | hlt
    · have heq : Icc a T ∩ Iio x = ∅ := eq_empty_iff_forall_not_mem.2 fun u h =>
        (not_lt_of_ge (he ▸ h.1.1)) h.2
      exact ⟨0,by simp [heq]⟩
    obtain ⟨l,hl⟩ := hl x ⟨hlt,hx.2⟩
    exact ⟨|l|+1, ((hl.abs.eventually (ge_mem_nhds (by linarith : |l| < |l|+1)))).filter_mono
      (nhdsWithin_mono _ inter_subset_right)⟩
  obtain ⟨d, hright⟩ : ∃ d : ℝ, ∀ᶠ u in 𝓝[Icc a T ∩ Ici x] x, |f u| ≤ d := by
    rcases hx.2.eq_or_lt with he | hlt
    · exact ⟨|f x|, mem_of_superset self_mem_nhdsWithin fun u hu => by
        have eq : u = x := le_antisymm (hu.1.2.trans he.ge) hu.2
        simp [eq]⟩
    exact ⟨|f x|+1, (((hc x ⟨hx.1,hlt⟩).tendsto.abs.eventually
      (ge_mem_nhds (by linarith : |f x| < |f x|+1)))).filter_mono (nhdsWithin_mono _ inter_subset_right)⟩
  let U := {u | |f u| ≤ max l d}
  refine ⟨U, ?_, ⟨max l d, ?_⟩⟩
  · have eq : Icc a T = (Icc a T ∩ Iio x) ∪ (Icc a T ∩ Ici x) := by
      rw [← inter_union_distrib_left,Iio_union_Ici,inter_univ]
    rw [eq,nhdsWithin_union]
    exact ⟨hleft.mono (fun _ h => h.trans (le_max_left _ _)),
      hright.mono (fun _ h => h.trans (le_max_right _ _))⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact hu

/-- The small-scale oscillation modulus in `est.jnexpwei`. -/
noncomputable def smallScaleModulus (ρ : ℝ → ℝ → ℝ) (a T : ℝ) :=
  sInf (smallScaleBounds ρ a T)

/-- Supremum of oscillations on subintervals of length at most h. -/
noncomputable def meshOscillation (ρ : ℝ → ℝ → ℝ) (a T h : ℝ) :=
  sSup {z | ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ T ∧ t-s ≤ h ∧ z = ρ s t}

/-- The infimum of local upper bounds equals the paper's right-hand mesh limit. -/
theorem tendsto_meshOscillation {ρ : ℝ → ℝ → ℝ} {a T B : ℝ} (ha : a ≤ T)
    (h0 : ∀ s t, a ≤ s → s ≤ t → t ≤ T → 0 ≤ ρ s t)
    (hB : ∀ s t, a ≤ s → s ≤ t → t ≤ T → ρ s t ≤ B) :
    Tendsto (meshOscillation ρ a T) (𝓝[>] (0 : ℝ)) (𝓝 (smallScaleModulus ρ a T)) := by
  let A (h : ℝ) : Set ℝ := {z | ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ T ∧ t-s ≤ h ∧ z = ρ s t}
  have bounded h : BddAbove (A h) := by
    refine ⟨B,?_⟩
    rintro _ ⟨s,t,hs,hst,ht,_,rfl⟩
    exact hB s t hs hst ht
  have diag h (hh : 0 ≤ h) : ρ a a ∈ A h := ⟨a,a,le_rfl,le_rfl,ha,by simpa using hh,rfl⟩
  have hb : (smallScaleBounds ρ a T).Nonempty := ⟨B,(h0 a a le_rfl le_rfl ha).trans
    (hB a a le_rfl le_rfl ha),1,zero_lt_one,fun s t hs hst ht _ => hB s t hs hst ht⟩
  apply tendsto_order.2
  constructor
  · intro d hd
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    have hm : sSup (A h) ∈ smallScaleBounds ρ a T := by
      refine ⟨(h0 a a le_rfl le_rfl ha).trans (le_csSup (bounded h) (diag h hh'.le)),h,hh',?_⟩
      intro s t hs hst ht hlen
      exact le_csSup (bounded h) ⟨s,t,hs,hst,ht,hlen,rfl⟩
    exact hd.trans_le (csInf_le ⟨0,fun d hd => hd.1⟩ hm)
  · intro d hd
    obtain ⟨c,hc,hcd⟩ := exists_lt_of_csInf_lt hb hd
    obtain ⟨_,δ,hδ,hmesh⟩ := hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with h hpos hlt
    apply lt_of_le_of_lt _ hcd
    apply csSup_le ⟨_,diag h (le_of_lt (show 0 < h from hpos))⟩
    rintro _ ⟨s,t,hs,hst,ht,hlen,rfl⟩
    exact hmesh s t hs hst ht (hlen.trans (le_of_lt (show h < δ from hlt)))

/-- The earlier moment-series estimate at rates up to `exp (-3) / κ`,
under initial-weight BMO. -/
theorem weightedBMO_exponential {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (ℱ : Filtration ℝ m) (hℱ : RightContinuousFiltration ℱ)
    (v vLeft φ : Ω → ℝ → ℝ) {a T rate B : ℝ}
    (hB : WeightedBMOOn μ ℱ v vLeft φ a T B)
    (hp : ∀ ω u, u ∈ Icc a T → 0 < φ ω u)
    (mv : ∀ u ∈ Icc a T, Measurable[ℱ u] (fun ω => v ω u))
    (mw : ∀ u ∈ Icc a T, Measurable[ℱ u] (fun ω => φ ω u))
    (cv : ∀ ω u, u ∈ Ico a T → ContinuousWithinAt (v ω) (Ici u) u)
    (cw : ∀ ω u, u ∈ Ico a T → ContinuousWithinAt (φ ω) (Ici u) u)
    (lv : ∀ ω u, u ∈ Ioc a T → Tendsto (v ω) (𝓝[<] u) (𝓝 (vLeft ω u)))
    (lw : ∀ ω u, u ∈ Ioc a T → ∃ l, Tendsto (φ ω) (𝓝[<] u) (𝓝 l))
    (hend : rate * smallScaleModulus (oscillationModulus μ ℱ v vLeft φ) a T ≤ Real.exp (-3)) :
    (⨆ r : Icc a T, eLpNorm
      (μ[fun ω => Real.exp (rate * normalizedMaximum (v ω) (φ ω) r T)|ℱ r]) ⊤ μ) < ⊤ := by
  have hv ω := cadlag_bounded (cv ω) (fun u hu => ⟨_,lv ω u hu⟩)
  have hw ω : BddAbove (φ ω '' Icc a T) := by
    obtain ⟨d,hd⟩ := cadlag_bounded (cw ω) (lw ω)
    refine ⟨d,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (le_abs_self _).trans (hd (mem_image_of_mem _ hu))
  have bound s t (ha : a ≤ s) (ht : t ≤ T) := stoppedBound_of_bmo hB (s := s) (t := t) ha ht hp hw
  apply path_exponential_of_interval_moments μ ℱ v φ (oscillationModulus μ ℱ v vLeft φ)
    hv hw hp mv mw cv cw _ _ hend
  · intro s t ha hst ht c hc hρ E hE n hn
    have sub : Icc s t ⊆ Icc a T := Icc_subset_Icc ha ht
    exact real_interval_moments μ ℱ hℱ v vLeft φ hst hc (by exact_mod_cast hn)
      (fun ω => (hv ω).mono (image_mono sub)) (fun ω => (hw ω).mono (image_mono sub))
      (fun ω u hu => hp ω u (sub hu)) (fun u hu => mv u (sub hu)) (fun u hu => mw u (sub hu))
      (fun ω u hu => cv ω u ⟨ha.trans hu.1,hu.2.trans_le ht⟩)
      (fun ω u hu => cw ω u ⟨ha.trans hu.1,hu.2.trans_le ht⟩)
      (fun ω u hu => lv ω u ⟨ha.trans_lt hu.1,hu.2.trans ht⟩)
      (stoppedBound_of_modulus hB.1 (bound s t ha ht) hρ) hE
  · refine ⟨B,hB.1,1,zero_lt_one,?_⟩
    intro s t ha _ ht _
    exact csInf_le ⟨0, fun d hd => hd.1⟩ ⟨hB.1,bound s t ha ht⟩


/-- The initial-weight bound in conditional-expectation form, with the measurability
and integrability of the stopped quantities stated explicitly. -/
theorem weightedBMOOn_iff_condExp {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : @Measure Ω m) [IsFiniteMeasure μ] (ℱ : Filtration ℝ m)
    (v vLeft φ : Ω → ℝ → ℝ) {a T B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ ω u, u ∈ Icc a T → 0 < φ ω u)
    (hdata : ∀ (S U : Ω → ℝ) (hS : IsStoppingTime ℱ S), IsStoppingTime ℱ U →
      (∀ ω, a ≤ S ω) → (∀ ω, S ω ≤ U ω) → (∀ ω, U ω ≤ T) →
      Measurable[hS.measurableSpace] (fun ω => φ ω (S ω)) ∧
      Measurable[m] (fun ω => |v ω (U ω) - vLeft ω (S ω)|) ∧
      Integrable (fun ω => |v ω (U ω) - vLeft ω (S ω)|) μ) :
    WeightedBMOOn μ ℱ v vLeft φ a T B ↔
      ∀ (S U : Ω → ℝ) (hS : IsStoppingTime ℱ S), IsStoppingTime ℱ U →
        (∀ ω, a ≤ S ω) → (∀ ω, S ω ≤ U ω) → (∀ ω, U ω ≤ T) →
        eLpNorm (fun ω =>
          (μ[fun x => |v x (U x) - vLeft x (S x)| | hS.measurableSpace]) ω / φ ω (S ω))
          ⊤ μ ≤ ENNReal.ofReal B := by
  constructor
  · intro h S U hS hU ha hSU hT
    obtain ⟨hw,hm,hi⟩ := hdata S U hS hU ha hSU hT
    exact (@weighted_condExp_iff_event_tests Ω m _ hS.measurableSpace_le μ _ _ _
      hm hi (fun _ => abs_nonneg _) hw (fun ω => hp ω _ ⟨ha ω,(hSU ω).trans (hT ω)⟩) B).2
      (h.2 S U hS hU ha hSU hT)
  · intro h
    refine ⟨hB,?_⟩
    intro S U hS hU ha hSU hT
    obtain ⟨hw,hm,hi⟩ := hdata S U hS hU ha hSU hT
    exact (@weighted_condExp_iff_event_tests Ω m _ hS.measurableSpace_le μ _ _ _
      hm hi (fun _ => abs_nonneg _) hw (fun ω => hp ω _ ⟨ha ω,(hSU ω).trans (hT ω)⟩) B).1
      (h S U hS hU ha hSU hT)

/-- `ineq.JNweighted` on a real interval, with the oscillation modulus as its
coefficient. Testing on every initial event expresses the conditional comparison. -/
theorem weightedBMO_maximal_moments {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (ℱ : Filtration ℝ m) (hℱ : RightContinuousFiltration ℱ)
    (v vLeft φ : Ω → ℝ → ℝ) {r T B p : ℝ} (hr : r ≤ T) (hp : 0 < p)
    (hB : WeightedBMOOn μ ℱ v vLeft φ r T B)
    (hφ : ∀ ω u, u ∈ Icc r T → 0 < φ ω u)
    (mv : ∀ u ∈ Icc r T, Measurable[ℱ u] (fun ω => v ω u))
    (mw : ∀ u ∈ Icc r T, Measurable[ℱ u] (fun ω => φ ω u))
    (cv : ∀ ω u, u ∈ Ico r T → ContinuousWithinAt (v ω) (Ici u) u)
    (cw : ∀ ω u, u ∈ Ico r T → ContinuousWithinAt (φ ω) (Ici u) u)
    (lv : ∀ ω u, u ∈ Ioc r T → Tendsto (v ω) (𝓝[<] u) (𝓝 (vLeft ω u)))
    (lw : ∀ ω u, u ∈ Ioc r T → ∃ l, Tendsto (φ ω) (𝓝[<] u) (𝓝 l))
    {E : Set Ω} (hE : MeasurableSet[ℱ r] E) :
    eLpNorm (fun ω => intervalSup (fun u => |v ω u - v ω r|) r T) (ENNReal.ofReal p)
        (μ.restrict E) ≤
      ENNReal.ofReal (goodLambdaConstant p * oscillationModulus μ ℱ v vLeft φ r T) *
        eLpNorm (fun ω => intervalSup (φ ω) r T) (ENNReal.ofReal p) (μ.restrict E) := by
  have hv ω := cadlag_bounded (cv ω) (fun u hu => ⟨_,lv ω u hu⟩)
  have hw ω : BddAbove (φ ω '' Icc r T) := by
    obtain ⟨d,hd⟩ := cadlag_bounded (cw ω) (lw ω)
    refine ⟨d,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (le_abs_self _).trans (hd (mem_image_of_mem _ hu))
  have bound := stoppedBound_of_bmo hB le_rfl le_rfl hφ hw
  have modulusNonneg : 0 ≤ oscillationModulus μ ℱ v vLeft φ r T :=
    le_csInf (s := {d | 0 ≤ d ∧ StoppedOscillationBound μ ℱ v vLeft φ r T d})
      ⟨B,hB.1,bound⟩ (fun _ hd => hd.1)
  exact real_weighted_maximal_moments μ ℱ hℱ v vLeft φ hr modulusNonneg hp hv hw hφ
    mv mw cv cw lv (stoppedBound_of_modulus hB.1 bound le_rfl) hE

/-- Conditional expectation form of `ineq.JNweighted` when the terminal weight has
a finite p-th moment. The estimate on initial events needs no moment assumption. -/
theorem weightedBMO_conditional_maximal_moments {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (ℱ : Filtration ℝ m) (hℱ : RightContinuousFiltration ℱ)
    (v vLeft φ : Ω → ℝ → ℝ) {r T B p : ℝ} (hr : r ≤ T) (hp : 0 < p)
    (hB : WeightedBMOOn μ ℱ v vLeft φ r T B)
    (hφ : ∀ ω u, u ∈ Icc r T → 0 < φ ω u)
    (mv : ∀ u ∈ Icc r T, Measurable[ℱ u] (fun ω => v ω u))
    (mw : ∀ u ∈ Icc r T, Measurable[ℱ u] (fun ω => φ ω u))
    (cv : ∀ ω u, u ∈ Ico r T → ContinuousWithinAt (v ω) (Ici u) u)
    (cw : ∀ ω u, u ∈ Ico r T → ContinuousWithinAt (φ ω) (Ici u) u)
    (lv : ∀ ω u, u ∈ Ioc r T → Tendsto (v ω) (𝓝[<] u) (𝓝 (vLeft ω u)))
    (lw : ∀ ω u, u ∈ Ioc r T → ∃ l, Tendsto (φ ω) (𝓝[<] u) (𝓝 l))
    (hi : Integrable (fun ω => intervalSup (φ ω) r T ^ p) μ) :
    (μ[fun ω => intervalSup (fun u => |v ω u - v ω r|) r T ^ p | ℱ r]) ≤ᵐ[μ]
      (fun ω => (goodLambdaConstant p * oscillationModulus μ ℱ v vLeft φ r T) ^ p *
        (μ[fun x => intervalSup (φ x) r T ^ p | ℱ r]) ω) := by
  let F (ω : Ω) (u : ℝ) := |v ω u - v ω r|
  let Y ω := intervalSup (F ω) r T
  let W ω := intervalSup (φ ω) r T
  let C := goodLambdaConstant p * oscillationModulus μ ℱ v vLeft φ r T
  have hw ω : BddAbove (φ ω '' Icc r T) := by
    obtain ⟨d,hd⟩ := cadlag_bounded (cw ω) (lw ω)
    refine ⟨d,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (le_abs_self _).trans (hd (mem_image_of_mem _ hu))
  have hb ω : BddAbove (F ω '' Icc r T) := by
    obtain ⟨d,hd⟩ := cadlag_bounded (cv ω) (fun u hu => ⟨_,lv ω u hu⟩)
    refine ⟨d + |v ω r|,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (abs_sub _ _).trans (add_le_add_right (hd (mem_image_of_mem _ hu)) _)
  have ym : Measurable Y := by
    apply measurable_intervalSup hr hb
    · intro u hu
      exact continuous_abs.measurable.comp (((mv u hu).mono (ℱ.le u) le_rfl).sub
        ((mv r (left_mem_Icc.mpr hr)).mono (ℱ.le r) le_rfl))
    · exact fun ω u hu => ((cv ω u hu).sub continuousWithinAt_const).abs
  have cn : 0 ≤ C := by
    apply mul_nonneg
    · unfold goodLambdaConstant
      positivity
    · exact le_csInf (s := {d | 0 ≤ d ∧ StoppedOscillationBound μ ℱ v vLeft φ r T d})
        ⟨B,hB.1,stoppedBound_of_bmo hB le_rfl le_rfl hφ hw⟩ (fun _ hd => hd.1)
  have hcomparison := @condExp_rpow_le_of_event_norms Ω m (ℱ r) (ℱ.le r) μ _ Y W ym
    (fun ω => (abs_nonneg _).trans (le_intervalSup (hb ω) (left_mem_Icc.mpr hr)))
    (fun ω => (hφ ω r (left_mem_Icc.mpr hr)).le.trans
      (le_intervalSup (hw ω) (left_mem_Icc.mpr hr))) p C hp cn hi
    (fun _ hE => weightedBMO_maximal_moments μ ℱ hℱ v vLeft φ hr hp hB hφ mv mw cv cw lv lw hE)
  exact hcomparison.trans_eq (condExp_smul (μ := μ) (C ^ p) (fun ω => W ω ^ p) (ℱ r))

/-- Uniform weighted John–Nirenberg exponential estimate at the revised
strict radius. The stopped bound uses the interval supremum in the denominator. -/
theorem weightedBMO_exponential_of_stopped_bound {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℝ m) (hℱ : RightContinuousFiltration ℱ)
    (v vLeft φ : Ω → ℝ → ℝ) {a T rate B : ℝ}
    (hB : 0 ≤ B) (hmean : StoppedOscillationBound μ ℱ v vLeft φ a T B)
    (hp : ∀ ω u, u ∈ Icc a T → 0 < φ ω u)
    (mv : ∀ u ∈ Icc a T, Measurable[ℱ u] (fun ω => v ω u))
    (mw : ∀ u ∈ Icc a T, Measurable[ℱ u] (fun ω => φ ω u))
    (cv : ∀ ω u, u ∈ Ico a T → ContinuousWithinAt (v ω) (Ici u) u)
    (cw : ∀ ω u, u ∈ Ico a T → ContinuousWithinAt (φ ω) (Ici u) u)
    (lv : ∀ ω u, u ∈ Ioc a T → Tendsto (v ω) (𝓝[<] u) (𝓝 (vLeft ω u)))
    (lw : ∀ ω u, u ∈ Ioc a T → ∃ l, Tendsto (φ ω) (𝓝[<] u) (𝓝 l))
    (hend : rate * smallScaleModulus (oscillationModulus μ ℱ v vLeft φ) a T < Real.exp (-1)) :
    (⨆ r : Icc a T, eLpNorm
      (μ[fun ω => Real.exp (rate * normalizedMaximum (v ω) (φ ω) r T)|ℱ r]) ⊤ μ) < ⊤ := by
  let ρ := oscillationModulus μ ℱ v vLeft φ
  let Z s t ω := normalizedMaximum (v ω) (φ ω) s t
  have hv ω := cadlag_bounded (cv ω) (fun u hu => ⟨_, lv ω u hu⟩)
  have hw ω : BddAbove (φ ω '' Icc a T) := by
    obtain ⟨d, hd⟩ := cadlag_bounded (cw ω) (lw ω)
    refine ⟨d, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (le_abs_self _).trans (hd (mem_image_of_mem _ hu))
  have bound s t (ha : a ≤ s) (ht : t ≤ T) :
      StoppedOscillationBound μ ℱ v vLeft φ s t B := by
    intro S U hS hU hs hsu hu E hE
    exact hmean S U hS hU (fun ω => ha.trans (hs ω)) hsu (fun ω => (hu ω).trans ht) E hE
  have hm s t (ha : a ≤ s) (hst : s ≤ t) (ht : t ≤ T) : Measurable[ℱ t] (Z s t) := by
    have sub : Icc s t ⊆ Icc a T := Icc_subset_Icc ha ht
    exact @measurable_normalizedMaximum Ω (ℱ t) v φ s t hst (fun ω => (hv ω).mono (image_mono sub))
      (fun ω => (hw ω).mono (image_mono sub)) (fun ω => hp ω s (sub (left_mem_Icc.mpr hst)))
      (fun u hu => (mv u (sub hu)).mono (ℱ.mono hu.2) le_rfl)
      (fun u hu => (mw u (sub hu)).mono (ℱ.mono hu.2) le_rfl)
      (fun ω u hu => cv ω u ⟨ha.trans hu.1, hu.2.trans_le ht⟩)
      (fun ω u hu => cw ω u ⟨ha.trans hu.1, hu.2.trans_le ht⟩)
  apply conditional_exponential_of_event_tests μ ℱ Z hm
  by_cases hrate : 0 ≤ rate
  · have hb : (smallScaleBounds ρ a T).Nonempty := by
      refine ⟨B, hB, 1, zero_lt_one, fun s t ha _ ht _ => ?_⟩
      exact csInf_le ⟨0, fun d hd => hd.1⟩ ⟨hB, bound s t ha ht⟩
    obtain ⟨c, hc, hrc, K, part⟩ := partition_of_smallScale_lt hb hrate hend
    let M := ENNReal.ofReal (jnExponentialBound (Real.exp 1 * (rate * c)))
    apply exponential_of_interval_partition μ ℱ Z (K := K) (M := M)
      (localBounded := fun s t => ρ s t ≤ c) hrate ENNReal.ofReal_lt_top hm
      (fun r _ ω => normalizedMaximum_self (v ω) (φ ω) r) _ _ part
    · intro r s t ω ha hrs hst ht
      have sub : Icc r t ⊆ Icc a T := Icc_subset_Icc ha ht
      exact normalizedMaximum_split hrs hst (hp ω r ⟨ha, hrs.trans (hst.trans ht)⟩)
        (hp ω s ⟨ha.trans hrs, hst.trans ht⟩) ((hv ω).mono (image_mono sub))
        ((hw ω).mono (image_mono sub))
    · intro s t ha hst ht hρ E hE
      have sub : Icc s t ⊆ Icc a T := Icc_subset_Icc ha ht
      have h := real_interval_exponential μ ℱ hℱ v vLeft φ hst hc.le hrc
        (fun ω => (hv ω).mono (image_mono sub)) (fun ω => (hw ω).mono (image_mono sub))
        (fun ω u hu => hp ω u (sub hu)) (fun u hu => mv u (sub hu)) (fun u hu => mw u (sub hu))
        (fun ω u hu => cv ω u ⟨ha.trans hu.1, hu.2.trans_le ht⟩)
        (fun ω u hu => cw ω u ⟨ha.trans hu.1, hu.2.trans_le ht⟩)
        (fun ω u hu => lv ω u ⟨ha.trans_lt hu.1, hu.2.trans ht⟩)
        (stoppedBound_of_modulus hB (bound s t ha ht) hρ) hE
      simpa only [M, max_eq_left hrate] using h
  · refine ⟨1, by simp, fun r hr E _ => ?_⟩
    calc
      _ ≤ ∫⁻ _ in E, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr ?_)
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hrate)
          (normalizedMaximum_nonneg hr.2 (hp ω r hr)
            ((hv ω).mono (image_mono (Icc_subset_Icc hr.1 le_rfl)))
            ((hw ω).mono (image_mono (Icc_subset_Icc hr.1 le_rfl))))
      _ = _ := by simp

end WeightedBMO
