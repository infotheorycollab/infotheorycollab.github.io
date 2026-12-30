import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartOpen
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartCoverage
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartCardinality

/-! Exact Hausdorff dimensions for the block strata and their union. -/

open MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

theorem profileBlockStratum_exact_dimension {N r : ℕ} (blk : Fin N → Fin r)
    (hblk : Function.Surjective blk) :
    dimH (profileBlockStratum blk) = Fintype.card (ChartParameterIndex blk) := by
  let rep := Function.surjInv hblk
  have hrep := Function.rightInverse_surjInv hblk
  let s : Set (ChartParameters blk) := {θ | ChartFeasible θ}
  let u := chartStrictDomain (blk := blk)
  have hsu : u ⊆ s := fun _ hθ => chartStrictDomain_feasible hθ
  obtain ⟨hne,ho,_,_,hg,hinv,_,_⟩ := chartStrictDomain_smooth_piece rep hrep
  have hf : DifferentiableOn ℝ (chartWrite (blk := blk)) s :=
    fun _ hθ => ((chartWrite_contDiffAt hθ.regular).differentiableAt (by decide)).differentiableWithinAt
  have hgd : DifferentiableOn ℝ (chartRead (blk := blk) rep) (chartWrite '' u) :=
    fun x hx => ((hg x hx).differentiableAt (by decide)).differentiableWithinAt
  rw [profileBlockStratum_eq_chart_image hrep, chart_dimH_of_leftInvOn hf hgd ho hne hsu hinv]
  simp

theorem profileBlockStratum_dimension_formula {N r : ℕ} {blk : Fin N → Fin r}
    (hblk : Function.Surjective blk) :
    dimH (profileBlockStratum blk) = (dMonZ (chartFiberSize blk)).toNat := by
  rw [profileBlockStratum_exact_dimension _ hblk, ← chartParameterIndex_card hblk, Int.toNat_natCast]

theorem profileBlockStratum_parameter_interior {N r : ℕ} {blk : Fin N → Fin r}
    (rep : Fin r → Fin N) (hrep : Function.RightInverse rep blk) :
    let U := interior {θ : ChartParameters blk | ChartFeasible θ}
    U.Nonempty ∧ chartWrite '' U ⊆ profileBlockStratum blk ∧
    (∀ θ ∈ U, ContDiffAt ℝ ⊤ chartWrite θ) ∧
    (∀ x ∈ chartWrite '' U, ContDiffAt ℝ ⊤ (chartRead (blk := blk) rep) x) ∧
    LeftInvOn (chartRead rep) chartWrite U ∧
    Topology.IsEmbedding (fun θ : U => chartWrite (blk := blk) θ.val) ∧
    (∀ θ ∈ U, Function.Injective (fderiv ℝ chartWrite θ)) ∧
    dimH (chartWrite '' U) = dimH (profileBlockStratum blk) := by
  let U := interior {θ : ChartParameters blk | ChartFeasible θ}
  have hU (θ : ChartParameters blk) (hθ : θ ∈ U) : ChartFeasible θ := interior_subset hθ
  have hn : U.Nonempty := ⟨chartBase (1/2),
    interior_maximal (fun _ hθ => chartStrictDomain_feasible hθ) chartStrictDomain_open
      (chartBase_mem_strictDomain (by norm_num) (by norm_num))⟩
  have hw (θ : ChartParameters blk) (hθ : θ ∈ U) : ContDiffAt ℝ ⊤ chartWrite θ :=
    chartWrite_contDiffAt (hU θ hθ).regular
  have hr (x : ChartProfileCoordinate N → ℝ) (hx : x ∈ chartWrite '' U) :
      ContDiffAt ℝ ⊤ (chartRead (blk := blk) rep) x := by
    obtain ⟨θ,hθ,rfl⟩ := hx
    exact chartRead_contDiffAt rep (fun c => ((hU θ hθ).positive c.val.1 c.val.2 c.property).ne')
  have hl : LeftInvOn (chartRead rep) chartWrite U := fun θ hθ => chartRead_write rep hrep (hU θ hθ)
  have hcc : ContinuousOn chartWrite U := fun θ hθ => (hw θ hθ).continuousAt.continuousWithinAt
  have hcr : ContinuousOn (chartRead (blk := blk) rep) (chartWrite '' U) :=
    fun x hx => (hr x hx).continuousAt.continuousWithinAt
  refine ⟨hn, ?_, hw, hr, hl, chart_embedding_of_leftInvOn hcc hcr hl, ?_, ?_⟩
  · rintro _ ⟨θ,hθ,rfl⟩
    exact chartWrite_mem_stratum (hU θ hθ)
  · intro θ hθ
    exact chart_derivative_injective isOpen_interior hl hθ ((hw θ hθ).differentiableAt (by decide))
      ((hr _ (mem_image_of_mem _ hθ)).differentiableAt (by decide))
  · have hf : DifferentiableOn ℝ (chartWrite (blk := blk)) U :=
      fun θ hθ => ((hw θ hθ).differentiableAt (by decide)).differentiableWithinAt
    have hg : DifferentiableOn ℝ (chartRead (blk := blk) rep) (chartWrite '' U) :=
      fun x hx => ((hr x hx).differentiableAt (by decide)).differentiableWithinAt
    rw [chart_dimH_of_leftInvOn hf hg isOpen_interior hn Subset.rfl hl,
      profileBlockStratum_exact_dimension _ hrep.surjective]
    simp

theorem V_N_eq_iUnion_strata (N : ℕ) :
    V_N_set N = ⋃ r : Fin (N + 1), ⋃ b : {blk : Fin N → Fin r.val // Function.Surjective blk},
      profileBlockStratum b.val := by
  classical
  ext x
  constructor
  · rintro ⟨P,hA,hB,hx⟩
    let Q := Quotient (P.blockSetoid hA hB)
    letI : Fintype Q := Fintype.ofFinite Q
    let e := Fintype.equivFin Q
    let blk : Fin N → Fin (Fintype.card Q) := fun i => e (Quotient.mk _ i)
    have hsurj : Function.Surjective blk := e.surjective.comp Quotient.mk_surjective
    have hcard : Fintype.card Q ≤ N := by
      simpa using Fintype.card_le_of_surjective blk hsurj
    refine mem_iUnion_of_mem ⟨Fintype.card Q, Nat.lt_succ_of_le hcard⟩
      (mem_iUnion_of_mem ⟨blk,hsurj⟩ ⟨P,hA,hB,?_,?_⟩)
    · intro i j
      change P.blockRel i j ↔ e (Quotient.mk _ i) = e (Quotient.mk _ j)
      exact ⟨fun h => congrArg e (Quotient.sound h), fun h => Quotient.exact (e.injective h)⟩
    · funext c
      exact (hx c).symm
  · intro hx
    obtain ⟨r,hr⟩ := mem_iUnion.mp hx
    obtain ⟨b,hb⟩ := mem_iUnion.mp hr
    obtain ⟨P,hA,hB,_,hP⟩ := hb
    exact ⟨P,hA,hB,fun c => (congrFun hP c).symm⟩

theorem profileBlockStratum_disjoint {N r s : ℕ} {a : Fin N → Fin r} {b : Fin N → Fin s}
    {i j : Fin N} (h : ¬ (a i = a j ↔ b i = b j)) :
    Disjoint (profileBlockStratum a) (profileBlockStratum b) := by
  refine Set.disjoint_left.mpr fun x hxa hxb => h ?_
  have ha := (mem_profileBlockStratum_iff_polynomials a x).mp hxa
  have hb := (mem_profileBlockStratum_iff_polynomials b x).mp hxb
  constructor
  · intro hea
    by_contra hnb
    have hij : i ≠ j := fun h => hnb (congrArg b h)
    exact (hb.2.2.2.2.2.2 i j hnb).ne' (ha.2.2.2.2.2.1 i j hij hea)
  · intro heb
    by_contra hna
    have hij : i ≠ j := fun h => hna (congrArg a h)
    exact (ha.2.2.2.2.2.2 i j hna).ne' (hb.2.2.2.2.2.1 i j hij heb)

private theorem singleton_partition_fiber (N : ℕ) (i : Fin N) :
    chartFiberSize (id : Fin N → Fin N) i = 1 := by
  let e : ChartFiber (id : Fin N → Fin N) i ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨i,rfl⟩
      left_inv := fun j => Subtype.ext j.property.symm
      right_inv := fun _ => rfl }
  change Fintype.card (ChartFiber (id : Fin N → Fin N) i) = 1
  rw [Fintype.card_congr e]
  simp

private theorem one_block_fiber (N : ℕ) (m : Fin 1) :
    chartFiberSize (fun _ : Fin N => (0 : Fin 1)) m = N := by
  have hm : m = 0 := Subsingleton.elim _ _
  subst m
  let e : ChartFiber (fun _ : Fin N => (0 : Fin 1)) 0 ≃ Fin N :=
    ⟨Subtype.val, fun i => ⟨i,rfl⟩, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin N)

private theorem chart_fiber_sizes_sum {N r : ℕ} (blk : Fin N → Fin r) :
    ∑ m, chartFiberSize blk m = N := by
  change (∑ m, Fintype.card (ChartFiber blk m)) = N
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv blk), Fintype.card_fin]

private theorem chart_fiber_size_positive {N r : ℕ} {blk : Fin N → Fin r}
    (hblk : Function.Surjective blk) (m : Fin r) : 0 < chartFiberSize blk m := by
  obtain ⟨i,hi⟩ := hblk m
  exact Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩

theorem singleton_partition_dimension (N : ℕ) (hN : 0 < N) :
    dimH (profileBlockStratum (id : Fin N → Fin N)) = N^2 := by
  rw [profileBlockStratum_exact_dimension _ Function.surjective_id]
  have h := chartParameterIndex_card (blk := (id : Fin N → Fin N)) Function.surjective_id
  have hsize : chartFiberSize (id : Fin N → Fin N) = fun _ => 1 :=
    funext (singleton_partition_fiber N)
  rw [hsize, dMonZ_all_singletons N hN] at h
  have hcard : Fintype.card (ChartParameterIndex (id : Fin N → Fin N)) = N^2 := by
    exact_mod_cast h
  rw [hcard, Nat.cast_pow]

private theorem dimH_profileBlockStratum_bound_three {r : ℕ} {blk : Fin 3 → Fin r}
    (hblk : Function.Surjective blk) :
    dimH (profileBlockStratum blk) ≤ (if r = 3 then 9 else 8 : ℕ) := by
  have hr : r ≤ 3 := by simpa using Fintype.card_le_of_surjective blk hblk
  have hr0 : 0 < r := (Nat.zero_le _).trans_lt (blk 0).isLt
  have hpos := chart_fiber_size_positive hblk
  have hsum := chart_fiber_sizes_sum blk
  have hbound : dMonZ (chartFiberSize blk) ≤ ((if r = 3 then 9 else 8 : ℕ) : ℤ) := by
    interval_cases r
    · have he : chartFiberSize blk = ![3] := by
        funext i
        fin_cases i
        simpa using hsum
      rw [he, theorem5_part3_small_N_values.2.2.2.2.1]
      norm_num
    · rw [Fin.sum_univ_two] at hsum
      have h₀ := hpos 0
      have h₁ := hpos 1
      have hn : (chartFiberSize blk 0 = 2 ∧ chartFiberSize blk 1 = 1) ∨
          (chartFiberSize blk 0 = 1 ∧ chartFiberSize blk 1 = 2) := by omega
      rcases hn with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [dMonZ, Fin.sum_univ_two,ha,hb] <;> norm_num
    · rw [Fin.sum_univ_three] at hsum
      have h₀ := hpos 0
      have h₁ := hpos 1
      have h₂ := hpos 2
      have he : chartFiberSize blk = ![1,1,1] := by
        funext i
        fin_cases i <;> simp <;> omega
      rw [he, theorem5_part3_small_N_values.2.2.1]
      norm_num
  rw [profileBlockStratum_exact_dimension _ hblk]
  rw [← chartParameterIndex_card hblk] at hbound
  exact_mod_cast hbound

private theorem profileBlockStratum_subset_V_N {N r : ℕ} (blk : Fin N → Fin r) :
    profileBlockStratum blk ⊆ V_N_set N :=
  fun _ ⟨P,hA,hB,_,hx⟩ => ⟨P,hA,hB,fun c => (congrFun hx c).symm⟩

theorem theorem5_global_dimension_two :
    dimH (V_N_set 2) = 4 := by
  refine le_antisymm ?_ ?_
  · exact (dimH_mono (subset_univ _)).trans (by rw [Real.dimH_univ_pi, marginalCoord_card] <;> norm_num)
  · have hdim := dimH_mono (profileBlockStratum_subset_V_N (id : Fin 2 → Fin 2))
    rw [singleton_partition_dimension 2 (by decide)] at hdim
    norm_num at hdim ⊢
    exact hdim

theorem theorem5_global_dimension_three :
    dimH (V_N_set 3) = 9 := by
  refine le_antisymm ?_ ?_
  · rw [V_N_eq_iUnion_strata, dimH_iUnion]
    exact iSup_le fun r => by
      rw [dimH_iUnion]
      refine iSup_le fun b => (dimH_profileBlockStratum_bound_three b.property).trans ?_
      split_ifs <;> norm_num
  · have hdim := dimH_mono (profileBlockStratum_subset_V_N (id : Fin 3 → Fin 3))
    rw [singleton_partition_dimension 3 (by decide)] at hdim
    norm_num at hdim ⊢
    exact hdim

theorem theorem5_global_dimension_four_or_more {N : ℕ} (hN : 4 ≤ N) :
    dimH (V_N_set N) = ((N-2)*2^(N-1)+N+1 : ℕ) := by
  let D : ℕ := (N-2)*2^(N-1)+N+1
  have hD : (D : ℤ) = dMonZ (fun _ : Fin 1 => N) := by
    rw [dMonZ_single_block N (by omega)]
    simp [D, Nat.cast_sub (by omega : 2 ≤ N)]
  refine le_antisymm ?_ ?_
  · rw [V_N_eq_iUnion_strata, dimH_iUnion]
    refine iSup_le fun r => ?_
    rw [dimH_iUnion]
    refine iSup_le fun b => ?_
    have hr : 0 < r.val := (Nat.zero_le _).trans_lt (b.val ⟨0,by omega⟩).isLt
    have hb : dMonZ (chartFiberSize b.val) ≤ D := by
      rw [hD]
      by_cases hr1 : r.val = 1
      · obtain ⟨r, hr'⟩ := r
        dsimp only at hr1 hr
        subst r
        have he : chartFiberSize b.val = fun _ => N := by
          funext i
          fin_cases i
          simpa using chart_fiber_sizes_sum b.val
        rw [he]
      · exact (theorem5_part3_global_dim_dominance hN (by omega) _
          (chart_fiber_size_positive b.property) (chart_fiber_sizes_sum b.val)).le
    rw [profileBlockStratum_exact_dimension _ b.property]
    rw [← chartParameterIndex_card b.property] at hb
    exact_mod_cast hb
  · let b : Fin N → Fin 1 := fun _ => 0
    have hb : Function.Surjective b := fun m => ⟨⟨0,by omega⟩,Subsingleton.elim _ _⟩
    have heq : dimH (profileBlockStratum b) = D := by
      rw [profileBlockStratum_exact_dimension _ hb]
      have h := chartParameterIndex_card hb
      have hsize : chartFiberSize b = fun _ => N := funext (one_block_fiber N)
      rw [hsize, ← hD] at h
      have hcard : Fintype.card (ChartParameterIndex b) = D := by exact_mod_cast h
      rw [hcard]
    rw [← heq]
    exact dimH_mono (profileBlockStratum_subset_V_N b)

theorem theorem5_top_stratum_three {r : ℕ} {blk : Fin 3 → Fin r}
    (hblk : Function.Surjective blk) :
    dimH (profileBlockStratum blk) = dimH (V_N_set 3) ↔ r = 3 := by
  rw [theorem5_global_dimension_three]
  constructor
  · intro hdim
    by_contra hne
    have hb := dimH_profileBlockStratum_bound_three hblk
    rw [if_neg hne, hdim] at hb
    norm_num at hb
  · rintro rfl
    have hs := chart_fiber_sizes_sum blk
    rw [Fin.sum_univ_three] at hs
    have h₀ := chart_fiber_size_positive hblk 0
    have h₁ := chart_fiber_size_positive hblk 1
    have h₂ := chart_fiber_size_positive hblk 2
    have he : chartFiberSize blk = ![1,1,1] := by
      funext i
      fin_cases i <;> simp <;> omega
    rw [profileBlockStratum_dimension_formula hblk, he, theorem5_part3_small_N_values.2.2.1]
    norm_num

theorem theorem5_top_stratum_four_or_more {N r : ℕ} (hN : 4 ≤ N) {blk : Fin N → Fin r}
    (hblk : Function.Surjective blk) :
    dimH (profileBlockStratum blk) = dimH (V_N_set N) ↔ r = 1 := by
  let D : ℕ := (N-2)*2^(N-1)+N+1
  have hD : (D : ℤ) = dMonZ (fun _ : Fin 1 => N) := by
    rw [dMonZ_single_block N (by omega)]
    simp [D, Nat.cast_sub (by omega : 2 ≤ N)]
  rw [theorem5_global_dimension_four_or_more hN, profileBlockStratum_exact_dimension _ hblk]
  change ((Fintype.card (ChartParameterIndex blk) : ℕ) : ℝ≥0∞) = (D : ℝ≥0∞) ↔ r = 1
  constructor
  · intro hdim
    have hcard : Fintype.card (ChartParameterIndex blk) = D := by exact_mod_cast hdim
    by_contra hr
    have hpos : 0 < r := (Nat.zero_le _).trans_lt (blk ⟨0,by omega⟩).isLt
    have hlt := theorem5_part3_global_dim_dominance hN (by omega : 2 ≤ r) _
      (chart_fiber_size_positive hblk) (chart_fiber_sizes_sum blk)
    rw [← chartParameterIndex_card hblk, hcard, hD] at hlt
    exact (lt_irrefl _ hlt)
  · rintro rfl
    have he : chartFiberSize blk = fun _ => N := by
      funext i
      fin_cases i
      simpa using chart_fiber_sizes_sum blk
    have h := chartParameterIndex_card hblk
    rw [he, ← hD] at h
    have hcard : Fintype.card (ChartParameterIndex blk) = D := by exact_mod_cast h
    exact_mod_cast hcard

/-- Ambient Euclidean dimension minus the Hausdorff dimension above. -/
theorem theorem5_global_codimension :
    ((Fintype.card (MarginalCoord 2) : ℝ) - (dimH (V_N_set 2)).toReal = 0) ∧
    ((Fintype.card (MarginalCoord 3) : ℝ) - (dimH (V_N_set 3)).toReal = 3) ∧
    (∀ N : ℕ, 4 ≤ N →
      (Fintype.card (MarginalCoord N) : ℝ) - (dimH (V_N_set N)).toReal = (2 : ℝ)^N - N - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [marginalCoord_card, theorem5_global_dimension_two]
    norm_num
  · rw [marginalCoord_card, theorem5_global_dimension_three]
    norm_num
  · intro N hN
    rw [marginalCoord_card, theorem5_global_dimension_four_or_more hN, ENNReal.toReal_natCast]
    push_cast [Nat.cast_sub (by omega : 2 ≤ N)]
    have hpow : (2 : ℝ)^N = 2*2^(N-1) := by
      conv_lhs => rw [show N = (N-1)+1 by omega, pow_succ']
    rw [hpow]
    ring

theorem theorem5_singleton_codimension (N : ℕ) (hN : 0 < N) :
    (Fintype.card (MarginalCoord N) : ℝ) -
      (dimH (profileBlockStratum (id : Fin N → Fin N))).toReal = (N : ℝ) * (2^(N-1) - N) := by
  rw [marginalCoord_card, singleton_partition_dimension N hN, ENNReal.toReal_pow,
    ENNReal.toReal_natCast]
  push_cast
  ring

open Lean Elab Command in
run_cmd do
  for n in [``profileBlockStratum_exact_dimension, ``profileBlockStratum_dimension_formula,
      ``profileBlockStratum_parameter_interior, ``V_N_eq_iUnion_strata, ``profileBlockStratum_disjoint,
      ``theorem5_global_dimension_two, ``theorem5_global_dimension_three,
      ``theorem5_global_dimension_four_or_more, ``theorem5_top_stratum_three,
      ``theorem5_top_stratum_four_or_more, ``theorem5_global_codimension,
      ``singleton_partition_dimension, ``theorem5_singleton_codimension] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
