module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Incidence
public import Mathlib.Data.Finset.Interval

@[expose] public section
noncomputable section

/-! Matching cuts. The two sums bounding the stabilizer count overlap
precisely on the reversed cut. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Incidence
open Module Finset Semisim

variable {P : Type} [Fintype P] [DecidableEq P] [PartialOrder P]

open scoped Classical in
def up (i : P) := #{j | i ≤ j}

def Expanding (P : Type) [Fintype P] [PartialOrder P] (a : ℝ) :=
  1 < a ∧ ∀ i j : P, i < j → a * down i ≤ (down j : ℝ) ∧ a * up j ≤ (up i : ℝ)

def Upset (U : Finset P) := ∀ i ∈ U, ∀ j : P, i ≤ j → j ∈ U

omit [DecidableEq P] [PartialOrder P] in
theorem count_by_row (r : P → P → Prop) [DecidableRel r] :
    count r = ∑ i, #{j | r i j} := by
  classical
  unfold count
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  by_cases h : r i j <;> simp [h]

omit [DecidableEq P] [PartialOrder P] in
theorem count_by_col (r : P → P → Prop) [DecidableRel r] :
    count r = ∑ j, #{i | r i j} := by
  classical
  rw [count_by_row]
  simp only [Finset.card_filter]
  rw [sum_comm]

omit [DecidableEq P] in
theorem counts :
    count ((· ≤ ·) : P → P → Prop) = ∑ i : P, down i ∧
    count ((· ≤ ·) : P → P → Prop) = ∑ i : P, up i := by
  classical
  exact ⟨count_by_col _,count_by_row _⟩

theorem split_count (U : Finset P) :
    count (retained U) ≤ (∑ j ∈ Uᶜ, down j) + ∑ i ∈ U, up i ∧
    (count (retained U) = (∑ j ∈ Uᶜ, down j) + ∑ i ∈ U, up i ↔ Upset U) := by
  classical
  let A : Finset (P × P) := {z : P × P | z.1 ≤ z.2 ∧ z.2 ∈ Uᶜ}
  let B : Finset (P × P) := {z : P × P | z.1 ≤ z.2 ∧ z.1 ∈ U}
  have ha : A.card = ∑ j ∈ Uᶜ, down j := by
    have hh : A.card = count (fun i j => i ≤ j ∧ j ∈ Uᶜ) := by
      unfold count; congr 1; ext z; simp [A]
    rw [hh,count_by_col]
    conv_rhs => rw [← show univ.filter (· ∈ Uᶜ) = Uᶜ by ext; simp, sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : j ∈ Uᶜ <;> simp [h,down]
  have hb : B.card = ∑ i ∈ U, up i := by
    have hh : B.card = count (fun i j => i ≤ j ∧ i ∈ U) := by
      unfold count; congr 1; ext z; simp [B]
    rw [hh,count_by_row]
    conv_rhs => rw [← show univ.filter (· ∈ U) = U by ext; simp, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ U <;> simp [h,up]
  have he : count (retained U) = (A ∪ B).card := by
    unfold count
    congr 1
    ext z
    rw [mem_filter]; simp [A,B,retained]
    tauto
  rw [he,← ha,← hb]
  refine ⟨card_union_le _ _,?_⟩
  rw [card_union_eq_card_add_card]
  constructor
  · intro hd i hi j hij
    by_contra hj
    exact (Finset.disjoint_left.mp hd) (a := (i,j))
      (mem_filter.mpr ⟨mem_univ _,hij,mem_compl.mpr hj⟩)
      (mem_filter.mpr ⟨mem_univ _,hij,hi⟩)
  · intro hu
    apply disjoint_left.mpr
    intro z ha' hb'
    exact mem_compl.mp (mem_filter.mp ha').2.2 (hu _ (mem_filter.mp hb').2.2 _ (mem_filter.mp ha').2.1)


omit [PartialOrder P] in
theorem degree_sum (U : Finset P) (d : P → ℕ) :
    (∑ i ∈ Uᶜ, (d i : ℝ)) + ∑ i ∈ U, (d i : ℝ) = (↑(∑ i, d i) : ℝ) := by
  rw [sum_compl_add_sum,Nat.cast_sum]

theorem matched_bound (U : Finset P) (f : U ≃ ↥(Uᶜ)) (hf : ∀ i, (f i).val < i.val)
    {a : ℝ} (ha : Expanding P a) :
    (a+1)*count (retained U) ≤ 2 * (count ((· ≤ ·) : P → P → Prop) : ℝ) ∧
    ((a+1)*count (retained U) = 2 * (count ((· ≤ ·) : P → P → Prop) : ℝ) ↔
      Upset U ∧ (∀ i, a * down (f i).val = (down i.val : ℝ)) ∧
      (∀ i, a * up i.val = (up (f i).val : ℝ))) := by
  classical
  let d := fun i : U => (down (f i).val : ℝ)
  let e := fun i : U => (up (f i).val : ℝ)
  let D := fun i : U => (down i.val : ℝ)
  let E := fun i : U => (up i.val : ℝ)
  have hd (i : U) (_ : i ∈ univ) : a*d i ≤ D i := (ha.2 _ _ (hf i)).1
  have he (i : U) (_ : i ∈ univ) : a*E i ≤ e i := (ha.2 _ _ (hf i)).2
  have eq (w : P → ℕ) : (∑ j ∈ Uᶜ, (w j : ℝ)) = ∑ i : U, (w (f i).val : ℝ) := by
    rw [sum_subtype Uᶜ (p := (· ∈ Uᶜ)) (fun _ => Iff.rfl)]
    exact (Equiv.sum_comp f (fun j => (w j.val : ℝ))).symm
  have eq' (w : P → ℕ) : (∑ j ∈ U, (w j : ℝ)) = ∑ i : U, (w i.val : ℝ) :=
    sum_subtype U (p := (· ∈ U)) (fun _ => Iff.rfl) _
  let N := (count ((· ≤ ·) : P → P → Prop) : ℝ)
  have h1 : (∑ i, d i) + ∑ i, D i = N := by
    exact (congrArg₂ (· + ·) (eq down).symm (eq' down).symm).trans
      ((degree_sum U down).trans (congrArg Nat.cast counts.1.symm))
  have h2 : (∑ i, e i) + ∑ i, E i = N := by
    exact (congrArg₂ (· + ·) (eq up).symm (eq' up).symm).trans
      ((degree_sum U up).trans (congrArg Nat.cast counts.2.symm))
  have h3 : (count (retained U) : ℝ) ≤ (∑ i, d i) + ∑ i, E i := by
    rw [← show (∑ j ∈ Uᶜ, (down j : ℝ)) = ∑ i, d i from eq down,
      ← show (∑ j ∈ U, (up j : ℝ)) = ∑ i, E i from eq' up]
    exact_mod_cast (split_count U).1
  have h4 : ((count (retained U) : ℝ) = (∑ i, d i) + ∑ i, E i) ↔ Upset U := by
    rw [← show (∑ j ∈ Uᶜ, (down j : ℝ)) = ∑ i, d i from eq down,
      ← show (∑ j ∈ U, (up j : ℝ)) = ∑ i, E i from eq' up]
    exact_mod_cast (split_count U).2
  have h5 := sum_le_sum hd
  have h6 := sum_le_sum he
  rw [← mul_sum] at h5 h6
  have hp : 0 < a+1 := by linarith [ha.1]
  have h7 := mul_le_mul_of_nonneg_left h3 hp.le
  change _ ≤ 2 * N ∧ (_ = 2 * N ↔ _)
  refine ⟨by linarith only [h1,h2,h5,h6,h7],?_⟩
  rw [← h4]
  constructor
  · intro h
    refine ⟨le_antisymm h3 (le_of_not_gt fun ht => ?_),?_,?_⟩
    · linarith only [h,h1,h2,h5,h6,mul_lt_mul_of_pos_left ht hp]
    · intro i
      apply (sum_eq_sum_iff_of_le hd).mp _ i (mem_univ i)
      rw [← mul_sum]
      linarith only [h,h1,h2,h5,h6,h7]
    · intro i
      apply (sum_eq_sum_iff_of_le he).mp _ i (mem_univ i)
      rw [← mul_sum]
      linarith only [h,h1,h2,h5,h6,h7]
  · rintro ⟨h,h',h''⟩
    have p := (sum_eq_sum_iff_of_le hd).mpr fun i _ => h' i
    have q := (sum_eq_sum_iff_of_le he).mpr fun i _ => h'' i
    rw [← mul_sum] at p q
    rw [h]
    linarith only [h1,h2,p,q]

variable {F : Type} [Field F]

theorem expanding_bound (H : Submodule F (P → F)) (A : (alg F P)ˣ)
    (h : IsCompl H (H.map (act A).toLinearMap))
    (hs : ss F (cut F H) = Fintype.card P) {a : ℝ} (ha : Expanding P a) :
    (a+1)*finrank F (cut F H) ≤ 2 * (finrank F (alg F P) : ℝ) := by
  obtain ⟨u,_,hu⟩ := straighten H hs
  rw [← hu] at h ⊢
  obtain ⟨f,hf⟩ := conjugate_matching _ _ _ h
  rw [conjugate_rank,cut_dim,alg_dim]
  exact (matched_bound _ f hf ha).1

section Cube
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq P] in
theorem down_count (i : P) [DecidablePred (· ≤ i)] : down i = #{j | j ≤ i} := by
  unfold down; congr 1; ext j; simp

omit [DecidableEq P] in
theorem up_count (i : P) [DecidablePred (i ≤ ·)] : up i = #{j | i ≤ j} := by
  unfold up; congr 1; ext j; simp

theorem cube_down (i : Finset I) : down i = 2 ^ i.card := by
  rw [← card_Iic_finset]
  rw [down_count]
  congr 1
  ext x
  exact ⟨fun h => mem_Iic.mpr (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,mem_Iic.mp h⟩⟩

theorem cube_up (i : Finset I) : up i = 2 ^ (Fintype.card I - i.card) := by
  rw [← card_univ,← card_Icc_finset (subset_univ i)]
  rw [up_count]
  congr 1
  ext x
  exact ⟨fun h => mem_Icc.mpr ⟨(mem_filter.mp h).2,subset_univ _⟩,fun h =>
    mem_filter.mpr ⟨mem_univ _,(mem_Icc.mp h).1⟩⟩

theorem cube_expands : Expanding (Finset I) 2 := by
  refine ⟨by norm_num,fun i j hij => ?_⟩
  rw [cube_down,cube_down,cube_up,cube_up]
  have hh := card_lt_card (show i ⊂ j from hij)
  have hk := card_le_univ j
  push_cast
  rw [← pow_succ',← pow_succ']
  exact ⟨pow_le_pow_right₀ (by norm_num) hh,pow_le_pow_right₀ (by norm_num) (by omega)⟩

def dictator (i : I) : Finset (Finset I) := {s | i ∈ s}

def eraseEquiv (i : I) : ↥(dictator i) ≃ ↥((dictator i)ᶜ) where
  toFun s := ⟨s.val.erase i,by simp [dictator]⟩
  invFun t := ⟨insert i t.val,by simp [dictator]⟩
  left_inv s := Subtype.ext (insert_erase (by simpa [dictator] using s.property))
  right_inv t := Subtype.ext (erase_insert (by simpa [dictator] using t.property))

theorem erase_lt (i : I) (s : dictator i) : (eraseEquiv i s).val < s.val :=
  erase_ssubset (by simpa [dictator] using s.property)

theorem dictator_exact (i : I) :
    (2+1:ℝ)*count (retained (dictator i)) = 2 * (count ((· ≤ ·) : Finset I → Finset I → Prop) : ℝ) := by
  apply (matched_bound _ (eraseEquiv i) (erase_lt i) cube_expands).2.mpr
  have he (s : dictator i) : (eraseEquiv i s).val.card + 1 = s.val.card :=
    card_erase_add_one (by simpa [dictator] using s.property)
  refine ⟨?_,fun s => ?_,fun s => ?_⟩
  · intro x hx y hy
    simp [dictator] at hx ⊢
    exact hy hx
  · rw [cube_down,cube_down]
    push_cast
    rw [← pow_succ',he]
  · rw [cube_up,cube_up]
    push_cast
    rw [← pow_succ',show Fintype.card I - s.val.card + 1 =
        Fintype.card I - (eraseEquiv i s).val.card by have := he s; have := card_le_univ s.val; omega]

theorem cube_only (U : Finset (Finset I)) (f : U ≃ ↥(Uᶜ))
    (hf : ∀ i, (f i).val < i.val)
    (he : (2+1:ℝ)*count (retained U) = 2 * (count ((· ≤ ·) : Finset I → Finset I → Prop) : ℝ)) :
    ∃ i, U = dictator i := by
  obtain ⟨hu,hd,_⟩ := (matched_bound U f hf cube_expands).2.mp he
  have h0 : (∅ : Finset I) ∈ Uᶜ := mem_compl.mpr fun h =>
    (hf ⟨∅,h⟩).not_ge (empty_subset _)
  obtain ⟨s,hs⟩ := f.surjective ⟨∅,h0⟩
  have hh := hd s
  rw [hs,cube_down,cube_down] at hh
  have hc : s.val.card = 1 := by
    apply (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
    simpa using hh.symm
  obtain ⟨i,hi⟩ := card_eq_one.mp hc
  refine ⟨i,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro t ht
    apply hu _ s.property t
    rw [hi]
    exact singleton_subset_iff.mpr (by simpa [dictator] using ht)
  · have h1 := Fintype.card_congr f
    have h2 := Fintype.card_congr (eraseEquiv i)
    rw [Fintype.card_coe,Fintype.card_coe,card_compl] at h1 h2
    omega

theorem cube_bound (H : Submodule F (Finset I → F)) (A : (alg F (Finset I))ˣ)
    (h : IsCompl H (H.map (act A).toLinearMap))
    (hs : ss F (cut F H) = Fintype.card (Finset I)) :
    3 * finrank F (cut F H) ≤ 2 * finrank F (alg F (Finset I)) ∧
    (3 * finrank F (cut F H) = 2 * finrank F (alg F (Finset I)) ↔
      ∃ i, ∃ u : (alg F (Finset I))ˣ, unipotent u ∧ (coord F (dictator i)).map (act u).toLinearMap = H) := by
  have hb := expanding_bound H A h hs cube_expands
  norm_num at hb
  refine ⟨by exact_mod_cast hb,?_⟩
  rw [alg_dim]
  constructor
  · intro he
    obtain ⟨u,hp,hu⟩ := straighten H hs
    rw [← hu] at h he
    obtain ⟨f,hf⟩ := conjugate_matching _ _ _ h
    rw [conjugate_rank,cut_dim] at he
    obtain ⟨i,hi⟩ := cube_only _ f hf (by norm_num; exact_mod_cast he)
    exact ⟨i,u,hp,hi ▸ hu⟩
  · rintro ⟨i,u,_,rfl⟩
    rw [conjugate_rank,cut_dim]
    have he := dictator_exact i
    norm_num at he
    exact_mod_cast he

theorem cube_potential (H : Submodule F (Finset I → F)) (A : (alg F (Finset I))ˣ)
    (h : IsCompl H (H.map (act A).toLinearMap))
    (hs : ss F (cut F H) = Fintype.card (Finset I)) :
    potential F (cut F H) / potential F (alg F (Finset I)) ≤ (2:ℝ)^(-(1/2:ℝ)) ∧
    (potential F (cut F H) / potential F (alg F (Finset I)) = (2:ℝ)^(-(1/2:ℝ)) ↔
      ∃ i, ∃ u : (alg F (Finset I))ˣ, unipotent u ∧ (coord F (dictator i)).map (act u).toLinearMap = H) := by
  have h0 : ss F (alg F (Finset I)) = Fintype.card (Finset I) := by
    apply (ss_onto _ le_rfl).mpr
    intro v
    exact ⟨⟨Matrix.diagonal v,(diagonal_mem F v ∅).1⟩,funext fun i => Matrix.diagonal_apply_eq _ _⟩
  have ht : 0 < theta := by linarith [theta_bounds.1]
  have ha : 0 < (finrank F (alg F (Finset I)) : ℝ) := by exact_mod_cast finrank_pos
  have hb := Nat.cast_nonneg (α := ℝ) (finrank F (cut F H))
  have hc : 0 < (Fintype.card (Finset I) : ℝ) := by exact_mod_cast (Fintype.card_pos (α := Finset I))
  have he : (2/3:ℝ)^theta = (2:ℝ)^(-(1/2:ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num),Real.rpow_def_of_pos (by norm_num),
      show (2/3:ℝ) = (3/2)⁻¹ by norm_num,Real.log_inv]
    congr 1
    linarith only [theta_log]
  obtain ⟨hp,hq⟩ := cube_bound H A h hs
  unfold potential
  rw [hs,h0,mul_div_mul_right _ _ (Real.rpow_pos_of_pos hc _).ne',
    ← Real.div_rpow hb ha.le,← he,Real.rpow_le_rpow_iff (div_nonneg hb ha.le) (by norm_num) ht,
    div_le_div_iff₀ ha (by norm_num),← hq]
  constructor
  · rw [mul_comm _ (3:ℝ)]
    exact_mod_cast hp
  · rw [(Real.strictMonoOn_rpow_Ici_of_exponent_pos ht).injOn.eq_iff (div_nonneg hb ha.le) (show 0 ≤ (2/3:ℝ) by norm_num),
      div_eq_div_iff ha.ne' (by norm_num),mul_comm _ (3:ℝ)]
    norm_cast

end Cube

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Incidence

