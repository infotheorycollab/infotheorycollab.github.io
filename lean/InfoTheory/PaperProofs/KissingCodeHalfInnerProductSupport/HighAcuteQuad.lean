import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.LowDim

/-!
# Theorem 4(1): the bound `d(d+1)` in the high-acute regime `s > 1/√2`

For `s² > 1/2` the relation "`x = y` or `⟪x,y⟫ = s`" is an equivalence relation on the code, whose
classes are `s`-cliques. Distinct cliques have nonpositive cross inner products, so their
centroids form an obtuse family. A Rankin-type component argument then gives
`|C| ≤ r(r+1)` with `r` the dimension of the span of `C`.
-/

open scoped RealInnerProductSpace
open Finset Module Submodule

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The (unnormalized) centroid `∑_{x ∈ Q} x`. -/
noncomputable def cen (Q : Finset E) : E := ∑ x ∈ Q, x

theorem cen_inner_le {Q Q' : Finset E} (h : ∀ x ∈ Q, ∀ y ∈ Q', ⟪x, y⟫ ≤ 0) :
    ⟪cen Q, cen Q'⟫ ≤ 0 := by
  unfold cen
  rw [sum_inner]
  exact Finset.sum_nonpos fun x hx => by
    rw [inner_sum]; exact Finset.sum_nonpos fun y hy => h x hx y hy

theorem cen_inner_zero {Q Q' : Finset E} (h : ∀ x ∈ Q, ∀ y ∈ Q', ⟪x, y⟫ ≤ 0)
    (h0 : ⟪cen Q, cen Q'⟫ = 0) : ∀ x ∈ Q, ∀ y ∈ Q', ⟪x, y⟫ = 0 := by
  unfold cen at h0
  rw [sum_inner] at h0
  have hrow := (Finset.sum_eq_zero_iff_of_nonpos (fun x hx => by
    rw [inner_sum]; exact Finset.sum_nonpos fun y hy => h x hx y hy)).1 h0
  intro x hx y hy
  have hx' := hrow x hx
  rw [inner_sum] at hx'
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun y hy => h x hx y hy)).1 hx' y hy

/-- A family of `s`-cliques with nonpositive cross inner products. -/
def IsCliqueFam (s : ℝ) (F : Finset (Finset E)) : Prop :=
  (∀ Q ∈ F, (∀ x ∈ Q, ⟪x, x⟫ = 1) ∧ ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ⟪x, y⟫ = s) ∧
    ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → ∀ x ∈ Q, ∀ y ∈ Q', ⟪x, y⟫ ≤ 0

theorem IsCliqueFam.mono {s : ℝ} {F G : Finset (Finset E)} (hF : IsCliqueFam s F) (h : G ⊆ F) :
    IsCliqueFam s G :=
  ⟨fun Q hQ => hF.1 Q (h hQ), fun Q hQ Q' hQ' hne => hF.2 Q (h hQ) Q' (h hQ') hne⟩

/-- Sign lemma for a "connected" obtuse family: a linear relation among the centroids vanishing at
one index has all coefficients `≤ 0`. -/
theorem sign_lemma [DecidableEq E] (F : Finset (Finset E))
    (hX : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → ⟪cen Q, cen Q'⟫ ≤ 0)
    (hconn : ∀ P ⊆ F, (∀ Q ∈ P, ∀ Q' ∈ F, Q' ∉ P → ⟪cen Q, cen Q'⟫ = 0) → P = ∅ ∨ P = F)
    (a : Finset E → ℝ) (hrel : ∑ Q ∈ F, a Q • cen Q = 0) {Q0 : Finset E} (hQ0 : Q0 ∈ F)
    (ha0 : a Q0 = 0) : ∀ Q ∈ F, a Q ≤ 0 := by
  classical
  set P := F.filter (fun Q => 0 < a Q) with hP
  set Fn := F.filter (fun Q => ¬ 0 < a Q) with hFn
  set u := ∑ Q ∈ P, a Q • cen Q with hu_def
  have hsplit : u + ∑ Q ∈ Fn, a Q • cen Q = 0 := by
    rw [hu_def, hP, hFn, Finset.sum_filter_add_sum_filter_not]; exact hrel
  have hu : u = ∑ Q ∈ Fn, (-a Q) • cen Q := by
    simp only [neg_smul, Finset.sum_neg_distrib]; exact eq_neg_of_add_eq_zero_left hsplit
  have huu : ⟪u, u⟫ ≤ 0 := by
    have e1 : ⟪u, u⟫ = ⟪u, ∑ Q' ∈ Fn, (-a Q') • cen Q'⟫ := by
      rw [← hu]
    rw [e1, hu_def]
    rw [sum_inner]
    refine Finset.sum_nonpos fun Q hQ => ?_
    rw [inner_sum]
    refine Finset.sum_nonpos fun Q' hQ' => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    have hQ1 := Finset.mem_filter.1 hQ
    have hQ2 := Finset.mem_filter.1 hQ'
    have hne : Q ≠ Q' := fun h => hQ2.2 (h ▸ hQ1.2)
    have hc := hX Q hQ1.1 Q' hQ2.1 hne
    have hneg : 0 ≤ -a Q' := by have := hQ2.2; push_neg at this; linarith
    have hab : 0 ≤ a Q * -a Q' := mul_nonneg hQ1.2.le hneg
    nlinarith
  have hu0 : u = 0 := eq_zero_of_ip_self_le huu
  have hcross : ∀ Q ∈ P, ∀ Q' ∈ F, Q' ∉ P → ⟪cen Q, cen Q'⟫ = 0 := by
    intro Q hQ Q' hQ'F hQ'P
    have h0 : ⟪u, cen Q'⟫ = 0 := by rw [hu0, inner_zero_left]
    rw [hu_def, sum_inner] at h0
    simp only [real_inner_smul_left] at h0
    have hterm := (Finset.sum_eq_zero_iff_of_nonpos (fun R hR => by
      have hR1 := Finset.mem_filter.1 hR
      have hne : R ≠ Q' := fun h => hQ'P (h ▸ hR)
      have hc := hX R hR1.1 Q' hQ'F hne
      nlinarith [hR1.2])).1 h0 Q hQ
    exact (mul_eq_zero.1 hterm).resolve_left (Finset.mem_filter.1 hQ).2.ne'
  rcases hconn P (Finset.filter_subset _ _) hcross with hPe | hPF
  · intro Q hQ
    by_contra hlt
    push_neg at hlt
    have : Q ∈ P := Finset.mem_filter.2 ⟨hQ, hlt⟩
    rw [hPe] at this; simp at this
  · exfalso
    have : Q0 ∈ P := by rw [hPF]; exact hQ0
    have := (Finset.mem_filter.1 this).2
    rw [ha0] at this; exact lt_irrefl _ this

/-- **Rankin-type bound for clique families.** If `F` is a family of `s`-cliques (`0 ≤ s < 1`)
with nonpositive cross inner products, then `∑_{Q ∈ F} |Q| ≤ r(r+1)`, where `r` is the dimension
of the span of all the clique vectors. -/
theorem clique_family_bound [DecidableEq E] [FiniteDimensional ℝ E] {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) (F : Finset (Finset E)) (hF : IsCliqueFam s F) :
    ∑ Q ∈ F, Q.card ≤ finrank ℝ (span ℝ (↑(F.biUnion id) : Set E)) *
      (finrank ℝ (span ℝ (↑(F.biUnion id) : Set E)) + 1) := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
  have hXc : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → ⟪cen Q, cen Q'⟫ ≤ 0 :=
    fun Q hQ Q' hQ' hne => cen_inner_le (hF.2 Q hQ Q' hQ' hne)
  by_cases hconn : ∀ P ⊆ F, (∀ Q ∈ P, ∀ Q' ∈ F, Q' ∉ P → ⟪cen Q, cen Q'⟫ = 0) → P = ∅ ∨ P = F
  · rcases F.eq_empty_or_nonempty with hFe | ⟨Q0, hQ0⟩
    · subst hFe; simp
    set r := finrank ℝ (span ℝ (↑(F.biUnion id) : Set E)) with hr
    have hq : ∀ Q ∈ F, Q.card ≤ r := by
      intro Q hQ
      have hli := linIndep_equi Q 1 s hs0 hs1 (hF.1 Q hQ).1 (hF.1 Q hQ).2
      rw [← finrank_span_finset_eq_card hli]
      exact Submodule.finrank_mono (Submodule.span_mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem id hQ)))
    have hli : LinearIndependent ℝ (fun Q : {Q // Q ∈ F.erase Q0} => cen Q.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      let a : Finset E → ℝ := fun Q => if h : Q ∈ F.erase Q0 then g ⟨Q, h⟩ else 0
      have ha0 : a Q0 = 0 := by simp [a]
      have hrel : ∑ Q ∈ F, a Q • cen Q = 0 := by
        have he : ∑ Q ∈ F.erase Q0, a Q • cen Q = ∑ Q ∈ F, a Q • cen Q :=
          Finset.sum_erase F (by simp only [ha0, zero_smul])
        rw [← he, ← Finset.sum_coe_sort (F.erase Q0) (fun Q => a Q • cen Q)]
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hg
        simp only [a, dif_pos j.2]
      have hneg : ∑ Q ∈ F, (-a) Q • cen Q = 0 := by
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hrel, neg_zero]
      have k1 := sign_lemma F hXc hconn a hrel hQ0 ha0
      have k2 := sign_lemma F hXc hconn (-a) hneg hQ0 (by simp [ha0])
      have hiF : i.1 ∈ F := (Finset.mem_erase.1 i.2).2
      have hai : a i.1 = 0 := by
        have := k2 _ hiF; simp only [Pi.neg_apply] at this; linarith [k1 _ hiF]
      have hgi : a i.1 = g i := by simp only [a, dif_pos i.2]
      rw [← hgi]; exact hai
    have hFc : F.card ≤ r + 1 := by
      have h1 := finrank_span_eq_card hli
      rw [Fintype.card_coe, Finset.card_erase_of_mem hQ0] at h1
      have h2 : span ℝ (Set.range fun Q : {Q // Q ∈ F.erase Q0} => cen Q.1) ≤
          span ℝ (↑(F.biUnion id) : Set E) := by
        rw [Submodule.span_le]
        rintro _ ⟨Q, rfl⟩
        unfold cen
        exact Submodule.sum_mem _ fun x hx => Submodule.subset_span
          (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨Q.1, (Finset.mem_erase.1 Q.2).2, hx⟩))
      have h3 := Submodule.finrank_mono h2
      rw [← hr] at h3
      have h4 := Finset.card_pos.2 ⟨Q0, hQ0⟩
      omega
    calc ∑ Q ∈ F, Q.card ≤ ∑ _Q ∈ F, r := Finset.sum_le_sum hq
      _ = F.card * r := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (r + 1) * r := Nat.mul_le_mul_right _ hFc
      _ = r * (r + 1) := mul_comm _ _
  · push_neg at hconn
    obtain ⟨P, hPF, hcross, hPne, hPF'⟩ := hconn
    have hPs : P ⊂ F := Finset.ssubset_iff_subset_ne.2 ⟨hPF, hPF'⟩
    have hPn : P.Nonempty := hPne
    have hBs : F \ P ⊂ F := Finset.sdiff_ssubset hPF hPn
    have hA := ih P hPs (hF.mono hPF)
    have hB := ih (F \ P) hBs (hF.mono Finset.sdiff_subset)
    set U := span ℝ (↑(P.biUnion id) : Set E) with hU
    set W := span ℝ (↑((F \ P).biUnion id) : Set E) with hW
    have hortho : U ⟂ W := by
      rw [hU, hW, Submodule.isOrtho_span]
      intro u hu v hv
      rw [Finset.mem_coe, Finset.mem_biUnion] at hu hv
      obtain ⟨Q, hQ, hu⟩ := hu
      obtain ⟨Q', hQ', hv⟩ := hv
      have hQ'F := (Finset.mem_sdiff.1 hQ').1
      have hQ'P := (Finset.mem_sdiff.1 hQ').2
      have hne : Q ≠ Q' := fun h => hQ'P (h ▸ hQ)
      exact cen_inner_zero (hF.2 Q (hPF hQ) Q' hQ'F hne) (hcross Q hQ Q' hQ'F hQ'P) u hu v hv
    have hinf : U ⊓ W = ⊥ := disjoint_iff.1 hortho.disjoint
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hinf, finrank_bot] at hsum
    have hle : U ⊔ W ≤ span ℝ (↑(F.biUnion id) : Set E) :=
      sup_le (Submodule.span_mono (Finset.coe_subset.2
          (Finset.biUnion_subset_biUnion_of_subset_left _ hPF)))
        (Submodule.span_mono (Finset.coe_subset.2
          (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.sdiff_subset)))
    have hmono := Submodule.finrank_mono hle
    have hsplit : ∑ Q ∈ F, Q.card = ∑ Q ∈ F \ P, Q.card + ∑ Q ∈ P, Q.card :=
      (Finset.sum_sdiff hPF).symm
    rw [hsplit]
    set a := finrank ℝ U
    set b := finrank ℝ W
    set r := finrank ℝ (span ℝ (↑(F.biUnion id) : Set E))
    have hab : a + b ≤ r := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hab
    have key : a * (a + 1) + b * (b + 1) ≤ r * (r + 1) := by
      rw [ht]; nlinarith [Nat.zero_le (a * b), Nat.zero_le (t * t), Nat.zero_le (t * a),
        Nat.zero_le (t * b)]
    exact (Nat.add_le_add hB hA).trans (by linarith [key])

/-- Equivalence-class structure of a high-acute code. -/
theorem high_rel_trans {s : ℝ} (hs : 1 / 2 < s ^ 2) {C : Finset E} (hC : IsSphCode (Lob s) C)
    {u v w : E} (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C) (h1 : u = v ∨ ⟪u, v⟫ = s)
    (h2 : v = w ∨ ⟪v, w⟫ = s) : u = w ∨ ⟪u, w⟫ = s := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  by_cases huw : u = w
  · exact Or.inl huw
  right
  exact high_acute_shell_pair hs hC hv hu hw (by rw [real_inner_comm]; exact h1) h2 huw

/-- **Theorem 4(1).** For `s ∈ (1/√2, 1)` (i.e. `s² > 1/2`), every `[-1,0] ∪ {s}`-code in a space
of dimension `d` has at most `d(d+1)` points. -/
theorem high_acute_quad [DecidableEq E] [FiniteDimensional ℝ E] {s : ℝ} (hs : 1 / 2 < s ^ 2)
    (hs0 : 0 < s) (hs1 : s < 1) {C : Finset E} (hC : IsSphCode (Lob s) C) :
    C.card ≤ finrank ℝ E * (finrank ℝ E + 1) := by
  classical
  set cl : E → Finset E := fun x => C.filter (fun y => x = y ∨ ⟪x, y⟫ = s) with hcl
  have mem_cl : ∀ x y, y ∈ cl x ↔ y ∈ C ∧ (x = y ∨ ⟪x, y⟫ = s) := fun x y => Finset.mem_filter
  have symm : ∀ x y : E, (x = y ∨ ⟪x, y⟫ = s) → (y = x ∨ ⟪y, x⟫ = s) := by
    rintro x y (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [real_inner_comm]; exact h)
  have cl_eq : ∀ x ∈ C, ∀ u ∈ cl x, cl u = cl x := by
    intro x hx u hu
    have hu' := (mem_cl x u).1 hu
    ext y
    rw [mem_cl, mem_cl]
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, high_rel_trans hs hC hx hu'.1 hy hu'.2 h⟩
    · rintro ⟨hy, h⟩
      exact ⟨hy, high_rel_trans hs hC hu'.1 hx hy (symm _ _ hu'.2) h⟩
  set F := C.image cl with hF
  have self_mem : ∀ x ∈ C, x ∈ cl x := fun x hx => (mem_cl x x).2 ⟨hx, Or.inl rfl⟩
  have hfam : IsCliqueFam s F := by
    constructor
    · intro Q hQ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
      refine ⟨fun y hy => hC.ip_self ((mem_cl x y).1 hy).1, fun y hy z hz hyz => ?_⟩
      have hy' := (mem_cl x y).1 hy
      have hz' := (mem_cl x z).1 hz
      rcases high_rel_trans hs hC hy'.1 hx hz'.1 (symm _ _ hy'.2) hz'.2 with h | h
      · exact absurd h hyz
      · exact h
    · intro Q hQ Q' hQ' hne u hu v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hQ'
      have hu' := (mem_cl x u).1 hu
      have hv' := (mem_cl y v).1 hv
      have huv : ¬(u = v ∨ ⟪u, v⟫ = s) := by
        intro h
        apply hne
        have h1 : v ∈ cl u := (mem_cl u v).2 ⟨hv'.1, h⟩
        rw [← cl_eq x hx u hu, ← cl_eq u hu'.1 v h1, cl_eq y hy v hv]
      push_neg at huv
      rcases hC.2 u hu'.1 v hv'.1 huv.1 with ⟨_, h2⟩ | h
      · exact h2
      · exact absurd (Set.mem_singleton_iff.1 h) huv.2
  have hdisj : ∀ Q ∈ F, ∀ Q' ∈ F, Q ≠ Q' → Disjoint Q Q' := by
    intro Q hQ Q' hQ' hne
    rw [Finset.disjoint_left]
    intro x hxQ hxQ'
    have h1 := hfam.2 Q hQ Q' hQ' hne x hxQ x hxQ'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hQ
    rw [hC.ip_self ((mem_cl y x).1 hxQ).1] at h1
    norm_num at h1
  have hunion : F.biUnion id = C := by
    ext y
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨Q, hQ, hyQ⟩
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hQ
      exact ((mem_cl x y).1 hyQ).1
    · intro hy
      exact ⟨cl y, Finset.mem_image_of_mem _ hy, self_mem y hy⟩
  have hcard : C.card = ∑ Q ∈ F, Q.card := by
    rw [← hunion]
    exact Finset.card_biUnion (fun Q hQ Q' hQ' hne => hdisj Q hQ Q' hQ' hne)
  have hb := clique_family_bound hs0.le hs1 F hfam
  rw [hunion] at hb
  have hr := Submodule.finrank_le (span ℝ (↑C : Set E))
  rw [hcard]
  exact hb.trans (Nat.mul_le_mul hr (Nat.add_le_add_right hr 1))

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
