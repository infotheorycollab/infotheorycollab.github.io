import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.CRSubcube

/-!
# Theorem 3: completely regular codes

* `cr_strongly_normal`: Theorem 3(a);
* `cr_norm_one`, `cr_norm_many`: Theorem 3(b) (`g_R = |𝓛(u)|` is the same for all `u ∈ C_R`
  by `card_near_eq`);
* `subcube_covR`, `subcube_gNorm_fixed`, `subcube_gNorm_free`, `subcube_normal_iff`:
  Theorem 3(c);
* `cr_normal`, `cr_linear_normal`: the closing "in particular".
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

/-! ### Coordinate subcubes (Theorem 3(c)) -/

section subcube
variable (F : Finset (Fin n)) (a : Fin n → ZMod 2)

/-- The subcube `{x : x_i = a_i, i ∈ F}`. -/
def sub : Set (Fin n → ZMod 2) := {x | ∀ i ∈ F, x i = a i}

/-- Number of fixed coordinates where `x` disagrees with `a`. -/
def mF (x : Fin n → ZMod 2) : ℕ := (F.filter fun j => x j ≠ a j).card

variable {F a}

theorem mF_le (x : Fin n → ZMod 2) : mF F a x ≤ F.card := Finset.card_filter_le _ _

theorem mF_le_dist {x c : Fin n → ZMod 2} (hc : c ∈ sub F a) : mF F a x ≤ hammingDistVec x c := by
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hc j hj.1]; exact hj.2

theorem mF_succ_le_dist {x c : Fin n → ZMod 2} (hc : c ∈ sub F a) {i : Fin n} (hi : i ∉ F)
    (hxc : x i ≠ c i) : mF F a x + 1 ≤ hammingDistVec x c := by
  have hni : i ∉ F.filter fun j => x j ≠ a j := fun h => hi (Finset.mem_filter.1 h).1
  rw [mF, ← Finset.card_insert_of_notMem hni]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_filter] at hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hj with rfl | hj
  · exact hxc
  · rw [hc j hj.1]; exact hj.2

/-- The projection of `x` onto the subcube with coordinate `i ∉ F` set to `b`. -/
def pr (x : Fin n → ZMod 2) (i : Fin n) (b : ZMod 2) : Fin n → ZMod 2 :=
  fun j => if j ∈ F then a j else if j = i then b else x j

theorem pr_mem (x : Fin n → ZMod 2) (i : Fin n) (b : ZMod 2) :
    (pr (F := F) (a := a) x i b) ∈ sub F a := fun j hj => by simp [pr, hj]

theorem dist_pr_le (x : Fin n → ZMod 2) {i : Fin n} (b : ZMod 2) :
    hammingDistVec x (pr (F := F) (a := a) x i b) ≤ mF F a x + (if x i = b then 0 else 1) := by
  have key : ∀ j, x j ≠ pr (F := F) (a := a) x i b j → j ∈ F ∧ x j ≠ a j ∨ (j = i ∧ x i ≠ b) := by
    intro j hj
    simp only [pr] at hj
    by_cases h1 : j ∈ F
    · rw [if_pos h1] at hj; exact Or.inl ⟨h1, hj⟩
    · rw [if_neg h1] at hj
      by_cases h2 : j = i
      · subst h2; rw [if_pos rfl] at hj; exact Or.inr ⟨rfl, hj⟩
      · rw [if_neg h2] at hj; exact absurd rfl hj
  split_ifs with hxi
  · refine (Finset.card_le_card (t := F.filter fun j => x j ≠ a j) fun j hj => ?_).trans
      (by simp [mF])
    rw [Finset.mem_filter] at hj ⊢
    rcases key j hj.2 with h | h
    · exact h
    · exact absurd hxi h.2
  · refine (Finset.card_le_card (t := insert i (F.filter fun j => x j ≠ a j)) fun j hj => ?_).trans
      (Finset.card_insert_le _ _)
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_insert, Finset.mem_filter]
    rcases key j hj.2 with h | h
    · exact Or.inr h
    · exact Or.inl h.1

theorem dS_sub (x : Fin n → ZMod 2) : dS (sub F a) x = mF F a x := by
  apply le_antisymm
  · have hp : (fun j => if j ∈ F then a j else x j) ∈ sub F a := fun j hj => by simp [hj]
    refine (dS_le hp).trans (Finset.card_le_card ?_)
    intro j hj
    have hj2 := (Finset.mem_filter.1 hj).2
    simp only at hj2
    by_cases h1 : j ∈ F
    · rw [if_pos h1] at hj2; exact Finset.mem_filter.2 ⟨h1, hj2⟩
    · rw [if_neg h1] at hj2; exact absurd rfl hj2
  · exact le_dS ⟨a, fun _ _ => rfl⟩ fun c hc => mF_le_dist hc

theorem dS_half_sub {i : Fin n} (hi : i ∉ F) (b : ZMod 2) (x : Fin n → ZMod 2) :
    dS (half (sub F a) i b) x = mF F a x + (if x i = b then 0 else 1) := by
  have hmem : pr (F := F) (a := a) x i b ∈ half (sub F a) i b :=
    ⟨pr_mem x i b, by simp [pr, hi]⟩
  apply le_antisymm ((dS_le hmem).trans (dist_pr_le x b))
  refine le_dS ⟨_, hmem⟩ fun c hc => ?_
  split_ifs with hxi
  · simpa using mF_le_dist hc.1
  · exact mF_succ_le_dist hc.1 hi (by rw [hc.2]; exact hxi)

/-- The word disagreeing with `a` on all of `F`. -/
def far : Fin n → ZMod 2 := fun j => if j ∈ F then a j + 1 else 0

theorem mF_far : mF F a (far (F := F) (a := a)) = F.card := by
  unfold mF far
  congr 1
  exact Finset.filter_true_of_mem fun j hj => by simp [hj]

/-- **Theorem 3(c), covering radius.**  `R = |F|`. -/
theorem subcube_covR : covR (sub F a) = F.card := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := exists_rho_eq_covR (sub F a)
    rw [← hx, rho_def, dS_sub]; exact mF_le x
  · have := rho_le_covR (sub F a) (far (F := F) (a := a))
    rwa [rho_def, dS_sub, mF_far] at this

/-- **Theorem 3(c), fixed coordinates.**  `N⁽ⁱ⁾ = ∞`. -/
theorem subcube_gNorm_fixed {i : Fin n} (hi : i ∈ F) : gNorm (sub F a) i = ⊤ := by
  have hemp : half (sub F a) i (a i + 1) = ∅ := by
    ext c; simp only [half, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hc hci; rw [hc i hi] at hci; exact zmod2_ne_add_one _ hci
  unfold gNorm
  apply eq_top_iff.2
  refine le_iSup_of_le (0 : Fin n → ZMod 2) ?_
  rcases zmod2_cases (a i) with h | h
  · rw [h, zero_add] at hemp
    rw [hemp]; simp [distToSet]
  · rw [h, show (1 : ZMod 2) + 1 = 0 by decide] at hemp
    rw [hemp]; simp [distToSet]

/-- **Theorem 3(c), free coordinates.**  `N⁽ⁱ⁾ = 2R + 1`. -/
theorem subcube_gNorm_free {i : Fin n} (hi : i ∉ F) :
    gNorm (sub F a) i = 2 * F.card + 1 := by
  have hnc : Nonconst (sub F a) i :=
    ⟨⟨_, pr_mem (F := F) (a := a) 0 i 0, by simp [pr, hi]⟩,
      ⟨_, pr_mem (F := F) (a := a) 0 i 1, by simp [pr, hi]⟩⟩
  have hns : ∀ x, nsum (sub F a) i x = 2 * mF F a x + 1 := by
    intro x
    unfold nsum
    rw [dS_half_sub hi, dS_half_sub hi]
    rcases zmod2_cases (x i) with h | h <;> simp [h] <;> omega
  rw [gNorm_eq hnc (u := far (F := F) (a := a)) (fun x => by
    rw [hns, hns, mF_far]; have := mF_le (F := F) (a := a) x; omega), hns, mF_far]
  push_cast; rfl

/-- **Theorem 3(c), normality.**  A subcube is normal iff it has at least two words. -/
theorem subcube_normal_iff :
    (∃ i, gNorm (sub F a) i ≤ 2 * (covR (sub F a) : ℕ∞) + 1) ↔
      ∃ x ∈ sub F a, ∃ y ∈ sub F a, x ≠ y := by
  constructor
  · rintro ⟨i, hi⟩
    have hiF : i ∉ F := by
      intro h; rw [subcube_gNorm_fixed h, top_le_iff] at hi
      exact absurd hi (by exact_mod_cast ENat.coe_ne_top _)
    refine ⟨pr (F := F) (a := a) 0 i 0, pr_mem 0 i 0, pr (F := F) (a := a) 0 i 1,
      pr_mem 0 i 1, fun h => ?_⟩
    have := congrFun h i
    simp [pr, hiF] at this
  · rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    have hiF : i ∉ F := fun h => hi ((hx i h).trans (hy i h).symm)
    exact ⟨i, by rw [subcube_gNorm_free hiF, subcube_covR]⟩

end subcube

/-! ### Non-subcube completely regular codes (Theorem 3(a), (b)) -/

section cr
variable {C : Set (Fin n → ZMod 2)}

theorem up_card_eq (hCR : IsCR C) {v v' : Fin n → ZMod 2} (h : rho C v = rho C v') :
    (up C v).card = (up C v').card := by
  obtain ⟨-, bb, cc, hbc⟩ := hCR
  rw [(hbc v).1, (hbc v').1, h]

/-- In the case `g_R = 1` a non-subcube completely regular code has `b_{R-1} ≥ 2`. -/
theorem b_two (hCR : IsCR C) (hnot : ¬ IsSubcube C)
    (hg : ∀ u, rho C u = covR C → (near C u).card = 1) :
    ∀ v, rho C v + 1 = covR C → 2 ≤ (up C v).card := by
  have hC := hCR.1
  by_contra hcon
  push Not at hcon
  obtain ⟨v0, hv0, hlt⟩ := hcon
  apply hnot
  refine subcube_of_one_one hC hCR (near_card_one hC hCR hg) fun v hv => ?_
  rw [up_card_eq hCR (show rho C v = rho C v0 by omega)]
  omega

/-- **Theorem 3(a).**  A completely regular code that is not a coordinate subcube is strongly
normal: every coordinate is nonconstant and acceptable. -/
theorem cr_strongly_normal (hCR : IsCR C) (hnot : ¬ IsSubcube C) (i : Fin n) :
    Nonconst C i ∧ gNorm C i ≤ 2 * (covR C : ℕ∞) + 1 := by
  have hC := hCR.1
  obtain ⟨u0, hu0⟩ := exists_rho_eq_covR C
  by_cases hg : (near C u0).card = 1
  · have hg1 : ∀ u, rho C u = covR C → (near C u).card = 1 := fun u hu =>
      (card_near_eq hC hCR _ u u0 rfl (hu0.trans hu.symm)).trans hg
    obtain ⟨h1, h2⟩ := case_one_many hC hCR hg1 (b_two hCR hnot hg1) i
    exact ⟨h1, h2.le⟩
  · have hgm : ∀ u, rho C u = covR C → 2 ≤ (near C u).card := fun u hu => by
      rw [card_near_eq hC hCR _ u u0 rfl (hu0.trans hu.symm)]
      have := (near_nonempty hC u0).card_pos; omega
    obtain ⟨h1, h2⟩ := case_many hC hCR hgm i
    refine ⟨h1, ?_⟩
    rw [h2]; split_ifs
    · push_cast; exact le_rfl
    · push_cast; exact le_self_add

/-- **Theorem 3(b), `g_R = 1`.**  `N⁽ⁱ⁾ = 2R + 1` for every coordinate. -/
theorem cr_norm_one (hCR : IsCR C) (hnot : ¬ IsSubcube C) {u : Fin n → ZMod 2}
    (hu : rho C u = covR C) (hg : (near C u).card = 1) (i : Fin n) :
    gNorm C i = 2 * covR C + 1 := by
  have hC := hCR.1
  have hg1 : ∀ u', rho C u' = covR C → (near C u').card = 1 := fun u' hu' =>
    (card_near_eq hC hCR _ u' u rfl (hu.trans hu'.symm)).trans hg
  exact (case_one_many hC hCR hg1 (b_two hCR hnot hg1) i).2

/-- **Theorem 3(b), `g_R ≥ 2`.**  `N⁽ⁱ⁾ = 2R + 1` if there is an edge `{x, x + e_i} ⊆ C_R`,
and `N⁽ⁱ⁾ = 2R` otherwise. -/
theorem cr_norm_many (hCR : IsCR C) {u : Fin n → ZMod 2} (hu : rho C u = covR C)
    (hg : 2 ≤ (near C u).card) (i : Fin n) :
    gNorm C i =
      if ∃ w, rho C w = covR C ∧ rho C (w + ind {i}) = covR C then 2 * covR C + 1
      else 2 * covR C := by
  have hC := hCR.1
  have hgm : ∀ u', rho C u' = covR C → 2 ≤ (near C u').card := fun u' hu' => by
    rw [card_near_eq hC hCR _ u' u rfl (hu.trans hu'.symm)]; exact hg
  exact (case_many hC hCR hgm i).2

/-- **Theorem 3, "in particular".**  Every completely regular binary code with at least two
codewords is normal. -/
theorem cr_normal (hCR : IsCR C) (h2 : ∃ x ∈ C, ∃ y ∈ C, x ≠ y) :
    ∃ i, gNorm C i ≤ 2 * (covR C : ℕ∞) + 1 := by
  by_cases hsc : IsSubcube C
  · obtain ⟨F, a, rfl⟩ := hsc
    exact subcube_normal_iff.2 h2
  · obtain ⟨x, -, y, -, hxy⟩ := h2
    obtain ⟨i, -⟩ := Function.ne_iff.1 hxy
    exact ⟨i, (cr_strongly_normal hCR hsc i).2⟩

end cr

/-- **Theorem 3, linear codes.**  Every nonzero completely regular binary linear code is
normal. -/
theorem cr_linear_normal (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hCR : IsCR (C : Set (Fin n → ZMod 2))) (hne : C ≠ ⊥) : IsNormal C := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨i, hi⟩ := cr_normal hCR ⟨x, hx, 0, C.zero_mem, hx0⟩
  exact ⟨i, by rw [← gNorm_eq_normAt, ← covR_eq]; exact hi⟩

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
