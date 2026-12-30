import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Basic

/-!
# Theorem 1 (a)–(c): repeated coordinates

`C ≤ 𝔽₂ⁿ` linear with full support, covering radius `R`, coordinate `i` with repeated-coordinate
class `T` of size `t` and local minimum weight `w_i`.

* (a) `w_i ≤ 2R + 1`, hence `N⁽ⁱ⁾ ≤ max(2R + 1, 3R + 1 - t)`; `i` is acceptable if `t ≥ R`.
* (b) If `i` is unacceptable then `t < R` and some nonzero codeword vanishing on `T` has weight
  `≤ 2(R - t) + 1`; so `i` is acceptable when every nonzero codeword has weight
  `≥ 2(R - t) + 2`.
* (c) If `t ≥ R - 2` then `C` is normal.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

/-- Coordinate `i` is acceptable: `N⁽ⁱ⁾ ≤ 2R + 1`. -/
def Acceptable (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) : Prop :=
  normAt C i ≤ 2 * (coveringRadius C : ℕ∞) + 1

/-- Full support: no coordinate is identically zero on `C`. -/
def FullSupport (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0

theorem exists_one {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : FullSupport C) (i : Fin n) :
    ∃ c ∈ C, c i = 1 := by
  obtain ⟨c, hc, h⟩ := hC i
  exact ⟨c, hc, zmod2_eq_one_of_ne_zero h⟩

/-- An unacceptable coordinate of a full-support code forces `n ≥ 2R + 2`. -/
theorem length_ge_of_unacceptable {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : FullSupport C)
    {i : Fin n} (hN : ¬ Acceptable C i) : 2 * coveringRadius C + 2 ≤ n := by
  by_contra h
  apply hN
  refine (normAt_le_length hC i).trans ?_
  have : n ≤ 2 * coveringRadius C + 1 := by omega
  exact_mod_cast this

/-- Supports. -/
noncomputable def supp (x : Fin n → ZMod 2) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun k => x k ≠ 0

theorem mem_supp {x : Fin n → ZMod 2} {k : Fin n} : k ∈ supp x ↔ x k ≠ 0 := by
  classical
  unfold supp; simp

theorem card_supp (x : Fin n → ZMod 2) : (supp x).card = weight x := by
  classical
  unfold supp weight; congr

/-! ### Theorem 1(a) -/

/-- A codeword with a one at `i` and weight `≥ 2R + 2` is not lightest. -/
theorem exists_lighter (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    {c : Fin n → ZMod 2} (hc : c ∈ C) (hci : c i = 1)
    (hw : 2 * coveringRadius C + 2 ≤ weight c) :
    ∃ c' ∈ C, c' i = 1 ∧ weight c' < weight c := by
  classical
  set R := coveringRadius C
  have hcard : R + 1 ≤ (Finset.univ.filter fun k => c k ≠ 0).card := by
    change R + 1 ≤ weight c; omega
  obtain ⟨P, hPS, hPcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨b, hbC, hb⟩ := coveringRadius_mem C (ind P)
  have hb0 : weight b ≤ 2 * R + 1 := by
    have h1 := dist_triangle 0 (ind P) b
    rw [← weight_eq_dist_zero, ← weight_eq_dist_zero, weight_ind, hPcard] at h1
    omega
  have hbc : weight (b + c) ≤ weight c - 1 := by
    have h1 := dist_triangle b (ind P) c
    have h2 : hammingDistVec (ind P) c = weight c - P.card := by
      rw [dist_eq_weight, weight_ind_add P c hPS]
    have h3 : hammingDistVec b (ind P) = hammingDistVec (ind P) b := hd_comm _ _
    have h4 : hammingDistVec b c = weight (b + c) := dist_eq_weight b c
    omega
  rcases zmod2_cases (b i) with hbi | hbi
  · refine ⟨b + c, C.add_mem hbC hc, by simp [hbi, hci], by omega⟩
  · exact ⟨b, hbC, hbi, by omega⟩

/-- **Theorem 1(a), first part.** `w_i ≤ 2R + 1`. -/
theorem localMinWeight_le (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (h : ∃ c ∈ C, c i = 1) : localMinWeight C i ≤ 2 * coveringRadius C + 1 := by
  obtain ⟨⟨c, hc, hci, hcw⟩, hmin⟩ := localMinWeight_spec h
  by_contra hlt
  obtain ⟨c', hc', hc'i, hlt'⟩ := exists_lighter C i hc hci (by omega)
  have := hmin c' hc' hc'i
  omega

/-- A lightest codeword through `i` has weight `≤ 2R + 1`. -/
theorem exists_light (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (h : ∃ c ∈ C, c i = 1) :
    ∃ c ∈ C, c i = 1 ∧ weight c = localMinWeight C i ∧ weight c ≤ 2 * coveringRadius C + 1 := by
  obtain ⟨⟨c, hc, hci, hcw⟩, _⟩ := localMinWeight_spec h
  exact ⟨c, hc, hci, hcw, hcw ▸ localMinWeight_le C i h⟩

/-- **Theorem 1(a).** `N⁽ⁱ⁾ ≤ max(2R + 1, 3R + 1 - t)`. -/
theorem normAt_le_three (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (i : Fin n) :
    normAt C i ≤ ((max (2 * coveringRadius C + 1)
      (3 * coveringRadius C + 1 - (repClass C i).card) : ℕ) : ℕ∞) := by
  obtain ⟨c, hc, hci, _, hcw⟩ := exists_light C i (exists_one hC i)
  refine (normAt_le_half_flip C i (repClass C i) (repClass_const C i) hc hci).trans ?_
  exact_mod_cast (by omega)

/-- **Theorem 1(a), acceptability.** `t ≥ R` makes `i` acceptable. -/
theorem acceptable_of_le_mult (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (i : Fin n) (ht : coveringRadius C ≤ (repClass C i).card) : Acceptable C i := by
  refine (normAt_le_three C hC i).trans ?_
  have : max (2 * coveringRadius C + 1) (3 * coveringRadius C + 1 - (repClass C i).card) =
      2 * coveringRadius C + 1 := by omega
  rw [this]; push_cast; rfl

/-! ### Forced short words -/

theorem inDist_const (T : Finset (Fin n)) (z : Fin n → ZMod 2) (b a : ZMod 2)
    (hz : ∀ k ∈ T, z k = b) : inDist T z a = if b = a then 0 else T.card := by
  unfold inDist
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk; rw [hz k hk, h]; simp
  · congr 1
    apply Finset.filter_true_of_mem
    intro k hk; rw [hz k hk]; exact h

theorem outDist_add_ind (T : Finset (Fin n)) (z c : Fin n → ZMod 2) :
    outDist T (z + ind T) c = outDist T z c := by
  unfold outDist
  congr 1
  apply Finset.filter_congr
  intro k hk
  have : k ∉ T := Finset.mem_compl.1 hk
  simp [ind, this]

/-- **Forced near codeword.**  Given a witness `x` (vanishing on `T`, with `i ∈ T` and
    `wt(x) + d(x, c) ≥ 2R + 2` on `C₁⁽ⁱ⁾`) and a set `J` disjoint from `T` and from the support
    of `x` with `wt(x) + |J| + |T| = R + 1`, some `c ∈ C₀⁽ⁱ⁾` has `d(x + 1_J, c) + |T| ≤ R`. -/
theorem forced_near (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ c ∈ C, ∀ k ∈ T, c k = c i) (hiT : i ∈ T)
    (x : Fin n → ZMod 2) (hxT : ∀ k ∈ T, x k = 0)
    (hx1 : ∀ c ∈ C, c i = 1 → 2 * coveringRadius C + 2 ≤ weight x + hammingDistVec x c)
    (J : Finset (Fin n)) (hJT : Disjoint J T)
    (hJ : weight x + J.card + T.card = coveringRadius C + 1) :
    ∃ c ∈ C, c i = 0 ∧ hammingDistVec (x + ind J) c + T.card ≤ coveringRadius C := by
  set R := coveringRadius C
  set z := x + ind J
  have hzT : ∀ k ∈ T, z k = 0 := by
    intro k hk
    have : k ∉ J := Finset.disjoint_right.1 hJT hk
    simp [z, ind, this, hxT k hk]
  have hzT' : ∀ k ∈ T, (z + ind T) k = 1 := by
    intro k hk
    rw [Pi.add_apply, hzT k hk]; simp [ind, hk]
  obtain ⟨c, hcC, hc⟩ := coveringRadius_mem C (z + ind T)
  have hblock : ∀ a : ZMod 2, c i = a → ∀ k ∈ T, c k = a := fun a ha k hk =>
    (hT c hcC k hk).trans ha
  rcases zmod2_cases (c i) with hci | hci
  · refine ⟨c, hcC, hci, ?_⟩
    have h1 := dist_split T z c 0 (hblock 0 hci)
    have h2 := dist_split T (z + ind T) c 0 (hblock 0 hci)
    rw [inDist_const T z 0 0 hzT, if_pos rfl] at h1
    rw [inDist_const T _ 1 0 hzT', if_neg (by decide), outDist_add_ind] at h2
    omega
  · exfalso
    have h1 := dist_split T z c 1 (hblock 1 hci)
    have h2 := dist_split T (z + ind T) c 1 (hblock 1 hci)
    rw [inDist_const T z 0 1 hzT, if_neg (by decide)] at h1
    rw [inDist_const T _ 1 1 hzT', if_pos rfl, outDist_add_ind] at h2
    have h3 := dist_triangle x z c
    have h4 : hammingDistVec x z = J.card := by
      simp only [z]; rw [dist_self_add, weight_ind]
    have := hx1 c hcC hci
    omega

/-- **Theorem 1(b).**  An unacceptable coordinate has `t < R` and forces a nonzero codeword
    vanishing on `T` of weight at most `2(R - t) + 1`. -/
theorem exists_short_outside (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (i : Fin n) (hN : ¬ Acceptable C i) :
    (repClass C i).card < coveringRadius C ∧
      ∃ c ∈ C, c ≠ 0 ∧ (∀ k ∈ repClass C i, c k = 0) ∧
        weight c ≤ 2 * (coveringRadius C - (repClass C i).card) + 1 := by
  classical
  set R := coveringRadius C with hRdef
  set T := repClass C i with hTdef
  have hTc : T.card = (repClass C i).card := rfl
  have hRc : R = coveringRadius C := rfl
  have ht : T.card < R := by
    by_contra h; exact hN (acceptable_of_le_mult C hC i (by omega))
  refine ⟨ht, ?_⟩
  obtain ⟨w, hw, hwi⟩ := exists_one hC i
  obtain ⟨x, hxT, hxR, hx0, hx1⟩ := exists_witness C i T (repClass_const C i) hw hwi hN
  have hn := length_ge_of_unacceptable hC hN
  -- choose `J` outside `T` and the support of `x`
  set F := (Finset.univ \ T) \ supp x
  have hsuppT : supp x ⊆ Finset.univ \ T := by
    intro k hk
    rw [mem_supp] at hk
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact fun hkT => hk (hxT k hkT)
  have hFcard : F.card = n - T.card - weight x := by
    rw [Finset.card_sdiff_of_subset hsuppT, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, card_supp]
  have hJex : R + 1 - T.card - weight x ≤ F.card := by rw [hFcard]; omega
  obtain ⟨J, hJF, hJcard⟩ := Finset.exists_subset_card_eq hJex
  have hJT : Disjoint J T := by
    rw [Finset.disjoint_left]
    intro k hk hkT
    have := hJF hk
    simp [F, hkT] at this
  have hJx : ∀ k ∈ J, x k = 0 := by
    intro k hk
    have := hJF hk
    simp only [F, Finset.mem_sdiff, mem_supp] at this
    simpa using this.2
  obtain ⟨c, hcC, hci, hcd⟩ := forced_near C i T (repClass_const C i) (self_mem_repClass C i)
    x hxT hx1 J hJT (by omega)
  have hwz : weight (x + ind J) = weight x + J.card := by
    have h := weight_add_add_ov x (ind J)
    have hov : ov x (ind J) = 0 := by
      rw [ov]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ J
      · simp [nz, hJx k hk]
      · simp [nz, ind, hk]
    rw [hov, weight_ind] at h; omega
  refine ⟨c, hcC, ?_, fun k hk => (repClass_const C i c hcC k hk).trans hci, ?_⟩
  · rintro rfl
    rw [hd_comm, ← weight_eq_dist_zero] at hcd
    omega
  · have h1 := weight_le_add c (x + ind J)
    have h2 : weight (c + (x + ind J)) = hammingDistVec (x + ind J) c := by
      rw [dist_eq_weight, add_comm]
    omega

/-- **Theorem 1(b), consequence.**  `d ≥ 2(R - t) + 2` makes `i` acceptable. -/
theorem acceptable_of_minWeight (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (i : Fin n)
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * (coveringRadius C - (repClass C i).card) + 2 ≤ weight c) :
    Acceptable C i := by
  by_contra hN
  obtain ⟨_, c, hc, hc0, _, hcw⟩ := exists_short_outside C hC i hN
  have := hd c hc hc0
  omega

/-! ### Theorem 1(c) -/

/-- **Theorem 1(c).**  If `t ≥ R - 2` then `C` is normal. -/
theorem isNormal_of_mult (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (i : Fin n) (ht : coveringRadius C ≤ (repClass C i).card + 2) : IsNormal C := by
  classical
  set R := coveringRadius C with hRdef
  set T := repClass C i with hTdef
  have hTc : T.card = (repClass C i).card := rfl
  have hRc : R = coveringRadius C := rfl
  by_cases hNi : Acceptable C i
  · exact ⟨i, hNi⟩
  -- a light nonzero codeword settles everything
  by_cases hlight : ∃ c ∈ C, c ≠ 0 ∧ weight c ≤ 4
  · obtain ⟨c, hc, hc0, hcw⟩ := hlight
    exact isNormal_of_weight_le_four C hc hc0 hcw
  push Not at hlight
  obtain ⟨htR, c, hc, hc0, _, hcw⟩ := exists_short_outside C hC i hNi
  have hc5 := hlight c hc hc0
  -- now `R - t = 2`
  have hL : R = T.card + 2 := by omega
  obtain ⟨w, hw, hwi⟩ := exists_one hC i
  obtain ⟨x, hxT, hxR, hx0, hx1⟩ := exists_witness C i T (repClass_const C i) hw hwi hNi
  have hn := length_ge_of_unacceptable hC hNi
  -- `x ≠ 0`
  have hxne : x ≠ 0 := by
    rintro rfl
    obtain ⟨c', hc', hc'i, _, hc'w⟩ := exists_light C i (exists_one hC i)
    have := hx1 c' hc' hc'i
    rw [← weight_eq_dist_zero] at this
    have : weight (0 : Fin n → ZMod 2) = 0 := weight_eq_zero_iff.2 rfl
    omega
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra h; push Not at h; exact hxne (funext h)
  have haT : a ∉ T := fun h => ha (hxT a h)
  have hxpos : 1 ≤ weight x := weight_pos_of_ne ha
  -- the set of free coordinates
  set F := (Finset.univ \ T) \ supp x with hF
  have hsuppT : supp x ⊆ Finset.univ \ T := by
    intro k hk
    rw [mem_supp] at hk
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact fun hkT => hk (hxT k hkT)
  have hFcard : F.card = n - T.card - weight x := by
    rw [Finset.card_sdiff_of_subset hsuppT, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, card_supp]
  have hFT : ∀ k ∈ F, k ∉ T ∧ x k = 0 := by
    intro k hk
    simp only [F, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_supp, not_not] at hk
    exact hk
  -- weight-five words through `a` and any outside coordinate
  have hfive : ∀ j, j ∉ T → ∃ c ∈ C, c a ≠ 0 ∧ c j ≠ 0 ∧ weight c ≤ 5 := by
    intro j hjT
    obtain ⟨J, hJF, hJcard, hjJ⟩ : ∃ J ⊆ F, J.card = 3 - weight x ∧ (x j = 0 → j ∈ J) := by
      by_cases hxj : x j = 0
      · have hjF : j ∈ F := by
          simp only [F, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_supp, not_not]
          exact ⟨hjT, hxj⟩
        have hle : 2 - weight x ≤ (F.erase j).card := by
          rw [Finset.card_erase_of_mem hjF, hFcard]; omega
        obtain ⟨J', hJ'F, hJ'card⟩ := Finset.exists_subset_card_eq hle
        refine ⟨insert j J', ?_, ?_, fun _ => Finset.mem_insert_self _ _⟩
        · exact Finset.insert_subset hjF (hJ'F.trans (Finset.erase_subset _ _))
        · rw [Finset.card_insert_of_notMem (fun h => by
            simpa using hJ'F h), hJ'card]
          omega
      · have hle : 3 - weight x ≤ F.card := by rw [hFcard]; omega
        obtain ⟨J, hJF, hJcard⟩ := Finset.exists_subset_card_eq hle
        exact ⟨J, hJF, hJcard, fun h => absurd h hxj⟩
    have hJT : Disjoint J T := by
      rw [Finset.disjoint_left]; intro k hk; exact (hFT k (hJF hk)).1
    have hJx : ∀ k ∈ J, x k = 0 := fun k hk => (hFT k (hJF hk)).2
    obtain ⟨c, hcC, hci, hcd⟩ := forced_near C i T (repClass_const C i) (self_mem_repClass C i)
      x hxT hx1 J hJT (by omega)
    set y := x + ind J
    have hwy : weight y = 3 := by
      have h := weight_add_add_ov x (ind J)
      have hov : ov x (ind J) = 0 := by
        rw [ov]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k ∈ J
        · simp [nz, hJx k hk]
        · simp [nz, ind, hk]
      rw [hov, weight_ind] at h; show weight (x + ind J) = 3; omega
    have hcne : c ≠ 0 := by
      rintro rfl
      rw [hd_comm, ← weight_eq_dist_zero] at hcd; omega
    have hc5 := hlight c hcC hcne
    have hid := weight_add_add_ov y c
    rw [← dist_eq_weight] at hid
    have hovle := ov_le_left y c
    have hsub : weight y ≤ ov y c := by omega
    refine ⟨c, hcC, ?_, ?_, by omega⟩
    · apply supp_sub_of_ov hsub
      have : a ∉ J := fun h => ha (hJx a h)
      simp [y, ind, this, ha]
    · apply supp_sub_of_ov hsub
      by_cases hxj : x j = 0
      · simp [y, ind, hjJ hxj, hxj]
      · have : j ∉ J := fun h => hxj (hJx j h)
        simp [y, ind, this, hxj]
  -- the coordinate `a` is acceptable
  refine ⟨a, ?_⟩
  by_contra hNa
  obtain ⟨w5, hw5, hw5a, -, hw5w⟩ := hfive a haT
  have hw5a' := zmod2_eq_one_of_ne_zero hw5a
  have hsing : ∀ c ∈ C, ∀ k ∈ ({a} : Finset (Fin n)), c k = c a := by
    intro c _ k hk; rw [Finset.mem_singleton.1 hk]
  obtain ⟨y, hya, hyR, -, hy1⟩ := exists_witness C a {a} hsing hw5 hw5a' hNa
  simp only [Finset.card_singleton] at hyR
  -- half flip: `wt(y) ≥ R - 1`
  have hyge : R - 1 ≤ weight y := by
    obtain ⟨b, hbC, hb1, hb2⟩ := half_flip C w5 y
    have hbw : b + w5 ∈ C := C.add_mem hbC hw5
    rcases zmod2_cases (b a) with hba | hba
    · have := hy1 (b + w5) hbw (by simp [hba, hw5a'])
      omega
    · have := hy1 b hbC hba
      omega
  -- `y` vanishes outside `T`
  have hyT : supp y ⊆ T := by
    intro j hj
    rw [mem_supp] at hj
    by_contra hjT
    obtain ⟨c, hcC, hca, hcj, hcw⟩ := hfive j hjT
    have h1 := hy1 c hcC (zmod2_eq_one_of_ne_zero hca)
    have hid := weight_add_add_ov y c
    rw [← dist_eq_weight] at hid
    have := ov_pos hj hcj
    omega
  have := Finset.card_le_card hyT
  rw [card_supp] at this
  omega

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
