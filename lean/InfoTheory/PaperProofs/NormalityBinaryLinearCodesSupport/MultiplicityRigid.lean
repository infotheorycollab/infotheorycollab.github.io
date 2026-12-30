import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Multiplicity

/-!
# Theorem 1(d): rigidity at `t = R - 1`

If `t = R - 1` and `i` is unacceptable, then every coordinate outside `T` is acceptable,
`n ≥ 3R + 4`, and if `n = 3R + 4` the coordinates split as `T ⊔ {j₀} ⊔ S ⊔ K` with
`|S| = |K| = R + 2`, and `C` is spanned by `1_{T ∪ S}` and the triples `e_{j₀} + e_j + e_{κ(j)}`
(`j ∈ S`, `κ : S → K` a bijection).  Hence `C` is unique up to a permutation of coordinates.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

theorem eq_ind_of_weight_one {x : Fin n → ZMod 2} {j : Fin n} (hw : weight x ≤ 1) (hj : x j ≠ 0) :
    x = ind {j} := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [ind, zmod2_eq_one_of_ne_zero hj]
  · simp only [ind, Finset.mem_singleton, hk, if_false]
    by_contra hxk
    have hsub : ({j, k} : Finset (Fin n)) ⊆ supp x := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simpa [mem_supp]
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hk), card_supp] at this
    omega

theorem weight_le_one_cases {x : Fin n → ZMod 2} (hw : weight x ≤ 1) :
    x = 0 ∨ ∃ k, x = ind {k} := by
  by_cases h : x = 0
  · exact Or.inl h
  · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
      by_contra h'; push Not at h'; exact h (funext h')
    exact Or.inr ⟨k, eq_ind_of_weight_one hw hk⟩

theorem ov_eq_of_supp {z y : Fin n → ZMod 2} (h : ∀ k, z k ≠ 0 → y k ≠ 0) :
    ov z y = weight z := by
  rw [ov, weight_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hz : z k = 0
  · simp [nz, hz]
  · simp [nz, hz, h k hz]

/-- Removing part of the support lowers the weight. -/
theorem weight_add_of_supp {z y : Fin n → ZMod 2} (h : ∀ k, z k ≠ 0 → y k ≠ 0) :
    weight (z + y) + weight z = weight y := by
  have h1 := weight_add_add_ov z y
  rw [ov_eq_of_supp h] at h1; omega

theorem ind_ne_zero_iff (P : Finset (Fin n)) (k : Fin n) : ind P k ≠ 0 ↔ k ∈ P := by
  by_cases hk : k ∈ P <;> simp [ind, hk]

theorem add3_cancel (a b c : Fin n → ZMod 2) : a + (b + (a + c)) = b + c := by
  funext k; simp only [Pi.add_apply]
  generalize a k = p; generalize b k = q; generalize c k = r; revert p q r; decide

theorem add4_cancel (a b c d : Fin n → ZMod 2) : a + (b + (a + c + d)) = c + d + b := by
  funext k; simp only [Pi.add_apply]
  generalize a k = p; generalize b k = q; generalize c k = r; generalize d k = s
  revert p q r s; decide

theorem add_ind_self (a : Fin n → ZMod 2) (j : Fin n) : a + ind {j} + ind {j} = a := add_add_cancel _ _

theorem ind_pair_add {j k : Fin n} (h : j ≠ k) : ind {j} + ind {k} = (ind {j, k} : Fin n → ZMod 2) := by
  funext l
  simp only [Pi.add_apply, ind, Finset.mem_singleton, Finset.mem_insert]
  by_cases hj : l = j <;> by_cases hk : l = k <;> simp_all

/-- **Theorem 1(d).** -/
theorem rigidity (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C) (i : Fin n)
    (ht : (repClass C i).card + 1 = coveringRadius C) (hN : ¬ Acceptable C i) :
    (∀ k, k ∉ repClass C i → Acceptable C k) ∧ 3 * coveringRadius C + 4 ≤ n ∧
    (n = 3 * coveringRadius C + 4 →
      ∃ (j₀ : Fin n) (S : Finset (Fin n)) (κ : Fin n → Fin n),
        S.card = coveringRadius C + 2 ∧ (S.image κ).card = coveringRadius C + 2 ∧
        Disjoint (repClass C i) S ∧ Disjoint (repClass C i) (S.image κ) ∧
        Disjoint S (S.image κ) ∧ j₀ ∉ repClass C i ∧ j₀ ∉ S ∧ j₀ ∉ S.image κ ∧
        repClass C i ∪ {j₀} ∪ S ∪ S.image κ = Finset.univ ∧
        C = Submodule.span (ZMod 2)
          (insert (ind (repClass C i ∪ S))
            (S.image fun j => ind {j₀} + ind {j} + ind {κ j}))) := by
  classical
  set R := coveringRadius C with hRdef
  set T := repClass C i with hTdef
  have hTc : T.card = (repClass C i).card := rfl
  have hRc : R = coveringRadius C := rfl
  have hiT := self_mem_repClass C i
  have hTpos : 1 ≤ T.card := Finset.card_pos.2 ⟨i, hiT⟩
  obtain ⟨w, hw, hwi⟩ := exists_one hC i
  obtain ⟨x, hxT, hxR, hx0, hx1⟩ := exists_witness C i T (repClass_const C i) hw hwi hN
  -- every codeword through `i` has weight `≥ 2R + 1`
  have hM : ∀ c ∈ C, c i = 1 → 2 * R + 1 ≤ weight c := by
    intro c hc hci
    by_contra hlt
    apply hN
    refine (normAt_le_half_flip C i T (repClass_const C i) hc hci).trans ?_
    exact_mod_cast (by omega)
  obtain ⟨c₁, hc₁, hc₁i, -, hc₁w⟩ := exists_light C i (exists_one hC i)
  have hc₁w' : weight c₁ = 2 * R + 1 := le_antisymm hc₁w (hM c₁ hc₁ hc₁i)
  -- the witness is a unit vector `e_{j₀}`
  have hxne : x ≠ 0 := by
    rintro rfl
    have := hx1 c₁ hc₁ hc₁i
    rw [← weight_eq_dist_zero, weight_eq_zero_iff.2 rfl] at this
    omega
  obtain ⟨j₀, hj₀⟩ : ∃ j, x j ≠ 0 := by
    by_contra h; push Not at h; exact hxne (funext h)
  have hxj : x = ind {j₀} := eq_ind_of_weight_one (by omega) hj₀
  have hj₀T : j₀ ∉ T := fun h => hj₀ (hxT j₀ h)
  have hW1 : ∀ c ∈ C, c i = 0 → 1 ≤ hammingDistVec (ind {j₀}) c := by
    intro c hc hci
    have := hx0 c hc hci
    rw [hxj, weight_ind_singleton] at this; exact this
  have hW2 : ∀ c ∈ C, c i = 1 → 2 * R + 1 ≤ hammingDistVec (ind {j₀}) c := by
    intro c hc hci
    have := hx1 c hc hci
    rw [hxj, weight_ind_singleton] at this; omega
  have hc₁T : ∀ k ∈ T, c₁ k = 1 := fun k hk => (repClass_const C i c₁ hc₁ k hk).trans hc₁i
  -- `S = supp c₁ \ T`
  set S := supp c₁ \ T with hS
  have hTsupp : T ⊆ supp c₁ := fun k hk => by rw [mem_supp, hc₁T k hk]; decide
  have hScard : S.card = R + 2 := by
    rw [hS, Finset.card_sdiff_of_subset hTsupp, card_supp]; omega
  have hmemS : ∀ j, j ∈ S ↔ c₁ j ≠ 0 ∧ j ∉ T := by
    intro j; simp [hS, mem_supp]
  have hj₀c : c₁ j₀ = 0 := by
    by_contra h
    have := hW2 c₁ hc₁ hc₁i
    rw [dist_eq_weight] at this
    have h2 := weight_add_of_supp (z := ind {j₀}) (y := c₁) (fun k hk => by
      rw [ind_ne_zero_iff, Finset.mem_singleton] at hk; subst hk; exact h)
    rw [weight_ind_singleton] at h2
    omega
  have hj₀S : j₀ ∉ S := fun h => ((hmemS j₀).1 h).1 hj₀c
  -- codewords near `e_{j₀} + e_j`
  have hnear : ∀ j, j ∉ T → j ≠ j₀ →
      ∃ c ∈ C, c i = 0 ∧ weight (ind {j₀} + ind {j} + c) ≤ 1 := by
    intro j hjT hjj₀
    have hJT : Disjoint ({j} : Finset (Fin n)) T := Finset.disjoint_singleton_left.2 hjT
    obtain ⟨c, hc, hci, hcd⟩ := forced_near C i T (repClass_const C i) hiT x hxT hx1 {j} hJT
      (by rw [hxj, weight_ind_singleton, Finset.card_singleton]; omega)
    refine ⟨c, hc, hci, ?_⟩
    rw [← dist_eq_weight, ← hxj]; omega
  have hC0T : ∀ c ∈ C, c i = 0 → ∀ k ∈ T, c k = 0 := fun c hc hci k hk =>
    (repClass_const C i c hc k hk).trans hci
  have hiS : ∀ j, j ∉ T → (ind {j} : Fin n → ZMod 2) i = 0 := by
    intro j hj; simp [ind, show i ≠ j from fun h => hj (h ▸ hiT)]
  have hrecover : ∀ a b c : Fin n → ZMod 2, c = a + b + (a + b + c) := by
    intro a b c; funext k; simp only [Pi.add_apply]
    generalize a k = p; generalize b k = q; generalize c k = r; revert p q r; decide
  have hswap : ∀ a b : Fin n → ZMod 2, a + b + a = b := by
    intro a b; funext k; simp only [Pi.add_apply]
    generalize a k = p; generalize b k = q; revert p q; decide
  -- near codewords are pairs or triples
  have hshape : ∀ j, j ∉ T → j ≠ j₀ → ∃ c ∈ C, c i = 0 ∧
      (c = ind {j₀} + ind {j} ∨ ∃ k, c = ind {j₀} + ind {j} + ind {k}) := by
    intro j hjT hjj₀
    obtain ⟨c, hc, hci, hcw⟩ := hnear j hjT hjj₀
    refine ⟨c, hc, hci, ?_⟩
    rcases weight_le_one_cases hcw with h0 | ⟨k, hk⟩
    · left; rw [hrecover (ind {j₀}) (ind {j}) c, h0, add_zero]
    · right; exact ⟨k, by rw [hrecover (ind {j₀}) (ind {j}) c, hk]⟩
  have hsingle : ∀ a b : Fin n, (ind {a} : Fin n → ZMod 2) b = if b = a then 1 else 0 := by
    intro a b; simp [ind]
  have hwt3 : ∀ a b c : Fin n, weight (ind {a} + ind {b} + ind {c} : Fin n → ZMod 2) ≤ 3 := by
    intro a b c
    have h1 := weight_add_le (ind {a} + ind {b} : Fin n → ZMod 2) (ind {c})
    have h2 := weight_add_le (ind {a} : Fin n → ZMod 2) (ind {b})
    simp only [weight_ind_singleton] at h1 h2; omega
  have hwt2 : ∀ a b : Fin n, weight (ind {a} + ind {b} : Fin n → ZMod 2) ≤ 2 := by
    intro a b
    have h2 := weight_add_le (ind {a} : Fin n → ZMod 2) (ind {b})
    simp only [weight_ind_singleton] at h2; omega
  -- `c₁ + e_j` (`j ∈ S`) is too light
  have hlight1 : ∀ j ∈ S, ind {j} ∈ C → False := by
    intro j hj hjC
    have hjT := ((hmemS j).1 hj).2
    have := hM (c₁ + ind {j}) (C.add_mem hc₁ hjC) (by rw [Pi.add_apply, hiS j hjT, add_zero]; exact hc₁i)
    have h2 := weight_add_of_supp (z := ind {j}) (y := c₁) (fun k hk => by
      rw [ind_ne_zero_iff, Finset.mem_singleton] at hk; subst hk; exact ((hmemS _).1 hj).1)
    rw [weight_ind_singleton, add_comm (ind {j}) c₁] at h2
    omega
  have hj₀C : ind {j₀} ∉ C := by
    intro h
    have := hW1 _ h (hiS j₀ hj₀T)
    rw [InfoTheory.Known.Certificates.NormalityBinaryLinearCodes.dist_self] at this; omega
  -- (d1) every outside coordinate is acceptable
  have hacc : ∀ k, k ∉ T → Acceptable C k := by
    intro k hkT
    by_cases hk : k = j₀
    · subst hk
      obtain ⟨j₁, hj₁⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      have hj₁T := ((hmemS j₁).1 hj₁).2
      have hj₁k : j₁ ≠ k := fun h => hj₀S (h ▸ hj₁)
      obtain ⟨c, hc, hci, hcs⟩ := hshape j₁ hj₁T hj₁k
      rcases hcs with rfl | ⟨l, rfl⟩
      · exact normAt_le_of_mem_weight_le_four C k hc (by simp [hsingle, Ne.symm hj₁k])
          (by have := hwt2 k j₁; omega)
      · by_cases hlk : l = k
        · subst hlk; rw [hswap] at hc; exact (hlight1 j₁ hj₁ hc).elim
        · exact normAt_le_of_mem_weight_le_four C k hc
            (by simp [hsingle, Ne.symm hj₁k, Ne.symm hlk]) (by have := hwt3 k j₁ l; omega)
    · obtain ⟨c, hc, hci, hcs⟩ := hshape k hkT hk
      rcases hcs with rfl | ⟨l, rfl⟩
      · exact normAt_le_of_mem_weight_le_four C k hc (by simp [hsingle, hk])
          (by have := hwt2 j₀ k; omega)
      · by_cases hlk : l = k
        · subst hlk; rw [add_ind_self] at hc; exact (hj₀C hc).elim
        · exact normAt_le_of_mem_weight_le_four C k hc
            (by simp [hsingle, hk, Ne.symm hlk]) (by have := hwt3 j₀ k l; omega)
  -- (d2) triples through `j₀` and each `j ∈ S`
  have htri : ∀ j ∈ S, ∃ k, k ≠ j₀ ∧ k ∉ T ∧ c₁ k = 0 ∧ ind {j₀} + ind {j} + ind {k} ∈ C := by
    intro j hj
    have hjT := ((hmemS j).1 hj).2
    have hjc := ((hmemS j).1 hj).1
    have hjj₀ : j ≠ j₀ := fun h => hj₀S (h ▸ hj)
    obtain ⟨c, hc, hci, hcs⟩ := hshape j hjT hjj₀
    rcases hcs with rfl | ⟨k, rfl⟩
    · exfalso
      have h1 := hW2 _ (C.add_mem hc₁ hc) (by simp [Pi.add_apply, hci, hc₁i])
      rw [dist_eq_weight, add3_cancel] at h1
      have h2 := weight_add_of_supp (z := ind {j}) (y := c₁) (fun k hk => by
        rw [ind_ne_zero_iff, Finset.mem_singleton] at hk; subst hk; exact hjc)
      rw [weight_ind_singleton, add_comm (ind {j}) c₁] at h2
      omega
    · have hkj₀ : k ≠ j₀ := by
        rintro rfl; rw [hswap] at hc; exact hlight1 j hj hc
      have hkj : k ≠ j := by
        rintro rfl; rw [add_ind_self] at hc; exact hj₀C hc
      have hck : (ind {j₀} + ind {j} + ind {k} : Fin n → ZMod 2) k = 1 := by
        simp [hsingle, hkj₀, hkj]
      have hkT : k ∉ T := fun hkT => by
        have := hC0T _ hc hci k hkT; rw [hck] at this; exact one_ne_zero this
      refine ⟨k, hkj₀, hkT, ?_, hc⟩
      by_contra hc₁k
      have h1 := hW2 _ (C.add_mem hc₁ hc) (by simp [Pi.add_apply, hci, hc₁i])
      rw [dist_eq_weight, add4_cancel, ind_pair_add (Ne.symm hkj)] at h1
      have h2 := weight_add_of_supp (z := ind {j, k}) (y := c₁) (fun l hl => by
        rw [ind_ne_zero_iff, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact hjc
        · exact hc₁k)
      rw [weight_ind, Finset.card_pair (Ne.symm hkj)] at h2
      omega
  set κ : Fin n → Fin n := fun j => if h : j ∈ S then Classical.choose (htri j h) else j with hκ
  have hκspec : ∀ j ∈ S, κ j ≠ j₀ ∧ κ j ∉ T ∧ c₁ (κ j) = 0 ∧
      ind {j₀} + ind {j} + ind {κ j} ∈ C := by
    intro j hj
    have := Classical.choose_spec (htri j hj)
    simp only [hκ, dif_pos hj]; exact this
  have hκinj : Set.InjOn κ S := by
    intro j hj j' hj' hjj'
    by_contra hne
    have hsum := C.add_mem (hκspec j hj).2.2.2 (hκspec j' hj').2.2.2
    have e : ind {j₀} + ind {j} + ind {κ j} + (ind {j₀} + ind {j'} + ind {κ j'}) =
        (ind {j} + ind {j'} : Fin n → ZMod 2) := by
      rw [← hjj']; funext l; simp only [Pi.add_apply]
      generalize (ind {j₀} : Fin n → ZMod 2) l = p; generalize (ind {j} : Fin n → ZMod 2) l = q
      generalize (ind {j'} : Fin n → ZMod 2) l = r
      generalize (ind {κ j} : Fin n → ZMod 2) l = s; revert p q r s; decide
    rw [e, ind_pair_add hne] at hsum
    have hjT := ((hmemS j).1 hj).2
    have hj'T := ((hmemS j').1 hj').2
    have hpi : (ind {j, j'} : Fin n → ZMod 2) i = 0 := by
      simp [ind, show i ≠ j from fun h => hjT (h ▸ hiT), show i ≠ j' from fun h => hj'T (h ▸ hiT)]
    have := hM (c₁ + ind {j, j'}) (C.add_mem hc₁ hsum) (by rw [Pi.add_apply, hpi, add_zero]; exact hc₁i)
    have h2 := weight_add_of_supp (z := ind {j, j'}) (y := c₁) (fun l hl => by
      rw [ind_ne_zero_iff, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact ((hmemS _).1 hj).1
      · exact ((hmemS _).1 hj').1)
    rw [weight_ind, Finset.card_pair hne, add_comm (ind {j, j'}) c₁] at h2
    omega
  set K := S.image κ with hK
  have hKcard : K.card = R + 2 := by rw [hK, Finset.card_image_of_injOn hκinj, hScard]
  have hmemK : ∀ k ∈ K, k ≠ j₀ ∧ k ∉ T ∧ c₁ k = 0 := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨(hκspec j hj).1, (hκspec j hj).2.1, (hκspec j hj).2.2.1⟩
  have hTS : Disjoint T S := by
    rw [Finset.disjoint_left]; intro k hk hkS; exact ((hmemS k).1 hkS).2 hk
  have hTK : Disjoint T K := by
    rw [Finset.disjoint_left]; intro k hk hkK; exact (hmemK k hkK).2.1 hk
  have hSK : Disjoint S K := by
    rw [Finset.disjoint_left]; intro k hkS hkK; exact ((hmemS k).1 hkS).1 (hmemK k hkK).2.2
  have hj₀K : j₀ ∉ K := fun h => (hmemK j₀ h).1 rfl
  have hunion : (T ∪ {j₀} ∪ S ∪ K).card = 3 * R + 4 := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_singleton, hScard, hKcard]
    · omega
    · exact Finset.disjoint_singleton_right.2 hj₀T
    · exact Finset.disjoint_union_left.2 ⟨hTS, Finset.disjoint_singleton_left.2 hj₀S⟩
    · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨hTK, Finset.disjoint_singleton_left.2 hj₀K⟩, hSK⟩
  have hn : 3 * R + 4 ≤ n := by
    have := Finset.card_le_univ (T ∪ {j₀} ∪ S ∪ K)
    rw [hunion, Fintype.card_fin] at this; exact this
  refine ⟨hacc, hn, fun hneq => ⟨j₀, S, κ, hScard, hKcard, hTS, hTK, hSK, hj₀T, hj₀S, hj₀K, ?_⟩⟩
  have huniv : T ∪ {j₀} ∪ S ∪ K = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hunion, Fintype.card_fin, hneq])
  refine ⟨huniv, ?_⟩
  -- (d3) the code is spanned by `c₁ = 1_{T ∪ S}` and the triples
  have hc₁ind : c₁ = ind (T ∪ S) := by
    funext k
    by_cases hk : k ∈ T ∪ S
    · rw [show ind (T ∪ S) k = 1 by simp [ind, hk]]
      rcases Finset.mem_union.1 hk with hkT | hkS
      · exact hc₁T k hkT
      · exact zmod2_eq_one_of_ne_zero ((hmemS k).1 hkS).1
    · rw [show ind (T ∪ S) k = 0 by simp [ind, hk]]
      by_contra h
      apply hk
      by_cases hkT : k ∈ T
      · exact Finset.mem_union_left _ hkT
      · exact Finset.mem_union_right _ ((hmemS k).2 ⟨h, hkT⟩)
  rw [← hc₁ind]
  set tri : Fin n → Fin n → ZMod 2 := fun j => ind {j₀} + ind {j} + ind {κ j} with htri_def
  apply le_antisymm
  · intro c hc
    set c' := c + (if c i = 0 then 0 else c₁) with hc'
    have hc'C : c' ∈ C := C.add_mem hc (by split_ifs; exact C.zero_mem; exact hc₁)
    have hc'i : c' i = 0 := by
      rcases zmod2_cases (c i) with h | h
      · simp [hc', h]
      · simp [hc', h, hc₁i]; decide
    set G := S.filter fun j => c' (κ j) ≠ 0 with hG
    set c'' := c' + ∑ j ∈ G, tri j with hc''
    have htriC : ∀ j ∈ S, tri j ∈ C := fun j hj => (hκspec j hj).2.2.2
    have hc''C : c'' ∈ C := C.add_mem hc'C (Submodule.sum_mem _ fun j hj =>
      htriC j (Finset.mem_filter.1 hj).1)
    have htri_i : ∀ j ∈ S, tri j i = 0 := fun j hj => hC0T _ (htriC j hj)
      (by
        have hj0 := hiS j₀ hj₀T
        have hj1 := hiS j ((hmemS j).1 hj).2
        have hj2 := hiS (κ j) (hκspec j hj).2.1
        simp only [htri_def, Pi.add_apply, hj0, hj1, hj2]; decide) i hiT
    have htriκ : ∀ j ∈ S, ∀ j' ∈ S, tri j' (κ j) = if j' = j then 1 else 0 := by
      intro j hj j' hj'
      have h1 : κ j ≠ j₀ := (hκspec j hj).1
      have h2 : κ j ≠ j' := fun h => ((hmemS j').1 hj').1 (h ▸ (hκspec j hj).2.2.1)
      by_cases hjj : j' = j
      · subst hjj; simp [htri_def, hsingle, h1, h2]
      · have h3 : κ j ≠ κ j' := fun h => hjj (hκinj hj' hj h.symm)
        simp [htri_def, hsingle, h1, h2, h3, hjj]
    have hc''i : c'' i = 0 := by
      rw [hc'', Pi.add_apply, Finset.sum_apply, hc'i, zero_add]
      exact Finset.sum_eq_zero fun j hj => htri_i j (Finset.mem_filter.1 hj).1
    have hc''T : ∀ k ∈ T, c'' k = 0 := fun k hk => hC0T c'' hc''C hc''i k hk
    have hc''K : ∀ j ∈ S, c'' (κ j) = 0 := by
      intro j hj
      rw [hc'', Pi.add_apply, Finset.sum_apply,
        Finset.sum_congr rfl fun j' hj' => htriκ j hj j' (Finset.mem_filter.1 hj').1,
        Finset.sum_ite_eq']
      by_cases h : c' (κ j) = 0
      · have : j ∉ G := by simp [hG, h]
        simp [this, h]
      · have : j ∈ G := by simp [hG, hj, h]
        rw [if_pos this, zmod2_eq_one_of_ne_zero h]; decide
    have hc''supp : ∀ k, c'' k ≠ 0 → k = j₀ ∨ k ∈ S := by
      intro k hk
      have : k ∈ T ∪ {j₀} ∪ S ∪ K := huniv ▸ Finset.mem_univ k
      simp only [Finset.mem_union, Finset.mem_singleton] at this
      rcases this with ((hkT | rfl) | hkS) | hkK
      · exact absurd (hc''T k hkT) hk
      · exact Or.inl rfl
      · exact Or.inr hkS
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hkK
        exact absurd (hc''K j hj) hk
    have hc''0 : c'' = 0 := by
      by_contra hne
      by_cases hj₀'' : c'' j₀ = 0
      · -- `c'' ⊆ S`: then `c₁ + c''` is too light
        have hsub : ∀ k, c'' k ≠ 0 → c₁ k ≠ 0 := by
          intro k hk
          rcases hc''supp k hk with rfl | hkS
          · exact absurd hj₀'' hk
          · exact ((hmemS k).1 hkS).1
        have h2 := weight_add_of_supp hsub
        obtain ⟨k, hk⟩ : ∃ k, c'' k ≠ 0 := by
          by_contra h; push Not at h; exact hne (funext h)
        have hpos := weight_pos_of_ne hk
        have := hM (c'' + c₁) (C.add_mem hc''C hc₁) (by rw [Pi.add_apply, hc''i, hc₁i]; decide)
        omega
      · by_cases hx'' : c'' = ind {j₀}
        · exact hj₀C (hx'' ▸ hc''C)
        · set z := c'' + ind {j₀} with hz
          have hzsub : ∀ k, z k ≠ 0 → c₁ k ≠ 0 := by
            intro k hk
            by_cases hkj : k = j₀
            · subst hkj
              exfalso; apply hk
              simp [hz, hsingle, zmod2_eq_one_of_ne_zero hj₀'']; decide
            · have : c'' k ≠ 0 := by simpa [hz, hsingle, hkj] using hk
              rcases hc''supp k this with rfl | hkS
              · exact absurd rfl hkj
              · exact ((hmemS k).1 hkS).1
          obtain ⟨k, hk⟩ : ∃ k, z k ≠ 0 := by
            by_contra h; push Not at h
            apply hx''
            have hz0 : z = 0 := funext h
            rw [hz] at hz0
            funext l; have := congrFun hz0 l
            simp only [Pi.add_apply, Pi.zero_apply] at this
            generalize c'' l = p at this ⊢; generalize (ind {j₀} : Fin n → ZMod 2) l = q at this ⊢
            revert p q; decide
          have hpos := weight_pos_of_ne hk
          have h2 := weight_add_of_supp hzsub
          have h1 := hW2 (c₁ + c'') (C.add_mem hc₁ hc''C) (by rw [Pi.add_apply, hc''i, hc₁i]; decide)
          have e : ind {j₀} + (c₁ + c'') = z + c₁ := by
            rw [hz]; funext l; simp only [Pi.add_apply]
            generalize c'' l = p; generalize (ind {j₀} : Fin n → ZMod 2) l = q
            generalize c₁ l = r; revert p q r; decide
          rw [dist_eq_weight, e] at h1
          omega
    -- reassemble `c`
    have hmemspan : ∀ j ∈ S, tri j ∈ Submodule.span (ZMod 2)
        (insert c₁ (S.image fun j => ind {j₀} + ind {j} + ind {κ j})) := fun j hj =>
      Submodule.subset_span (Set.mem_insert_of_mem _ (Finset.mem_coe.2
        (Finset.mem_image.2 ⟨j, hj, rfl⟩)))
    have hc₁span : c₁ ∈ Submodule.span (ZMod 2)
        (insert c₁ (S.image fun j => ind {j₀} + ind {j} + ind {κ j})) :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hcexp : c = (∑ j ∈ G, tri j) + (if c i = 0 then 0 else c₁) := by
      have h1 : c' = ∑ j ∈ G, tri j := by
        have := hc''0; rw [hc''] at this
        funext l; have := congrFun this l
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        generalize c' l = p at this ⊢; generalize (∑ j ∈ G, tri j) l = q at this ⊢
        revert p q; decide
      rw [← h1, hc']; funext l; simp only [Pi.add_apply]
      generalize c l = p; generalize (if c i = 0 then 0 else c₁) l = q; revert p q; decide
    rw [hcexp]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j hj =>
      hmemspan j (Finset.mem_filter.1 hj).1) ?_
    split_ifs
    · exact Submodule.zero_mem _
    · exact hc₁span
  · rw [Submodule.span_le]
    intro v hv
    rcases Set.mem_insert_iff.1 hv with rfl | hv
    · exact hc₁
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      exact (hκspec j hj).2.2.2

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
