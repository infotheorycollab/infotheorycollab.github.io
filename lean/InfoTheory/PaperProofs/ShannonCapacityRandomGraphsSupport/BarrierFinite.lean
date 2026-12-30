import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Exclusion
import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Density
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# Finite ingredients of the Reed–Solomon barrier
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

/-- Reed–Solomon evaluation words over the field with `2^e` elements. -/
theorem exists_mds {e k d : ℕ} (he : e ≠ 0) (hk : k ≤ 2 ^ e) (hd : d ≤ k) :
    ∃ W : Finset (Fin k → Fin (2 ^ e)), W.card = (2 ^ e) ^ d ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → (Finset.univ.filter fun i => x i = y i).card < d := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 e
  haveI : Finite K := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [GaloisField.card 2 e he]; positivity
  haveI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 e he
  let φ : K ≃ Fin (2 ^ e) := Fintype.equivFinOfCardEq hcard
  let α : Fin k → K := fun i => φ.symm (Fin.castLE hk i)
  have hα : Function.Injective α := φ.symm.injective.comp (Fin.castLE_injective hk)
  let f : (Fin d → K) → Polynomial K := fun c => ((Polynomial.degreeLTEquiv K d).symm c).1
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Polynomial.degreeLTEquiv K d).symm.injective
  have hdeg : ∀ c, (f c).degree < d := fun c =>
    Polynomial.mem_degreeLT.1 ((Polynomial.degreeLTEquiv K d).symm c).2
  let w : (Fin d → K) → Fin k → Fin (2 ^ e) := fun c i => φ ((f c).eval (α i))
  have hagree : ∀ c c', d ≤ (Finset.univ.filter fun i => w c i = w c' i).card → c = c' := by
    intro c c' h
    apply hf
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq
      (Finset.univ.filter fun i => w c i = w c' i) (v := α) (hα.injOn) ?_ ?_ ?_
    · exact lt_of_lt_of_le (hdeg c) (by exact_mod_cast h)
    · exact lt_of_lt_of_le (hdeg c') (by exact_mod_cast h)
    · intro i hi
      exact φ.injective (Finset.mem_filter.1 hi).2
  have hw : Function.Injective w := fun c c' h => hagree c c' (by
    rw [h]; simpa using hd)
  refine ⟨Finset.univ.image w, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fun, hcard,
      Fintype.card_fin]
  · intro x hx y hy hxy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hy
    by_contra! h
    exact hxy (by rw [hagree c c' h])

section mds
variable {k T d : ℕ} {W : Finset (Fin k → Fin T)}

/-- Words prescribed on `S` are determined by `d - |S|` further coordinates. -/
lemma mds_fiber (hW : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → (Finset.univ.filter fun i => x i = y i).card < d)
    (hd : d ≤ k) (S : Finset (Fin k)) (hS : S.card ≤ d) (u : Fin k → Fin T) :
    (W.filter fun x => ∀ s ∈ S, x s = u s).card ≤ T ^ (d - S.card) := by
  classical
  obtain ⟨S', hSS', hS'⟩ := Finset.exists_superset_card_eq hS (by simpa using hd)
  have hc : (S' \ S).card = d - S.card := by rw [Finset.card_sdiff_of_subset hSS', hS']
  have h : (W.filter fun x => ∀ s ∈ S, x s = u s).card ≤
      (Finset.univ : Finset ((S' \ S : Finset (Fin k)) → Fin T)).card := by
    refine Finset.card_le_card_of_injOn (fun x i => x i.1) (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    obtain ⟨hxW, hx⟩ := Finset.mem_filter.1 hx
    obtain ⟨hyW, hy⟩ := Finset.mem_filter.1 hy
    by_contra hne
    have h1 := hW x hxW y hyW hne
    have h2 : S' ⊆ Finset.univ.filter fun i => x i = y i := by
      intro i hi
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_cases his : i ∈ S
      · rw [hx i his, hy i his]
      · exact congrFun hxy ⟨i, Finset.mem_sdiff.2 ⟨hi, his⟩⟩
    have := Finset.card_le_card h2
    omega
  refine h.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hc]

/-- Few words repeat a letter in two given coordinates. -/
lemma mds_coincide (hW : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      (Finset.univ.filter fun i => x i = y i).card < d)
    (hd1 : 2 ≤ d) (hd : d ≤ k) {i j : Fin k} (hij : i ≠ j) :
    (W.filter fun x => x i = x j).card ≤ T ^ (d - 1) := by
  classical
  have hb : ({i} : Finset (Fin k)) ⊆ Finset.univ.erase j := by
    intro a ha; rw [Finset.mem_singleton] at ha; subst ha
    exact Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩
  obtain ⟨S', h1, h2, hS'⟩ := Finset.exists_subsuperset_card_eq (n := d - 1) hb (by simp; omega)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp; omega)
  have hiS : i ∈ S' := h1 (Finset.mem_singleton_self _)
  have hjS : j ∉ S' := fun h => Finset.notMem_erase j _ (h2 h)
  have h : (W.filter fun x => x i = x j).card ≤ (Finset.univ : Finset (S' → Fin T)).card := by
    refine Finset.card_le_card_of_injOn (fun x a => x a.1) (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    obtain ⟨hxW, hx⟩ := Finset.mem_filter.1 hx
    obtain ⟨hyW, hy⟩ := Finset.mem_filter.1 hy
    by_contra hne
    have h3 := hW x hxW y hyW hne
    have h4 : insert j S' ⊆ Finset.univ.filter fun i => x i = y i := by
      intro a ha
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rw [← hx, ← hy]; exact congrFun hxy ⟨i, hiS⟩
      · exact congrFun hxy ⟨a, ha⟩
    have := Finset.card_le_card h4
    rw [Finset.card_insert_of_notMem hjS] at this
    omega
  refine h.trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hS']

/-- At least half of the code has pairwise distinct entries. -/
lemma mds_injective_words (hWc : W.card = T ^ d)
    (hW : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → (Finset.univ.filter fun i => x i = y i).card < d)
    (hd1 : 2 ≤ d) (hd : d ≤ k) (hT : k ^ 2 ≤ T) :
    T ^ d ≤ 2 * (W.filter fun x => Function.Injective x).card := by
  classical
  have h1 : W.filter (fun x => ¬ Function.Injective x) ⊆
      (rowPairs k).biUnion fun a => W.filter fun x => x a.1 = x a.2 := by
    intro x hx
    obtain ⟨hxW, hx⟩ := Finset.mem_filter.1 hx
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨i, j, hxij, hij⟩ := hx
    rcases lt_or_gt_of_ne hij with h | h
    · exact Finset.mem_biUnion.2 ⟨(i, j), by simpa [rowPairs] using h,
        Finset.mem_filter.2 ⟨hxW, hxij⟩⟩
    · exact Finset.mem_biUnion.2 ⟨(j, i), by simpa [rowPairs] using h,
        Finset.mem_filter.2 ⟨hxW, hxij.symm⟩⟩
  have h2 : (W.filter fun x => ¬ Function.Injective x).card ≤ (rowPairs k).card * T ^ (d - 1) := by
    refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ fun a ha => ?_)
    exact mds_coincide hW hd1 hd (by
      have : a.1 < a.2 := by simpa [rowPairs] using ha
      exact this.ne)
  have h3 : 2 * (rowPairs k).card ≤ k ^ 2 := by
    have := card_rowPairs k
    have h4 : (2 : ℝ) * (rowPairs k).card ≤ (k : ℝ) ^ 2 := by
      rw [this]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast h4
  have h5 := Finset.card_filter_add_card_filter_not (s := W) fun x => Function.Injective x
  rw [hWc] at h5
  have h6 : T ^ d = T * T ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h7 : 2 * (rowPairs k).card * T ^ (d - 1) ≤ T * T ^ (d - 1) :=
    Nat.mul_le_mul_right _ (h3.trans hT)
  have h8 : 2 * ((rowPairs k).card * T ^ (d - 1)) = 2 * (rowPairs k).card * T ^ (d - 1) := by ring
  omega

end mds

section random_subset
variable {β : Type*} [DecidableEq β]

lemma choose_mul_pow_le {b N : ℕ} (h : b ≤ N) (u : ℕ) :
    b.choose u * N ^ u ≤ N.choose u * b ^ u := by
  have h1 : b.descFactorial u * N ^ u ≤ N.descFactorial u * b ^ u := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have h2 : (b - u) * N ≤ (N - u) * b := by
        rcases Nat.le_total b u with hb | hb
        · simp [Nat.sub_eq_zero_of_le hb]
        · zify [hb, hb.trans h]
          nlinarith [(by exact_mod_cast h : (b : ℤ) ≤ N), (Nat.cast_nonneg u : (0 : ℤ) ≤ u)]
      calc _ = (b - u) * N * (b.descFactorial u * N ^ u) := by ring
        _ ≤ (N - u) * b * (N.descFactorial u * b ^ u) := Nat.mul_le_mul h2 ih
        _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_assoc] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos u)

/-- A set of prescribed size that meets every member of a family in few points. -/
theorem exists_subset_small_inter (P : Finset β) {M : ℕ} (hM : M ≤ P.card) {J : Type*}
    (I : Finset J) (B : J → Finset β) (hB : ∀ i ∈ I, B i ⊆ P) (u : J → ℕ)
    (hu : ∀ i ∈ I, 1 ≤ u i)
    (hr : ∀ i ∈ I, 2 * Real.exp 1 * M * (B i).card ≤ u i * P.card)
    (hI : ∀ i ∈ I, (I.card : ℝ) < 2 ^ u i) :
    ∃ A ⊆ P, A.card = M ∧ ∀ i ∈ I, (A ∩ B i).card < u i := by
  classical
  by_contra! hcon
  have hpos : (0 : ℝ) < P.card.choose M := by exact_mod_cast Nat.choose_pos hM
  have hIne : I.Nonempty := by
    obtain ⟨A, hA⟩ := Finset.powersetCard_nonempty.2 hM
    obtain ⟨hAP, hAc⟩ := Finset.mem_powersetCard.1 hA
    obtain ⟨i, hi, -⟩ := hcon A hAP hAc
    exact ⟨i, hi⟩
  have hbad : ∀ i ∈ I, (((P.powersetCard M).filter fun A => u i ≤ (A ∩ B i).card).card : ℝ) ≤
      P.card.choose M / 2 ^ u i := by
    intro i hi
    by_cases huM : u i ≤ M
    swap
    · have : ((P.powersetCard M).filter fun A => u i ≤ (A ∩ B i).card) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A hA h
        have h1 := (Finset.mem_powersetCard.1 hA).2
        have h2 := Finset.card_le_card (Finset.inter_subset_left : A ∩ B i ⊆ A)
        omega
      rw [this]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    have h1 : ((P.powersetCard M).filter fun A => u i ≤ (A ∩ B i).card) ⊆
        ((B i).powersetCard (u i)).biUnion fun B' => (P.powersetCard M).filter fun A => B' ⊆ A := by
      intro A hA
      obtain ⟨hA, hc⟩ := Finset.mem_filter.1 hA
      obtain ⟨B', hB', hBc⟩ := Finset.exists_subset_card_eq hc
      exact Finset.mem_biUnion.2 ⟨B', Finset.mem_powersetCard.2
        ⟨hB'.trans Finset.inter_subset_right, hBc⟩,
        Finset.mem_filter.2 ⟨hA, hB'.trans Finset.inter_subset_left⟩⟩
    have h2 : ∀ B' ∈ (B i).powersetCard (u i),
        ((P.powersetCard M).filter fun A => B' ⊆ A).card ≤ (P.card - u i).choose (M - u i) := by
      intro B' hB'
      obtain ⟨hB'1, hB'2⟩ := Finset.mem_powersetCard.1 hB'
      have hBP : B' ⊆ P := hB'1.trans (hB i hi)
      rw [← hB'2, ← Finset.card_sdiff_of_subset hBP, ← Finset.card_powersetCard]
      refine Finset.card_le_card_of_injOn (fun A => A \ B') ?_ ?_
      · intro A hA
        obtain ⟨hA, hBA⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hA)
        obtain ⟨hAP, hAc⟩ := Finset.mem_powersetCard.1 hA
        exact Finset.mem_coe.2 (Finset.mem_powersetCard.2
          ⟨Finset.sdiff_subset_sdiff hAP (le_refl _), by
            rw [Finset.card_sdiff_of_subset hBA, hAc]⟩)
      · intro A hA A' hA' h
        have e1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).2
        have e2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hA')).2
        dsimp only at h
        rw [← Finset.sdiff_union_of_subset e1, ← Finset.sdiff_union_of_subset e2, h]
    have h3 : (((P.powersetCard M).filter fun A => u i ≤ (A ∩ B i).card).card : ℝ) ≤
        (B i).card.choose (u i) * (P.card - u i).choose (M - u i) := by
      have := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ h2)
      rw [Finset.card_powersetCard] at this
      exact_mod_cast this
    refine h3.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hPc : u i ≤ P.card := huM.trans hM
    have hcm : (P.card.choose M : ℝ) * M.choose (u i) =
        P.card.choose (u i) * (P.card - u i).choose (M - u i) := by
      exact_mod_cast Nat.choose_mul huM
    have hPu : (0 : ℝ) < P.card.choose (u i) := by exact_mod_cast Nat.choose_pos hPc
    have hP0 : (0 : ℝ) < P.card := by
      have := hu i hi
      exact_mod_cast (by omega : 0 < P.card)
    have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu i hi
    have hkey : ((B i).card.choose (u i) : ℝ) * M.choose (u i) * 2 ^ u i ≤
        P.card.choose (u i) := by
      have e1 : ((B i).card.choose (u i) : ℝ) * (P.card : ℝ) ^ u i ≤
          P.card.choose (u i) * ((B i).card : ℝ) ^ u i := by
        exact_mod_cast choose_mul_pow_le (Finset.card_le_card (hB i hi)) (u i)
      have e2 : (M.choose (u i) : ℝ) * (u i : ℝ) ^ u i ≤ (Real.exp 1 * M) ^ u i := by
        have e3 : (M.choose (u i) : ℝ) ≤ (M : ℝ) ^ u i / (u i).factorial :=
          Nat.choose_le_pow_div _ _
        have e4 : (u i : ℝ) ^ u i / (u i).factorial ≤ Real.exp (u i) :=
          Real.pow_div_factorial_le_exp _ hu0.le _
        have e5 : Real.exp (u i) = Real.exp 1 ^ u i := by rw [← Real.exp_nat_mul, mul_one]
        rw [e5] at e4
        calc _ ≤ (M : ℝ) ^ u i / (u i).factorial * (u i : ℝ) ^ u i := by gcongr
          _ = (M : ℝ) ^ u i * ((u i : ℝ) ^ u i / (u i).factorial) := by ring
          _ ≤ (M : ℝ) ^ u i * Real.exp 1 ^ u i := by gcongr
          _ = _ := by rw [mul_pow, mul_comm]
      have e6 : (2 * Real.exp 1 * M * (B i).card) ^ u i ≤ (u i * P.card : ℝ) ^ u i :=
        pow_le_pow_left₀ (by positivity) (hr i hi) _
      have hD : (0 : ℝ) < (P.card : ℝ) ^ u i * (u i : ℝ) ^ u i := by positivity
      refine le_of_mul_le_mul_right ?_ hD
      calc _ = ((B i).card.choose (u i) * (P.card : ℝ) ^ u i) *
            (M.choose (u i) * (u i : ℝ) ^ u i) * 2 ^ u i := by ring
        _ ≤ (P.card.choose (u i) * ((B i).card : ℝ) ^ u i) * (Real.exp 1 * M) ^ u i * 2 ^ u i := by
            gcongr
        _ = P.card.choose (u i) * (2 * Real.exp 1 * M * (B i).card) ^ u i := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
        _ ≤ P.card.choose (u i) * (u i * P.card : ℝ) ^ u i := by gcongr
        _ = _ := by rw [mul_pow]; ring
    refine le_of_mul_le_mul_right ?_ hPu
    calc _ = ((B i).card.choose (u i) : ℝ) * 2 ^ u i *
          (P.card.choose (u i) * (P.card - u i).choose (M - u i)) := by ring
      _ = P.card.choose M * ((B i).card.choose (u i) * M.choose (u i) * 2 ^ u i) := by
          rw [← hcm]; ring
      _ ≤ _ := by gcongr
  have hcover : P.powersetCard M ⊆
      I.biUnion fun i => (P.powersetCard M).filter fun A => u i ≤ (A ∩ B i).card := by
    intro A hA
    obtain ⟨hAP, hAc⟩ := Finset.mem_powersetCard.1 hA
    obtain ⟨i, hi, h⟩ := hcon A hAP hAc
    exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨hA, h⟩⟩
  have h1 : (P.card.choose M : ℝ) ≤ ∑ i ∈ I, (P.card.choose M : ℝ) / 2 ^ u i := by
    have h2 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [Finset.card_powersetCard] at h2
    refine (Nat.cast_le (α := ℝ).2 h2).trans ?_
    push_cast
    exact Finset.sum_le_sum hbad
  have hI0 : (0 : ℝ) < I.card := by exact_mod_cast hIne.card_pos
  have h2 : ∑ i ∈ I, (P.card.choose M : ℝ) / 2 ^ u i < ∑ _i ∈ I, (P.card.choose M : ℝ) / I.card :=
    Finset.sum_lt_sum_of_nonempty hIne fun i hi =>
      div_lt_div_of_pos_left hpos hI0 (hI i hi)
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hI0.ne'] at h2
  linarith

end random_subset

section incidence
variable {N k m d T : ℕ}

/-- Two far-apart words with distinct entries query many vertex pairs. -/
lemma card_query_ge {x y : Fin k → Fin N} (hx : Function.Injective x)
    (hxy : (Finset.univ.filter fun i => x i = y i).card < d) (hd : 4 * d ≤ 3 * k) :
    k ≤ 8 * (query x y).card := by
  classical
  have h1 : (Finset.univ.filter fun i => x i ≠ y i).card ≤ 2 * (query x y).card := by
    refine Finset.card_le_mul_card_image (f := fun i => s(x i, y i)) _ 2 fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : ((Finset.univ.filter fun i => x i ≠ y i).filter fun i => s(x i, y i) = s(a, b)) ⊆
          (Finset.univ.filter fun i => x i = a) ∪ Finset.univ.filter fun i => x i = b := by
        intro i hi
        rcases Sym2.eq_iff.1 (Finset.mem_filter.1 hi).2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1⟩)
      have hone : ∀ c, (Finset.univ.filter fun i => x i = c).card ≤ 1 := fun c =>
        Finset.card_le_one.2 fun i hi j hj => hx
          ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := hone a
      have h3 := hone b
      omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    fun i => x i = y i
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (Finset.univ.filter fun i => ¬ x i = y i).card =
    (Finset.univ.filter fun i => x i ≠ y i).card := rfl
  omega

/-- Lower bound for `Δ` by counting incidences of queried pairs. -/
theorem delta_lower (X : Finset (Fin N)) (hT : X.card = T) (hT0 : 0 < T)
    (U : Fin m → Fin k → Fin N) (hUX : ∀ i t, U i t ∈ X) (hUi : ∀ i, Function.Injective (U i))
    (hUd : ∀ i j, i ≠ j → (Finset.univ.filter fun t => U i t = U j t).card < d)
    (hd : 4 * d ≤ 3 * k) :
    (1 / 2 : ℝ) ^ (2 * k) * (((rowPairs m).card : ℝ) ^ 2 * k ^ 2 / (32 * T ^ 2) -
      (rowPairs m).card * k) ≤ deltaJ (1 / 2) U := by
  classical
  set E : Fin m × Fin m → Finset (Sym2 (Fin N)) := fun a => query (U a.1) (U a.2) with hE
  set P : ℝ := ((rowPairs m).card : ℝ) with hP
  have hEX : ∀ a, E a ⊆ pairsIn X := by
    intro a e he
    obtain ⟨t, ht, rfl⟩ := mem_query.1 he
    exact mem_pairsIn.2 ⟨hUX _ _, hUX _ _, ht⟩
  have hEle : ∀ a, ((E a).card : ℝ) ≤ k := fun a => by exact_mod_cast card_query_le _ _
  have hEge : ∀ a ∈ rowPairs m, (k : ℝ) / 8 ≤ (E a).card := by
    intro a ha
    have hne : a.1 ≠ a.2 := by
      have : a.1 < a.2 := by simpa [rowPairs] using ha
      exact this.ne
    have h := card_query_ge (hUi a.1) (hUd _ _ hne) hd
    have h' : (k : ℝ) ≤ 8 * (E a).card := by exact_mod_cast h
    linarith
  set I : ℝ := ∑ a ∈ rowPairs m, ((E a).card : ℝ) with hI
  have hI1 : I ≤ P * k := by
    refine (Finset.sum_le_sum fun a _ => hEle a).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hI2 : P * (k / 8) ≤ I := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hEge)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hinter : ∀ a b, ((E a ∩ E b).card : ℝ) =
      ∑ e ∈ pairsIn X, ind (e ∈ E a) * ind (e ∈ E b) := by
    intro a b
    have : E a ∩ E b = (pairsIn X).filter fun e => e ∈ E a ∧ e ∈ E b := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun h => ⟨hEX a h.1, h⟩, fun h => h.2⟩
    rw [this, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← ind_and]; unfold ind; congr
  set dg : Sym2 (Fin N) → ℝ := fun e => ∑ a ∈ rowPairs m, ind (e ∈ E a) with hdg
  have hsumd : ∑ e ∈ pairsIn X, dg e = I := by
    rw [hdg, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hinter a a
    rw [Finset.inter_self] at this
    rw [this]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ E a <;> simp [ind, h]
  have hall : ∑ a ∈ rowPairs m, ∑ b ∈ rowPairs m, ((E a ∩ E b).card : ℝ) =
      ∑ e ∈ pairsIn X, dg e ^ 2 := by
    simp only [hinter]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sq, hdg, Finset.sum_mul_sum]
  have hCS : I ^ 2 ≤ (pairsIn X).card * ∑ e ∈ pairsIn X, dg e ^ 2 := by
    rw [← hsumd]; exact sq_sum_le_card_mul_sum_sq
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hpc : ((pairsIn X).card : ℝ) ≤ T ^ 2 / 2 := by
    rw [card_pairsIn, hT]; nlinarith
  have hsq : 0 ≤ ∑ e ∈ pairsIn X, dg e ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hlow : P ^ 2 * k ^ 2 / (32 * T ^ 2) ≤ ∑ e ∈ pairsIn X, dg e ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (P * (k / 8)) ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ (by positivity) hI2 2
    have h2 := mul_le_mul_of_nonneg_right hpc hsq
    nlinarith
  have hdiag : ∑ a ∈ rowPairs m, ∑ b ∈ rowPairs m, ind (a ≠ b) * ((E a ∩ E b).card : ℝ) =
      ∑ e ∈ pairsIn X, dg e ^ 2 - I := by
    rw [← hall, hI, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h1 : ∀ b ∈ rowPairs m, ind (a ≠ b) * ((E a ∩ E b).card : ℝ) =
        ((E a ∩ E b).card : ℝ) - if a = b then ((E a).card : ℝ) else 0 := by
      intro b _
      by_cases h : a = b
      · subst h; rw [ind_false fun h => h rfl]; simp
      · rw [ind_true h]; simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left ha]
  have hDelta : (1 / 2 : ℝ) ^ (2 * k) * ∑ a ∈ rowPairs m, ∑ b ∈ rowPairs m,
      ind (a ≠ b) * ((E a ∩ E b).card : ℝ) ≤ deltaJ (1 / 2) U := by
    unfold deltaJ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hov : (E a ∩ E b).card = overlap U a b := rfl
    rw [hov]
    by_cases h : a ≠ b ∧ 0 < overlap U a b
    · rw [ind_true h, ind_true h.1, one_mul, one_mul]
      have hle := overlap_le U a b
      have h1 : (overlap U a b : ℝ) ≤ 2 ^ overlap U a b := by
        exact_mod_cast Nat.lt_two_pow_self.le
      have h2 : (1 / 2 : ℝ) ^ (2 * k - overlap U a b) =
          (1 / 2) ^ (2 * k) * 2 ^ overlap U a b := by
        have h3 : (1 / 2 : ℝ) ^ (2 * k) =
            (1 / 2) ^ (2 * k - overlap U a b) * (1 / 2) ^ overlap U a b := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [h3, mul_assoc, ← mul_pow]; norm_num
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · have h0 : ind (a ≠ b) * (overlap U a b : ℝ) = 0 := by
        by_cases hab : a ≠ b
        · have : overlap U a b = 0 := by
            by_contra h0; exact h ⟨hab, Nat.pos_of_ne_zero h0⟩
          rw [this]; simp
        · rw [ind_false hab, zero_mul]
      rw [h0, ind_false h]; simp
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hDelta
  rw [hdiag]; linarith

end incidence

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
