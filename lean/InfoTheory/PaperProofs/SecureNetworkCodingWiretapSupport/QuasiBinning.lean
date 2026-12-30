import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.Model
import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.Bridge.ContinuityAndShearer

/-!
# Lemma 2: Quasi-Uniform Type Classes and Random Binning `ℓ_1` Bound

Formalizes Lemma 2 (`lem:quasi-bin`, Appendix A) of
*Secure Network Coding for General Wiretap Collections*:
1. **Part 1 (Quasi-uniform exact joint type classes):** For a rational-valued joint distribution `P'`
   (common denominator `D₀`) on a finite product alphabet `∏_{i : Fin m} α i`, and `t = q * D₀ > 0`,
   the uniform distribution `Q^{(t)}` on the exact joint type class `T_{P'}^t` has uniform marginals
   `Q_A^{(t)}` on `T_{P'_A}^t`, satisfies
   `t H(P'_A) - |X_A| log₂(t + 1) ≤ H(Q_A^{(t)}) ≤ t H(P'_A)`,
   and every `g ∈ T_{P'_G}^t` has exact integer fiber cardinality `2^{H(Q_{F∪G}^{(t)}) - H(Q_G^{(t)})}`
   in `T_{P'_{F∪G}}^t`.
2. **Part 2 (Random binning `ℓ_1` bound):** For any `P : ProbDist (U × Z₀)` and `M_bin ≥ 1`,
   `E_{Φ} [‖P_{Φ, Z} - U_{M_bin} × P_Z‖₁] ≤ √(M_bin * ∑_z max_u P(u, z))`.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge

/-! ### Part 1: Quasi-Uniform Exact Joint Type Classes -/

section QuasiUniform

/-- Uniform distribution on a nonempty `Finset` `S` inside a finite type `Ω`. -/
noncomputable def uniformOnFinset {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (hS : S.Nonempty) : ProbDist Ω where
  pmf := fun x => if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
  nonneg := fun x => by split_ifs; positivity; exact le_rfl
  sum_one := by
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun x => x ∈ S) = S := by ext x; simp
    rw [hf, Finset.sum_const, nsmul_eq_mul]
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    field_simp

lemma shannonEntropy_uniformOnFinset {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (hS : S.Nonempty) :
    shannonEntropy (uniformOnFinset S hS) = log2 (S.card : ℝ) := by
  unfold shannonEntropy uniformOnFinset
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have h1S : 0 < (1 : ℝ) / (S.card : ℝ) := by positivity
  have hsub : ∑ x : Ω, negPLogP (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) =
      ∑ x ∈ S, negPLogP ((1 : ℝ) / (S.card : ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun x hx => by simp [hx]
    · intro x _ hx; simp [hx, negPLogP]
  rw [hsub, Finset.sum_const, nsmul_eq_mul]
  simp only [negPLogP, not_le.mpr h1S, ↓reduceIte]
  unfold log2
  rw [one_div, Real.log_inv]
  have hne : (S.card : ℝ) ≠ 0 := hcard_pos.ne'
  field_simp

/-- Any two sequences `x, y : Fin t → α` with the same empirical type are related by a
coordinate permutation `σ : Equiv.Perm (Fin t)`. -/
lemma exists_perm_of_empiricalType_eq {α : Type*} [Fintype α] [DecidableEq α]
    {t : ℕ} (ht : 0 < t) {x y : Fin t → α} (h : empiricalType ht x = empiricalType ht y) :
    ∃ σ : Equiv.Perm (Fin t), x ∘ σ = y := by
  have hcount : ∀ a : α, (Finset.univ.filter (fun i : Fin t => x i = a)).card =
      (Finset.univ.filter (fun i : Fin t => y i = a)).card := by
    intro a
    have hpmf := congr_arg (fun P : ProbDist α => P.pmf a) h
    simp only [empiricalType] at hpmf
    have htne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
    have htc : (typeCount x a : ℝ) = (typeCount y a : ℝ) := (div_left_inj₀ htne).mp hpmf
    have htcN : typeCount x a = typeCount y a := by exact_mod_cast htc
    unfold typeCount at htcN
    convert htcN using 1 <;> congr 1 <;> ext i <;> simp
  -- Build bijection on each fiber {i | y i = a} ≃ {i | x i = a} and assemble into Perm (Fin t)
  have hfib : ∀ a : α, Nonempty ({ i : Fin t // y i = a } ≃ { i : Fin t // x i = a }) := fun a =>
    Fintype.card_eq.mp (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (hcount a).symm)
  let e : ∀ a : α, { i : Fin t // y i = a } ≃ { i : Fin t // x i = a } := fun a => Classical.choice (hfib a)
  let σ : Equiv.Perm (Fin t) :=
    { toFun := fun i => (e (y i) ⟨i, rfl⟩).1
      invFun := fun j => ((e (x j)).symm ⟨j, rfl⟩).1
      left_inv := fun i => by
        have hx : x (e (y i) ⟨i, rfl⟩).1 = y i := (e (y i) ⟨i, rfl⟩).2
        have hstep : ∀ (a : α) (ha : x (e (y i) ⟨i, rfl⟩).1 = a) (hEq : a = y i),
            ((e a).symm ⟨(e (y i) ⟨i, rfl⟩).1, ha⟩).1 = i := by
          intro a ha hEq; subst hEq; rw [Equiv.symm_apply_apply]
        exact hstep _ rfl hx
      right_inv := fun j => by
        have hy : y ((e (x j)).symm ⟨j, rfl⟩).1 = x j := ((e (x j)).symm ⟨j, rfl⟩).2
        have hstep : ∀ (a : α) (ha : y ((e (x j)).symm ⟨j, rfl⟩).1 = a) (hEq : a = x j),
            (e a ⟨((e (x j)).symm ⟨j, rfl⟩).1, ha⟩).1 = j := by
          intro a ha hEq; subst hEq; rw [Equiv.apply_symm_apply]
        exact hstep _ rfl hy }
  refine ⟨σ, funext fun i => (e (y i) ⟨i, rfl⟩).2⟩

/-- Permuting coordinates preserves empirical type. -/
lemma empiricalType_comp_perm {α : Type*} [Fintype α] {t : ℕ} (ht : 0 < t)
    (x : Fin t → α) (σ : Equiv.Perm (Fin t)) :
    empiricalType ht (x ∘ σ) = empiricalType ht x := by
  classical
  apply probDist_ext; intro a
  simp only [empiricalType, typeCount, Function.comp_apply]
  congr 1
  norm_cast
  have hcard : (Finset.univ.filter (fun i : Fin t => x (σ i) = a)).card =
      (Finset.univ.filter (fun i : Fin t => x i = a)).card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj; exact ⟨σ.symm j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; simpa using hj, by simp⟩
  exact hcard

/-- Pushforward commutes with `empiricalType`: `empiricalType ht (f ∘ x) = (empiricalType ht x).map f`. -/
lemma empiricalType_comp_map {α β : Type*} [Fintype α] [Fintype β] {t : ℕ} (ht : 0 < t)
    (f : α → β) (x : Fin t → α) :
    empiricalType ht (f ∘ x) = (empiricalType ht x).map f := by
  classical
  apply probDist_ext; intro b
  simp only [empiricalType, ProbDist.map, typeCount, Function.comp_apply]
  have h1 : ∀ a : α, (if f a = b then ((Finset.univ.filter (fun i : Fin t => x i = a)).card : ℝ) / (t : ℝ) else 0) =
      (∑ i : Fin t, if f a = b ∧ x i = a then (1 : ℝ) else 0) / (t : ℝ) := by
    intro a
    by_cases hfa : f a = b
    · rw [if_pos hfa, Finset.card_filter]; push_cast
      congr 1; refine Finset.sum_congr rfl fun i _ => by simp [hfa]
    · rw [if_neg hfa]; symm; rw [div_eq_zero_iff]; left
      refine Finset.sum_eq_zero fun i _ => by simp [hfa]
  simp_rw [h1, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (x i)]
  · simp
  · intro a _ ha; rw [if_neg (fun h => ha h.2.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any rational distribution `P` with common denominator `D₀ > 0` belongs to `typesSet α ht`
for every positive multiple `t = q * D₀` (`q > 0`). -/
lemma rational_mem_typesSet {α : Type*} [Fintype α] {D₀ q : ℕ} (hD₀ : 0 < D₀) (hq : 0 < q)
    (P : ProbDist α) (num : α → ℕ) (hsum : ∑ a : α, num a = D₀)
    (hpmf : ∀ a, P.pmf a = (num a : ℝ) / (D₀ : ℝ)) :
    P ∈ typesSet α (Nat.mul_pos hq hD₀) := by
  classical
  -- Construct a list of length q * D₀ where each a appears q * num a times
  let L : List α := Finset.univ.toList.flatMap (fun a => List.replicate (q * num a) a)
  have hsum_toList : ∀ (f : α → ℕ), (Finset.univ.toList.map f).sum = ∑ a : α, f a := fun f => by
    rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  have hlen : L.length = q * D₀ := by
    simp only [L, List.length_flatMap, List.length_replicate]
    rw [hsum_toList, ← Finset.mul_sum, hsum]
  let x : Fin (q * D₀) → α := fun i => L.get ⟨i.1, by rw [hlen]; exact i.2⟩
  have hcount : ∀ a : α, typeCount x a = q * num a := by
    intro a
    have h1 : typeCount x a = L.count a := by
      unfold typeCount
      have hcard_eq : (Finset.univ.filter (fun i : Fin (q * D₀) => x i = a)).card =
          (List.finRange (q * D₀)).countP (fun i => decide (x i = a)) := by
        rw [Finset.card_filter, Fin.sum_univ_def]
        have hlist : ∀ l : List (Fin (q * D₀)),
            (l.map (fun i => if x i = a then 1 else 0)).sum = l.countP (fun i => decide (x i = a)) := by
          intro l
          induction l with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.map_cons, List.sum_cons, List.countP_cons]
            by_cases h : x hd = a <;> simp [h, ih, add_comm]
        exact hlist (List.finRange (q * D₀))
      rw [hcard_eq]
      have hcast : ∀ (n : ℕ) (hn : L.length = n),
          (List.finRange n).countP (fun i => decide (L.get ⟨i.1, by rw [hn]; exact i.2⟩ = a)) =
          L.count a := by
        intro n hn; subst hn
        have hof : List.ofFn L.get = L := List.ofFn_get L
        conv_rhs => rw [← hof]
        rw [List.count_eq_countP, List.ofFn_eq_map, List.countP_map]
        rfl
      exact hcast (q * D₀) hlen
    rw [h1]
    simp only [L, List.count_flatMap]
    have hconv : List.map (List.count a ∘ fun b => List.replicate (q * num b) b) Finset.univ.toList =
        List.map (fun b => if b = a then q * num b else 0) Finset.univ.toList := by
      congr 1; funext b; simp only [Function.comp_apply, List.count_replicate]
      by_cases h : b = a
      · subst h; simp
      · have hne : (b == a) = false := beq_false_of_ne h
        have hne' : (a == b) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hne, hne']
    rw [hconv, hsum_toList]
    simp
  simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨x, ?_⟩
  apply probDist_ext; intro a
  simp only [empiricalType, hcount a, hpmf a]
  push_cast
  have hqne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  field_simp

/-- **Lemma 2, Part 1 (`lem:quasi-bin`):**
For a rational distribution `P'` (denominator `D₀ > 0`) on `Ω = ∀ i : Fin m, α i`,
`t = q * D₀` (`q > 0`), and `Q^{(t)}` uniform on `typeClass ht P'`:
1. For every `A : Finset (Fin m)`, the marginal `Q_A^{(t)}` is uniform on `typeClass ht P'_A`.
2. `t H(P'_A) - |X_A| log₂(t + 1) ≤ H(Q_A^{(t)}) ≤ t H(P'_A)`.
3. For any `F G : Finset (Fin m)` and any `g ∈ typeClass ht P'_G`, the fiber
   `{ fg ∈ typeClass ht P'_{F ∪ G} | restrict fg = g }` has exact cardinality
   `(typeClass ht P'_{F ∪ G}).card / (typeClass ht P'_G).card`, and
   `((fiber g).card : ℝ) = (2 : ℝ) ^ (H(Q_{F ∪ G}^{(t)}) - H(Q_G^{(t)}))`. -/
theorem lemma2_quasi_uniform {m : ℕ} {α : Fin m → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {D₀ q : ℕ} (hD₀ : 0 < D₀) (hq : 0 < q)
    (P' : ProbDist (∀ i : Fin m, α i)) (num : (∀ i : Fin m, α i) → ℕ)
    (hsum : ∑ x, num x = D₀) (hpmf : ∀ x, P'.pmf x = (num x : ℝ) / (D₀ : ℝ)) :
    let ht : 0 < q * D₀ := Nat.mul_pos hq hD₀
    have hP'_mem : P' ∈ typesSet (∀ i : Fin m, α i) ht :=
      rational_mem_typesSet hD₀ hq P' num hsum hpmf
    have hT_ne : (typeClass ht P').Nonempty := by
      classical
      simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] at hP'_mem
      obtain ⟨x₀, hx₀⟩ := hP'_mem
      exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
    let Q := uniformOnFinset (typeClass ht P') hT_ne
    let proj (A : Finset (Fin m)) (x : Fin (q * D₀) → (∀ i : Fin m, α i)) :
        Fin (q * D₀) → ((i : A) → α i.1) := fun k i => x k i.1
    let Pmarg (A : Finset (Fin m)) : ProbDist ((i : A) → α i.1) :=
      P'.map (fun x (i : A) => x i.1)
    (∀ A : Finset (Fin m), ∃ hA_ne : (typeClass ht (Pmarg A)).Nonempty,
      Q.map (proj A) = uniformOnFinset (typeClass ht (Pmarg A)) hA_ne ∧
      ((q * D₀ : ℕ) : ℝ) * shannonEntropy (Pmarg A) -
        (Fintype.card ((i : A) → α i.1) : ℝ) * log2 (((q * D₀ : ℕ) : ℝ) + 1) ≤
        shannonEntropy (Q.map (proj A)) ∧
      shannonEntropy (Q.map (proj A)) ≤ ((q * D₀ : ℕ) : ℝ) * shannonEntropy (Pmarg A)) ∧
    (∀ (F G : Finset (Fin m)) (g : Fin (q * D₀) → ((i : G) → α i.1)),
      g ∈ typeClass ht (Pmarg G) →
      let restrictFG (fg : Fin (q * D₀) → ((i : (F ∪ G : Finset (Fin m))) → α i.1)) :
          Fin (q * D₀) → ((i : G) → α i.1) :=
        fun k i => fg k ⟨i.1, Finset.mem_union_right F i.2⟩
      ((typeClass ht (Pmarg (F ∪ G))).filter (fun fg => restrictFG fg = g)).card *
        (typeClass ht (Pmarg G)).card = (typeClass ht (Pmarg (F ∪ G))).card ∧
      (((typeClass ht (Pmarg (F ∪ G))).filter (fun fg => restrictFG fg = g)).card : ℝ) =
        (2 : ℝ) ^ (shannonEntropy (Q.map (proj (F ∪ G))) - shannonEntropy (Q.map (proj G)))) := by
  intro ht hP'_mem hT_ne Q proj Pmarg
  classical
  -- Helper: any projection of typeClass ht P' lands in typeClass ht (Pmarg A) and all fibers have equal size
  have hproj_mem : ∀ (A : Finset (Fin m)) (x : Fin (q * D₀) → (∀ i : Fin m, α i)),
      x ∈ typeClass ht P' → proj A x ∈ typeClass ht (Pmarg A) := by
    intro A x hx
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    change empiricalType ht ((fun v (i : A) => v i.1) ∘ x) = P'.map (fun v (i : A) => v i.1)
    rw [empiricalType_comp_map, hx]
  have hfiber_eq : ∀ (A : Finset (Fin m)) (y₁ y₂ : Fin (q * D₀) → ((i : A) → α i.1)),
      y₁ ∈ typeClass ht (Pmarg A) → y₂ ∈ typeClass ht (Pmarg A) →
      ((typeClass ht P').filter (fun x => proj A x = y₁)).card =
      ((typeClass ht P').filter (fun x => proj A x = y₂)).card := by
    intro A y₁ y₂ hy₁ hy₂
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalType_eq ht (hy₁.trans hy₂.symm)
    refine Finset.card_bij (fun x _ => x ∘ σ) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨by rw [empiricalType_comp_perm, hx.1], ?_⟩
      funext k i
      have h2 := congr_fun (congr_fun hx.2 (σ k)) i
      have h3 := congr_fun (congr_fun hσ k) i
      exact h2.trans h3
    · intro x₁ _ x₂ _ hEq
      funext k
      have := congr_fun hEq (σ.symm k)
      simpa using this
    · intro x₂ hx₂
      simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and] at hx₂
      refine ⟨x₂ ∘ σ.symm, ?_, by funext k; simp⟩
      simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and]
      refine ⟨by rw [empiricalType_comp_perm, hx₂.1], ?_⟩
      funext k i
      have h2 := congr_fun (congr_fun hx₂.2 (σ.symm k)) i
      have h3 := congr_fun (congr_fun hσ (σ.symm k)) i
      simpa [proj] using h2.trans h3.symm
  -- Part 1a & 1b: uniformity and entropy bounds for every A
  have hpart1 : ∀ A : Finset (Fin m), ∃ hA_ne : (typeClass ht (Pmarg A)).Nonempty,
      Q.map (proj A) = uniformOnFinset (typeClass ht (Pmarg A)) hA_ne ∧
      ((q * D₀ : ℕ) : ℝ) * shannonEntropy (Pmarg A) -
        (Fintype.card ((i : A) → α i.1) : ℝ) * log2 (((q * D₀ : ℕ) : ℝ) + 1) ≤
        shannonEntropy (Q.map (proj A)) ∧
      shannonEntropy (Q.map (proj A)) ≤ ((q * D₀ : ℕ) : ℝ) * shannonEntropy (Pmarg A) := by
    intro A
    obtain ⟨x₀, hx₀⟩ := hT_ne
    have hA_ne : (typeClass ht (Pmarg A)).Nonempty := ⟨proj A x₀, hproj_mem A x₀ hx₀⟩
    refine ⟨hA_ne, ?_, ?_, ?_⟩
    · -- Show Q.map (proj A) = uniformOnFinset (typeClass ht (Pmarg A)) hA_ne
      -- Partition typeClass ht P' by proj A to get fiber_card * |T_A| = |T|
      have hpart_card : ∀ y ∈ typeClass ht (Pmarg A),
          ((typeClass ht P').filter (fun x => proj A x = y)).card *
          (typeClass ht (Pmarg A)).card = (typeClass ht P').card := by
        intro y hy
        have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := proj A)
          (s := typeClass ht P') (t := typeClass ht (Pmarg A)) (fun x hx => hproj_mem A x hx)
        rw [hsum_fib]
        have hcongr : ∑ y' ∈ typeClass ht (Pmarg A),
            ((typeClass ht P').filter (fun x => proj A x = y')).card =
            ∑ _y' ∈ typeClass ht (Pmarg A),
            ((typeClass ht P').filter (fun x => proj A x = y)).card :=
          Finset.sum_congr rfl fun y' hy' => hfiber_eq A y' y hy' hy
        rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
      apply probDist_ext; intro y
      simp only [ProbDist.map, Q, uniformOnFinset]
      by_cases hy : y ∈ typeClass ht (Pmarg A)
      · simp only [hy, ↓reduceIte]
        have hsum_eq : ∑ x : Fin (q * D₀) → (∀ i : Fin m, α i),
            (if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0) =
            (((typeClass ht P').filter (fun x => proj A x = y)).card : ℝ) / ((typeClass ht P').card : ℝ) := by
          have h1 : ∀ x : Fin (q * D₀) → (∀ i : Fin m, α i),
              (if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0) =
              if x ∈ (typeClass ht P').filter (fun x => proj A x = y) then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 := by
            intro x
            by_cases h1 : x ∈ typeClass ht P' <;> by_cases h2 : proj A x = y <;> simp [h1, h2]
          simp_rw [h1, ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun x => x ∈ (typeClass ht P').filter (fun x => proj A x = y)) =
              (typeClass ht P').filter (fun x => proj A x = y) := by ext x; simp
          rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        trans (∑ x : Fin (q * D₀) → (∀ i : Fin m, α i),
            if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0)
        · refine Finset.sum_congr rfl fun x _ => by
            by_cases h1 : proj A x = y <;> by_cases h2 : x ∈ typeClass ht P' <;> simp [h1, h2]
        rw [hsum_eq]
        have hpc : (((typeClass ht P').filter (fun x => proj A x = y)).card : ℝ) *
            ((typeClass ht (Pmarg A)).card : ℝ) = ((typeClass ht P').card : ℝ) := by
          exact_mod_cast hpart_card y hy
        have hTpos : ((typeClass ht P').card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x₀, hx₀⟩)
        have hApos : ((typeClass ht (Pmarg A)).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA_ne)
        rw [div_eq_div_iff hTpos hApos, one_mul, hpc]
      · simp only [hy, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with h1 h2
        · exfalso; exact hy (h1 ▸ hproj_mem A x h2)
        · rfl
        · rfl
    · -- Lower bound: t H(P'_A) - |X_A| log₂(t + 1) ≤ H(Q_A)
      -- First rewrite H(Q_A) = log₂ |T_A|
      have hQ_eq : shannonEntropy (Q.map (proj A)) = log2 ((typeClass ht (Pmarg A)).card : ℝ) := by
        have hpart_card : ∀ y ∈ typeClass ht (Pmarg A),
            ((typeClass ht P').filter (fun x => proj A x = y)).card *
            (typeClass ht (Pmarg A)).card = (typeClass ht P').card := by
          intro y hy
          have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := proj A)
            (s := typeClass ht P') (t := typeClass ht (Pmarg A)) (fun x hx => hproj_mem A x hx)
          rw [hsum_fib]
          have hcongr : ∑ y' ∈ typeClass ht (Pmarg A),
              ((typeClass ht P').filter (fun x => proj A x = y')).card =
              ∑ _y' ∈ typeClass ht (Pmarg A),
              ((typeClass ht P').filter (fun x => proj A x = y)).card :=
            Finset.sum_congr rfl fun y' hy' => hfiber_eq A y' y hy' hy
          rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
        have heq : Q.map (proj A) = uniformOnFinset (typeClass ht (Pmarg A)) hA_ne := by
          apply probDist_ext; intro y
          simp only [ProbDist.map, Q, uniformOnFinset]
          by_cases hy : y ∈ typeClass ht (Pmarg A)
          · simp only [hy, ↓reduceIte]
            have hsum_d : (∑ x, if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0) =
                (((typeClass ht P').filter (fun x => proj A x = y)).card : ℝ) / ((typeClass ht P').card : ℝ) := by
              have h1 : ∀ x, (if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0) =
                  if x ∈ (typeClass ht P').filter (fun x => proj A x = y) then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 := by
                intro x; by_cases h1 : x ∈ typeClass ht P' <;> by_cases h2 : proj A x = y <;> simp [h1, h2]
              have h2 : (∑ x, if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0) =
                  ∑ x, if x ∈ (typeClass ht P').filter (fun x => proj A x = y) then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 :=
                Finset.sum_congr rfl fun x _ => h1 x
              rw [h2, ← Finset.sum_filter]
              have hf : Finset.univ.filter (fun x => x ∈ (typeClass ht P').filter (fun x => proj A x = y)) =
                  (typeClass ht P').filter (fun x => proj A x = y) := by ext x; simp
              rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one_div]
            trans (∑ x, if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0)
            · refine Finset.sum_congr rfl fun x _ => by
                by_cases h1 : proj A x = y <;> by_cases h2 : x ∈ typeClass ht P' <;> simp [h1, h2]
            rw [hsum_d]
            have hpc : (((typeClass ht P').filter (fun x => proj A x = y)).card : ℝ) *
                ((typeClass ht (Pmarg A)).card : ℝ) = ((typeClass ht P').card : ℝ) := by
              exact_mod_cast hpart_card y hy
            have hTpos : ((typeClass ht P').card : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x₀, hx₀⟩)
            have hApos : ((typeClass ht (Pmarg A)).card : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA_ne)
            rw [div_eq_div_iff hTpos hApos, one_mul, hpc]
          · simp only [hy, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ => ?_
            split_ifs with h1 h2
            · exfalso; exact hy (h1 ▸ hproj_mem A x h2)
            · rfl
            · rfl
        rw [heq, shannonEntropy_uniformOnFinset]
      rw [hQ_eq]
      have hPA_mem : Pmarg A ∈ typesSet ((i : A) → α i.1) ht := by
        simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨proj A x₀, (Finset.mem_filter.mp (hproj_mem A x₀ hx₀)).2⟩
      have hge := typeClass_card_ge ht hPA_mem
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hpos1 : 0 < ((((q * D₀ : ℕ) : ℝ) + 1) ^ Fintype.card ((i : A) → α i.1))⁻¹ *
          (2 : ℝ) ^ (((q * D₀ : ℕ) : ℝ) * shannonEntropy (Pmarg A)) := by positivity
      have hlog_le := Real.log_le_log hpos1 hge
      rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
      unfold log2
      have hdiv := div_le_div_of_nonneg_right hlog_le hlog2.le
      have hrw : (-(↑(Fintype.card ((i : A) → α i.1)) * Real.log (↑(q * D₀) + 1)) +
          ↑(q * D₀) * shannonEntropy (Pmarg A) * Real.log 2) / Real.log 2 =
          ↑(q * D₀) * shannonEntropy (Pmarg A) -
          ↑(Fintype.card ((i : A) → α i.1)) * (Real.log (↑(q * D₀) + 1) / Real.log 2) := by
        have hne := hlog2.ne'; field_simp; ring
      linarith
    · -- Upper bound: H(Q_A) ≤ t H(P'_A)
      have hQ_le : shannonEntropy (Q.map (proj A)) ≤ log2 ((typeClass ht (Pmarg A)).card : ℝ) := by
        -- Q.map (proj A) is supported on typeClass ht (Pmarg A)
        have hpart_card : ∀ y ∈ typeClass ht (Pmarg A),
            ((typeClass ht P').filter (fun x => proj A x = y)).card *
            (typeClass ht (Pmarg A)).card = (typeClass ht P').card := by
          intro y hy
          have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := proj A)
            (s := typeClass ht P') (t := typeClass ht (Pmarg A)) (fun x hx => hproj_mem A x hx)
          rw [hsum_fib]
          have hcongr : ∑ y' ∈ typeClass ht (Pmarg A),
              ((typeClass ht P').filter (fun x => proj A x = y')).card =
              ∑ _y' ∈ typeClass ht (Pmarg A),
              ((typeClass ht P').filter (fun x => proj A x = y)).card :=
            Finset.sum_congr rfl fun y' hy' => hfiber_eq A y' y hy' hy
          rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
        have heq : Q.map (proj A) = uniformOnFinset (typeClass ht (Pmarg A)) hA_ne := by
          apply probDist_ext; intro y
          simp only [ProbDist.map, Q, uniformOnFinset]
          by_cases hy : y ∈ typeClass ht (Pmarg A)
          · simp only [hy, ↓reduceIte]
            have hsum_d : (∑ x, if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0) =
                (((typeClass ht P').filter (fun x => proj A x = y)).card : ℝ) / ((typeClass ht P').card : ℝ) := by
              have h1 : ∀ x, (if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0) =
                  if x ∈ (typeClass ht P').filter (fun x => proj A x = y) then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 := by
                intro x; by_cases h1 : x ∈ typeClass ht P' <;> by_cases h2 : proj A x = y <;> simp [h1, h2]
              have h2 : (∑ x, if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0) =
                  ∑ x, if x ∈ (typeClass ht P').filter (fun x => proj A x = y) then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 :=
                Finset.sum_congr rfl fun x _ => h1 x
              rw [h2, ← Finset.sum_filter]
              have hf : Finset.univ.filter (fun x => x ∈ (typeClass ht P').filter (fun x => proj A x = y)) =
                  (typeClass ht P').filter (fun x => proj A x = y) := by ext x; simp
              rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one_div]
            trans (∑ x, if proj A x = y then if x ∈ typeClass ht P' then (1 : ℝ) / ((typeClass ht P').card : ℝ) else 0 else 0)
            · refine Finset.sum_congr rfl fun x _ => by
                by_cases h1 : proj A x = y <;> by_cases h2 : x ∈ typeClass ht P' <;> simp [h1, h2]
            rw [hsum_d]
            have hpc : (((typeClass ht P').filter (fun x => proj A x = y)).card : ℝ) *
                ((typeClass ht (Pmarg A)).card : ℝ) = ((typeClass ht P').card : ℝ) := by
              exact_mod_cast hpart_card y hy
            have hTpos : ((typeClass ht P').card : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨x₀, hx₀⟩)
            have hApos : ((typeClass ht (Pmarg A)).card : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA_ne)
            rw [div_eq_div_iff hTpos hApos, one_mul, hpc]
          · simp only [hy, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ => ?_
            split_ifs with h1 h2
            · exfalso; exact hy (h1 ▸ hproj_mem A x h2)
            · rfl
            · rfl
        rw [heq, shannonEntropy_uniformOnFinset]
      have hle := typeClass_card_le ht (Pmarg A)
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hposA : (0 : ℝ) < ((typeClass ht (Pmarg A)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)
      have hlog_le := Real.log_le_log hposA hle
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hlog2.le
      unfold log2 at hQ_le
      have hrw : ↑(q * D₀) * shannonEntropy (Pmarg A) * Real.log 2 / Real.log 2 =
          ↑(q * D₀) * shannonEntropy (Pmarg A) := by
        have hne := hlog2.ne'; field_simp
      linarith
  refine ⟨hpart1, ?_⟩
  -- Part 1c: exact fiber cardinality for F ∪ G over G
  intro F G g hg restrictFG
  have hres_mem : ∀ fg ∈ typeClass ht (Pmarg (F ∪ G)), restrictFG fg ∈ typeClass ht (Pmarg G) := by
    intro fg hfg
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hfg ⊢
    let res0 : ((i : (F ∪ G : Finset (Fin m))) → α i.1) → ((i : G) → α i.1) :=
      fun v i => v ⟨i.1, Finset.mem_union_right F i.2⟩
    change empiricalType ht (res0 ∘ fg) = Pmarg G
    rw [empiricalType_comp_map, hfg]
    apply probDist_ext; intro y
    simp only [Pmarg, ProbDist.map, res0]
    trans (∑ v : (i : (F ∪ G : Finset (Fin m))) → α i.1, ∑ x : ∀ i : Fin m, α i,
        if (fun i : G => v ⟨i.1, Finset.mem_union_right F i.2⟩) = y ∧
           (fun i : (F ∪ G : Finset (Fin m)) => x i.1) = v
        then P'.pmf x else 0)
    · refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : (fun i : G => v ⟨i.1, Finset.mem_union_right F i.2⟩) = y
      · simp only [hv, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun x _ => by
          by_cases hx : (fun i : (F ∪ G : Finset (Fin m)) => x i.1) = v <;> simp [hx]
      · simp [hv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun i : (F ∪ G : Finset (Fin m)) => x i.1)]
    · simp
    · intro v _ hv; rw [if_neg (fun h => hv h.2.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfib_fg_eq : ∀ g₁ g₂ : Fin (q * D₀) → ((i : G) → α i.1),
      g₁ ∈ typeClass ht (Pmarg G) → g₂ ∈ typeClass ht (Pmarg G) →
      ((typeClass ht (Pmarg (F ∪ G))).filter (fun fg => restrictFG fg = g₁)).card =
      ((typeClass ht (Pmarg (F ∪ G))).filter (fun fg => restrictFG fg = g₂)).card := by
    intro g₁ g₂ hg₁ hg₂
    simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
    obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalType_eq ht (hg₁.trans hg₂.symm)
    refine Finset.card_bij (fun fg _ => fg ∘ σ) ?_ ?_ ?_
    · intro fg hfg
      simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and] at hfg ⊢
      refine ⟨by rw [empiricalType_comp_perm, hfg.1], ?_⟩
      funext k i
      have h2 := congr_fun (congr_fun hfg.2 (σ k)) i
      have h3 := congr_fun (congr_fun hσ k) i
      exact h2.trans h3
    · intro x₁ _ x₂ _ hEq
      funext k; have := congr_fun hEq (σ.symm k); simpa using this
    · intro fg₂ hfg₂
      simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and] at hfg₂
      refine ⟨fg₂ ∘ σ.symm, ?_, by funext k; simp⟩
      simp only [Finset.mem_filter, typeClass, Finset.mem_univ, true_and]
      refine ⟨by rw [empiricalType_comp_perm, hfg₂.1], ?_⟩
      funext k i
      have h2 := congr_fun (congr_fun hfg₂.2 (σ.symm k)) i
      have h3 := congr_fun (congr_fun hσ (σ.symm k)) i
      simpa [restrictFG] using h2.trans h3.symm
  have hprod_card : ((typeClass ht (Pmarg (F ∪ G))).filter (fun fg => restrictFG fg = g)).card *
      (typeClass ht (Pmarg G)).card = (typeClass ht (Pmarg (F ∪ G))).card := by
    have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := restrictFG)
      (s := typeClass ht (Pmarg (F ∪ G))) (t := typeClass ht (Pmarg G)) hres_mem
    rw [hsum_fib]
    have hcongr : ∑ g' ∈ typeClass ht (Pmarg G),
        ((typeClass ht (Pmarg (F ∪ G))).filter (fun fg => restrictFG fg = g')).card =
        ∑ _g' ∈ typeClass ht (Pmarg G),
        ((typeClass ht (Pmarg (F ∪ G))).filter (fun fg => restrictFG fg = g)).card :=
      Finset.sum_congr rfl fun g' hg' => hfib_fg_eq g' g hg' hg
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨hprod_card, ?_⟩
  obtain ⟨hFG_ne, hQFG, _, _⟩ := hpart1 (F ∪ G)
  obtain ⟨hG_ne, hQG, _, _⟩ := hpart1 G
  rw [hQFG, hQG, shannonEntropy_uniformOnFinset, shannonEntropy_uniformOnFinset]
  have hFGpos : (0 : ℝ) < ((typeClass ht (Pmarg (F ∪ G))).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hFG_ne)
  have hGpos : (0 : ℝ) < ((typeClass ht (Pmarg G)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hG_ne)
  have hlog_sub : log2 ((typeClass ht (Pmarg (F ∪ G))).card : ℝ) -
      log2 ((typeClass ht (Pmarg G)).card : ℝ) =
      log2 (((typeClass ht (Pmarg (F ∪ G))).card : ℝ) / ((typeClass ht (Pmarg G)).card : ℝ)) :=
    (log2_div_pos hFGpos hGpos).symm
  rw [hlog_sub]
  have hrpow : (2 : ℝ) ^ log2 (((typeClass ht (Pmarg (F ∪ G))).card : ℝ) / ((typeClass ht (Pmarg G)).card : ℝ)) =
      ((typeClass ht (Pmarg (F ∪ G))).card : ℝ) / ((typeClass ht (Pmarg G)).card : ℝ) := by
    unfold log2
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hsimp : Real.log 2 * (Real.log (((typeClass ht (Pmarg (F ∪ G))).card : ℝ) /
        ((typeClass ht (Pmarg G)).card : ℝ)) / Real.log 2) =
        Real.log (((typeClass ht (Pmarg (F ∪ G))).card : ℝ) / ((typeClass ht (Pmarg G)).card : ℝ)) := by
      field_simp
    rw [hsimp, Real.exp_log (div_pos hFGpos hGpos)]
  rw [hrpow]
  have hpcR : (((typeClass ht (Pmarg (F ∪ G))).filter (fun fg => restrictFG fg = g)).card : ℝ) *
      ((typeClass ht (Pmarg G)).card : ℝ) = ((typeClass ht (Pmarg (F ∪ G))).card : ℝ) := by
    exact_mod_cast hprod_card
  exact (eq_div_iff hGpos.ne').mpr hpcR

end QuasiUniform

/-! ### Part 2: Random Binning `ℓ_1` Bound -/

section RandomBinning

/-- Expected value over all binning maps `φ : U → Fin M_bin` of the indicator `[φ u = b]`. -/
private lemma avg_indicator_one {U : Type*} [Fintype U] [DecidableEq U]
    {M : ℕ} (hM : 0 < M) (u : U) (b : Fin M) :
    ((Fintype.card (U → Fin M) : ℝ)⁻¹) *
      (∑ φ : U → Fin M, if φ u = b then (1 : ℝ) else 0) = (M : ℝ)⁻¹ := by
  have hcard : (Finset.univ.filter (fun φ : U → Fin M => φ u = b)).card * M =
      Fintype.card (U → Fin M) := by
    let e : { φ : U → Fin M // φ u = b } ≃ ({ u' : U // u' ≠ u } → Fin M) :=
      { toFun := fun φ v => φ.1 v.1
        invFun := fun f => ⟨fun v => if hv : v = u then b else f ⟨v, hv⟩, by simp⟩
        left_inv := fun ⟨φ, hφ⟩ => by
          ext v; by_cases hv : v = u
          · subst hv; simp [hφ]
          · simp [hv]
        right_inv := fun f => by ext ⟨v, hv⟩; simp [hv] }
    have h1 : (Finset.univ.filter (fun φ : U → Fin M => φ u = b)).card =
        Fintype.card { φ : U → Fin M // φ u = b } := (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr e]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hsub : Fintype.card { u' : U // u' ≠ u } + 1 = Fintype.card U := by
      have hc := Fintype.card_subtype_compl (p := fun u' : U => u' = u)
      have h1 : Fintype.card { u' : U // u' = u } = 1 := Fintype.card_unique
      have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨u⟩
      have hne_eq : Fintype.card { u' : U // u' ≠ u } = Fintype.card { u' : U // ¬ u' = u } := rfl
      omega
    rw [← pow_succ, hsub]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hFne : (Fintype.card (U → Fin M) : ℝ) ≠ 0 := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hM))
  have hcardR : ((Finset.univ.filter (fun φ : U → Fin M => φ u = b)).card : ℝ) * (M : ℝ) =
      (Fintype.card (U → Fin M) : ℝ) := by exact_mod_cast hcard
  field_simp [hMne, hFne]
  linarith

/-- Expected value over all binning maps `φ : U → Fin M` of `[φ u₁ = b] * [φ u₂ = b]` for `u₁ ≠ u₂`. -/
private lemma avg_indicator_two {U : Type*} [Fintype U] [DecidableEq U]
    {M : ℕ} (hM : 0 < M) {u₁ u₂ : U} (hne : u₁ ≠ u₂) (b : Fin M) :
    ((Fintype.card (U → Fin M) : ℝ)⁻¹) *
      (∑ φ : U → Fin M, if φ u₁ = b ∧ φ u₂ = b then (1 : ℝ) else 0) = ((M : ℝ) ^ 2)⁻¹ := by
  have hcard : (Finset.univ.filter (fun φ : U → Fin M => φ u₁ = b ∧ φ u₂ = b)).card * M ^ 2 =
      Fintype.card (U → Fin M) := by
    let e : { φ : U → Fin M // φ u₁ = b ∧ φ u₂ = b } ≃
        ({ v : U // v ≠ u₁ ∧ v ≠ u₂ } → Fin M) :=
      { toFun := fun φ v => φ.1 v.1
        invFun := fun f => ⟨fun v => if h1 : v = u₁ then b else if h2 : v = u₂ then b else f ⟨v, h1, h2⟩,
          ⟨by simp, by simp [hne.symm]⟩⟩
        left_inv := fun ⟨φ, hφ1, hφ2⟩ => by
          ext v; by_cases h1 : v = u₁
          · subst h1; simp [hφ1]
          · by_cases h2 : v = u₂
            · subst h2; simp [h1, hφ2]
            · simp [h1, h2]
        right_inv := fun f => by ext ⟨v, h1, h2⟩; simp [h1, h2] }
    have h1 : (Finset.univ.filter (fun φ : U → Fin M => φ u₁ = b ∧ φ u₂ = b)).card =
        Fintype.card { φ : U → Fin M // φ u₁ = b ∧ φ u₂ = b } := (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr e]
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hsub : Fintype.card { v : U // v ≠ u₁ ∧ v ≠ u₂ } + 2 = Fintype.card U := by
      have hset : (Finset.univ.filter (fun v : U => v ≠ u₁ ∧ v ≠ u₂)) =
          (Finset.univ : Finset U) \ {u₁, u₂} := by
        ext v; simp
      rw [Fintype.card_subtype, hset, Finset.card_sdiff, Finset.inter_univ]
      have hpair : ({u₁, u₂} : Finset U).card = 2 := Finset.card_pair hne
      rw [hpair]
      have hle : 2 ≤ Fintype.card U := by
        calc 2 = ({u₁, u₂} : Finset U).card := hpair.symm
          _ ≤ (Finset.univ : Finset U).card := Finset.card_le_univ _
          _ = Fintype.card U := Finset.card_univ
      rw [Finset.card_univ]
      omega
    rw [← pow_add, hsub]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hFne : (Fintype.card (U → Fin M) : ℝ) ≠ 0 := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hM))
  have hcardR : ((Finset.univ.filter (fun φ : U → Fin M => φ u₁ = b ∧ φ u₂ = b)).card : ℝ) *
      (M : ℝ) ^ 2 = (Fintype.card (U → Fin M) : ℝ) := by exact_mod_cast hcard
  field_simp [hMne, hFne]
  linarith

/-- **Lemma 2, Part 2 (`lem:quasi-bin`, Random Binning `ℓ_1` Bound):**
For any joint distribution `P` on `U × Z₀` (with `U` nonempty) and any `M_bin ≥ 1`,
the uniform average over all binning maps `φ : U → Fin M_bin` satisfies
`E_φ [‖P_{φ, Z} - U_{M_bin} × P_Z‖₁] ≤ √(M_bin * ∑_z max_u P(u, z))`. -/
theorem lemma2_random_binning {U Z₀ : Type*} [Fintype U] [DecidableEq U] [Fintype Z₀]
    [Nonempty U] (P : ProbDist (U × Z₀)) {M_bin : ℕ} (hM : 0 < M_bin) :
    ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
      (∑ φ : U → Fin M_bin, ∑ b : Fin M_bin, ∑ z : Z₀,
        |(∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)|) ≤
    Real.sqrt ((M_bin : ℝ) * ∑ z : Z₀, Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))) := by
  have hMpos : (0 : ℝ) < (M_bin : ℝ) := Nat.cast_pos.mpr hM
  have hFpos : (0 : ℝ) < (Fintype.card (U → Fin M_bin) : ℝ) := by
    simp only [Fintype.card_fun, Fintype.card_fin]; positivity
  -- Step 1: For fixed b, z, bound the variance E[(X - μ)²] ≤ P_Z(z) * max_u P(u, z) / M_bin
  have hvar : ∀ (b : Fin M_bin) (z : Z₀),
      ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
        (∑ φ : U → Fin M_bin,
          ((∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)) ^ 2) ≤
      P.snd.pmf z * (Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))) / (M_bin : ℝ) := by
    intro b z
    -- Rewrite X - μ = ∑_u P(u, z) * ([φ u = b] - 1/M)
    have hdiff : ∀ φ : U → Fin M_bin,
        (∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ) =
        ∑ u : U, P.pmf (u, z) * ((if φ u = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) := by
      intro φ
      simp only [ProbDist.snd, div_eq_mul_inv, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    simp_rw [hdiff]
    -- Expand square as double sum over u₁, u₂
    have hexp : ∑ φ : U → Fin M_bin,
        (∑ u : U, P.pmf (u, z) * ((if φ u = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹)) ^ 2 =
        ∑ u₁ : U, ∑ u₂ : U, P.pmf (u₁, z) * P.pmf (u₂, z) *
          ∑ φ : U → Fin M_bin,
            ((if φ u₁ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) *
            ((if φ u₂ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      refine Finset.sum_congr rfl fun φ _ => by ring
    rw [hexp, Finset.mul_sum]
    -- Evaluate each (u₁, u₂) expectation
    have hpair : ∀ u₁ u₂ : U,
        ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
          (∑ φ : U → Fin M_bin,
            ((if φ u₁ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) *
            ((if φ u₂ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹)) =
        if u₁ = u₂ then (M_bin : ℝ)⁻¹ * (1 - (M_bin : ℝ)⁻¹) else 0 := by
      intro u₁ u₂
      have hsplit : ∑ φ : U → Fin M_bin,
          ((if φ u₁ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) *
          ((if φ u₂ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) =
          (∑ φ : U → Fin M_bin, if φ u₁ = b ∧ φ u₂ = b then (1 : ℝ) else 0) -
          (M_bin : ℝ)⁻¹ * (∑ φ : U → Fin M_bin, if φ u₁ = b then (1 : ℝ) else 0) -
          (M_bin : ℝ)⁻¹ * (∑ φ : U → Fin M_bin, if φ u₂ = b then (1 : ℝ) else 0) +
          ((Fintype.card (U → Fin M_bin) : ℝ) * ((M_bin : ℝ)⁻¹) ^ 2) := by
        have h1 : ∀ φ : U → Fin M_bin,
            ((if φ u₁ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) *
            ((if φ u₂ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) =
            (if φ u₁ = b ∧ φ u₂ = b then (1 : ℝ) else 0) -
            (M_bin : ℝ)⁻¹ * (if φ u₁ = b then (1 : ℝ) else 0) -
            (M_bin : ℝ)⁻¹ * (if φ u₂ = b then (1 : ℝ) else 0) +
            ((M_bin : ℝ)⁻¹) ^ 2 := by
          intro φ; by_cases h1 : φ u₁ = b <;> by_cases h2 : φ u₂ = b <;> simp [h1, h2] <;> ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsplit]
      have ha1 := avg_indicator_one hM u₁ b
      have ha2 := avg_indicator_one hM u₂ b
      by_cases heq : u₁ = u₂
      · subst heq
        simp only [and_self, ↓reduceIte]
        have hcalc : (Fintype.card (U → Fin M_bin) : ℝ)⁻¹ *
            ((∑ φ : U → Fin M_bin, if φ u₁ = b then (1 : ℝ) else 0) -
             (M_bin : ℝ)⁻¹ * (∑ φ : U → Fin M_bin, if φ u₁ = b then (1 : ℝ) else 0) -
             (M_bin : ℝ)⁻¹ * (∑ φ : U → Fin M_bin, if φ u₁ = b then (1 : ℝ) else 0) +
             (Fintype.card (U → Fin M_bin) : ℝ) * (M_bin : ℝ)⁻¹ ^ 2) =
            ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹ *
              (∑ φ : U → Fin M_bin, if φ u₁ = b then (1 : ℝ) else 0)) * (1 - 2 * (M_bin : ℝ)⁻¹) +
            (M_bin : ℝ)⁻¹ ^ 2 := by
          have hFne := hFpos.ne'; field_simp; ring
        rw [hcalc, ha1]; ring
      · simp only [heq, ↓reduceIte]
        have ha12 := avg_indicator_two hM heq b
        have hcalc : (Fintype.card (U → Fin M_bin) : ℝ)⁻¹ *
            ((∑ φ : U → Fin M_bin, if φ u₁ = b ∧ φ u₂ = b then (1 : ℝ) else 0) -
             (M_bin : ℝ)⁻¹ * (∑ φ : U → Fin M_bin, if φ u₁ = b then (1 : ℝ) else 0) -
             (M_bin : ℝ)⁻¹ * (∑ φ : U → Fin M_bin, if φ u₂ = b then (1 : ℝ) else 0) +
             (Fintype.card (U → Fin M_bin) : ℝ) * (M_bin : ℝ)⁻¹ ^ 2) =
            ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹ *
              (∑ φ : U → Fin M_bin, if φ u₁ = b ∧ φ u₂ = b then (1 : ℝ) else 0)) -
            (M_bin : ℝ)⁻¹ * ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹ *
              (∑ φ : U → Fin M_bin, if φ u₁ = b then (1 : ℝ) else 0)) -
            (M_bin : ℝ)⁻¹ * ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹ *
              (∑ φ : U → Fin M_bin, if φ u₂ = b then (1 : ℝ) else 0)) +
            (M_bin : ℝ)⁻¹ ^ 2 := by
          have hFne := hFpos.ne'; field_simp
        rw [hcalc, ha12, ha1, ha2]; ring
    have hdiag : ∑ u₁ : U, (Fintype.card (U → Fin M_bin) : ℝ)⁻¹ *
        ∑ u₂ : U, P.pmf (u₁, z) * P.pmf (u₂, z) *
          ∑ φ : U → Fin M_bin,
            ((if φ u₁ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) *
            ((if φ u₂ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) =
        ∑ u₁ : U, P.pmf (u₁, z) ^ 2 * ((M_bin : ℝ)⁻¹ * (1 - (M_bin : ℝ)⁻¹)) := by
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.mul_sum]
      have hterm : ∀ u₂ : U,
          (Fintype.card (U → Fin M_bin) : ℝ)⁻¹ *
            (P.pmf (u₁, z) * P.pmf (u₂, z) *
              ∑ φ : U → Fin M_bin,
                ((if φ u₁ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) *
                ((if φ u₂ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹)) =
          if u₁ = u₂ then P.pmf (u₁, z) ^ 2 * ((M_bin : ℝ)⁻¹ * (1 - (M_bin : ℝ)⁻¹)) else 0 := by
        intro u₂
        have hrw : (Fintype.card (U → Fin M_bin) : ℝ)⁻¹ *
            (P.pmf (u₁, z) * P.pmf (u₂, z) *
              ∑ φ : U → Fin M_bin,
                ((if φ u₁ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) *
                ((if φ u₂ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹)) =
            P.pmf (u₁, z) * P.pmf (u₂, z) *
            ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹ *
              ∑ φ : U → Fin M_bin,
                ((if φ u₁ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹) *
                ((if φ u₂ = b then (1 : ℝ) else 0) - (M_bin : ℝ)⁻¹)) := by ring
        rw [hrw, hpair u₁ u₂]
        by_cases h : u₁ = u₂
        · subst h; simp [sq]
        · simp [h]
      simp_rw [hterm]; simp
    rw [hdiag]
    have hfactor : (M_bin : ℝ)⁻¹ * (1 - (M_bin : ℝ)⁻¹) ≤ (M_bin : ℝ)⁻¹ := by
      have : (0 : ℝ) ≤ (M_bin : ℝ)⁻¹ := by positivity
      nlinarith
    calc ∑ u : U, P.pmf (u, z) ^ 2 * ((M_bin : ℝ)⁻¹ * (1 - (M_bin : ℝ)⁻¹))
        ≤ ∑ u : U, P.pmf (u, z) * (Finset.univ.sup' Finset.univ_nonempty (fun u' => P.pmf (u', z))) * (M_bin : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hle_max : P.pmf (u, z) ≤ Finset.univ.sup' Finset.univ_nonempty (fun u' => P.pmf (u', z)) :=
            Finset.le_sup' (fun u' => P.pmf (u', z)) (Finset.mem_univ u)
          have hnn := P.nonneg (u, z)
          have hsq : P.pmf (u, z) ^ 2 ≤ P.pmf (u, z) * Finset.univ.sup' Finset.univ_nonempty (fun u' => P.pmf (u', z)) := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hle_max hnn
          have hnn2 : 0 ≤ (M_bin : ℝ)⁻¹ * (1 - (M_bin : ℝ)⁻¹) := by
            have h1 : (M_bin : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM)
            exact mul_nonneg (by positivity) (by linarith)
          exact le_trans (mul_le_mul_of_nonneg_right hsq hnn2)
            (mul_le_mul_of_nonneg_left hfactor (mul_nonneg hnn (le_trans hnn hle_max)))
      _ = P.snd.pmf z * (Finset.univ.sup' Finset.univ_nonempty (fun u' => P.pmf (u', z))) / (M_bin : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, div_eq_mul_inv]
          rfl
  -- Step 2: Jensen / Cauchy-Schwarz on φ: E|X - μ| ≤ √(E[(X - μ)²])
  have hjensen : ∀ (b : Fin M_bin) (z : Z₀),
      ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
        (∑ φ : U → Fin M_bin,
          |(∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)|) ≤
      Real.sqrt (P.snd.pmf z * (Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))) / (M_bin : ℝ)) := by
    intro b z
    have hlhs_nn : 0 ≤ ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
        (∑ φ : U → Fin M_bin,
          |(∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)|) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [← Real.sqrt_sq hlhs_nn]
    apply Real.sqrt_le_sqrt
    refine le_trans ?_ (hvar b z)
    -- Cauchy-Schwarz: (∑_φ 1 * |d φ|)² ≤ |Φ| * ∑_φ (d φ)²
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (U → Fin M_bin))
      (fun _ => (1 : ℝ))
      (fun φ => |(∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hFne := hFpos.ne'
    calc (((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
            ∑ φ : U → Fin M_bin, |(∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)|) ^ 2
        = ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) ^ 2 *
            (∑ φ : U → Fin M_bin, |(∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)|) ^ 2 := by ring
      _ ≤ ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) ^ 2 *
            ((Fintype.card (U → Fin M_bin) : ℝ) *
              ∑ φ : U → Fin M_bin, ((∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
            ∑ φ : U → Fin M_bin, ((∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)) ^ 2 := by
          have h1 : ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) ^ 2 * (Fintype.card (U → Fin M_bin) : ℝ) =
              ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) := by field_simp
          rw [← mul_assoc, h1]
  -- Step 3: Swap sums and apply Cauchy-Schwarz over z
  have hswap : ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
      (∑ φ : U → Fin M_bin, ∑ b : Fin M_bin, ∑ z : Z₀,
        |(∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)|) =
      ∑ b : Fin M_bin, ∑ z : Z₀, ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
        (∑ φ : U → Fin M_bin,
          |(∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)|) := by
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hswap]
  have hstep3 : ∑ b : Fin M_bin, ∑ z : Z₀, ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
      (∑ φ : U → Fin M_bin,
        |(∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)|) ≤
      Real.sqrt (M_bin : ℝ) * ∑ z : Z₀, Real.sqrt (P.snd.pmf z) *
        Real.sqrt (Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))) := by
    calc ∑ b : Fin M_bin, ∑ z : Z₀, ((Fintype.card (U → Fin M_bin) : ℝ)⁻¹) *
            (∑ φ : U → Fin M_bin,
              |(∑ u : U, if φ u = b then P.pmf (u, z) else 0) - P.snd.pmf z / (M_bin : ℝ)|)
        ≤ ∑ _b : Fin M_bin, ∑ z : Z₀,
            Real.sqrt (P.snd.pmf z * (Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))) / (M_bin : ℝ)) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun z _ => hjensen b z
      _ = (M_bin : ℝ) * ∑ z : Z₀,
            Real.sqrt (P.snd.pmf z * (Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))) / (M_bin : ℝ)) := by
          simp
      _ = Real.sqrt (M_bin : ℝ) * ∑ z : Z₀, Real.sqrt (P.snd.pmf z) *
            Real.sqrt (Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hnn1 : 0 ≤ P.snd.pmf z := P.snd.nonneg z
          have hnn2 : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z)) := by
            obtain ⟨u₀⟩ := ‹Nonempty U›
            exact le_trans (P.nonneg (u₀, z)) (Finset.le_sup' (fun u => P.pmf (u, z)) (Finset.mem_univ u₀))
          rw [Real.sqrt_div (mul_nonneg hnn1 hnn2), Real.sqrt_mul hnn1]
          have hsqM : Real.sqrt (M_bin : ℝ) ^ 2 = (M_bin : ℝ) := Real.sq_sqrt hMpos.le
          have hneM : Real.sqrt (M_bin : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
          field_simp [hneM]
          rw [hsqM]; ring
  refine le_trans hstep3 ?_
  -- Cauchy-Schwarz over z
  have hcs_z := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Z₀)
    (fun z => Real.sqrt (P.snd.pmf z))
    (fun z => Real.sqrt (Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))))
  have hsq1 : ∑ z : Z₀, (Real.sqrt (P.snd.pmf z)) ^ 2 = 1 := by
    have : ∀ z : Z₀, (Real.sqrt (P.snd.pmf z)) ^ 2 = P.snd.pmf z := fun z => Real.sq_sqrt (P.snd.nonneg z)
    simp_rw [this, P.snd.sum_one]
  have hsq2 : ∑ z : Z₀, (Real.sqrt (Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z)))) ^ 2 =
      ∑ z : Z₀, Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z)) := by
    refine Finset.sum_congr rfl fun z _ => Real.sq_sqrt ?_
    obtain ⟨u₀⟩ := ‹Nonempty U›
    exact le_trans (P.nonneg (u₀, z)) (Finset.le_sup' (fun u => P.pmf (u, z)) (Finset.mem_univ u₀))
  rw [hsq1, hsq2, one_mul] at hcs_z
  have hsum_nn : 0 ≤ ∑ z : Z₀, Real.sqrt (P.snd.pmf z) *
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsqrt_le : ∑ z : Z₀, Real.sqrt (P.snd.pmf z) *
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))) ≤
      Real.sqrt (∑ z : Z₀, Finset.univ.sup' Finset.univ_nonempty (fun u => P.pmf (u, z))) := by
    rw [← Real.sqrt_sq hsum_nn]
    exact Real.sqrt_le_sqrt hcs_z
  rw [Real.sqrt_mul hMpos.le]
  exact mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)

end RandomBinning

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
