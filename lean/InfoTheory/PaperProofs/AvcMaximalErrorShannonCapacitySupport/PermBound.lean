import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Defs

/-! # Random permutations of one word against a product test -/

open scoped BigOperators
open Classical InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {X Y : Type*} [Fintype X]

lemma typeCount_eq_filter {n : ℕ} (x : Fin n → X) (a : X) :
    typeCount x a = (Finset.univ.filter (fun i : Fin n => x i = a)).card := by
  unfold typeCount; congr

lemma exists_perm_of_type_eq {n : ℕ} (hn : 0 < n) {x y : Fin n → X}
    (h : empiricalType hn x = empiricalType hn y) : ∃ ρ : Equiv.Perm (Fin n), y = x ∘ ρ := by
  have hcount : ∀ a, typeCount x a = typeCount y a := by
    intro a
    have h1 := congrArg (fun P : ProbDist X => P.pmf a) h
    change (typeCount x a : ℝ) / (n : ℝ) = (typeCount y a : ℝ) / (n : ℝ) at h1
    have hn' : (n : ℝ) ≠ 0 := by positivity
    exact_mod_cast (div_left_inj' hn').mp h1
  have he : ∀ a, Nonempty ({i // y i = a} ≃ {i // x i = a}) := by
    intro a
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype, ← typeCount_eq_filter, ← typeCount_eq_filter,
      hcount]
  exact ⟨Equiv.ofFiberEquiv fun a => (he a).some, by
      funext i; exact (Equiv.ofFiberEquiv_map (fun a => (he a).some) i).symm⟩

lemma empiricalType_comp_perm {n : ℕ} (hn : 0 < n) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    empiricalType hn (x ∘ σ) = empiricalType hn x := by
  have : ∀ a, typeCount (x ∘ σ) a = typeCount x a := by
    intro a
    rw [typeCount_eq_filter, typeCount_eq_filter]
    refine Finset.card_bij (fun i _ => σ i) (fun i hi => by simpa using hi)
      (fun i _ j _ h => σ.injective h) fun i hi => ⟨σ.symm i, by simpa using hi, by simp⟩
  unfold empiricalType
  congr 1
  funext a
  rw [this]

lemma iid_pmf_own_type {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    (iidDist (empiricalType hn x) n).pmf x =
      (2 : ℝ) ^ (-((n : ℝ) * shannonEntropy (empiricalType hn x))) := by
  have h0 : klDivergence (empiricalType hn x) (empiricalType hn x) = 0 :=
    (klDivergence_eq_zero_iff _ _ (fun _ h => h)).mpr rfl
  rw [iidDist_pmf_eq_type hn x _ (fun _ h => h), h0, add_zero]

/-- Averages over permutations of `a` are averages over its type class. -/
lemma sum_perm_eq {n : ℕ} (hn : 0 < n) (a : Fin n → X) (g : (Fin n → X) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), g (a ∘ σ)) * (typeClass hn (empiricalType hn a)).card =
      Fintype.card (Equiv.Perm (Fin n)) * ∑ x ∈ typeClass hn (empiricalType hn a), g x := by
  set T := typeClass hn (empiricalType hn a) with hT
  have hmem : ∀ x, x ∈ T ↔ empiricalType hn x = empiricalType hn a := by
    intro x; simp [hT, typeClass]
  set c : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => a ∘ σ = a).card with hc
  have hfib : ∀ x ∈ T, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => a ∘ σ = x).card = c := by
    intro x hx
    obtain ⟨ρ, rfl⟩ := exists_perm_of_type_eq hn ((hmem x).mp hx).symm
    refine Finset.card_bij (fun σ _ => σ * ρ⁻¹) (fun σ hσ => ?_) (fun _ _ _ _ h => by simpa using h)
      fun σ hσ => ⟨σ * ρ, ?_, by simp⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext i
      have := congrFun hσ (ρ⁻¹ i)
      simpa using this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      funext i
      have := congrFun hσ (ρ i)
      simpa using this
  have key : ∀ g : (Fin n → X) → ℝ, ∑ σ : Equiv.Perm (Fin n), g (a ∘ σ) = c * ∑ x ∈ T, g x := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T)
      (g := fun σ : Equiv.Perm (Fin n) => a ∘ σ)
      (fun σ _ => (hmem _).mpr (empiricalType_comp_perm hn a σ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← hfib x hx, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
  have h1 := key fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h1
  rw [key g, h1]; ring

/-- Average of a product test over permutations. -/
theorem sum_perm_prod_le {n : ℕ} (hn : 0 < n) (a : Fin n → X) (b : X → Y → ℝ)
    (hb : ∀ x y, 0 ≤ b x y) (y : Fin n → Y) :
    ∑ σ : Equiv.Perm (Fin n), ∏ i, b (a (σ i)) (y i) ≤
      Fintype.card (Equiv.Perm (Fin n)) * ((n + 1 : ℝ) ^ Fintype.card X *
        ∏ i, ∑ x, (empiricalType hn a).pmf x * b x (y i)) := by
  set P := empiricalType hn a with hP
  set T := typeClass hn P with hT
  have hPmem : P ∈ typesSet X hn := by simp [typesSet, hP]
  have hT0 : (0 : ℝ) < T.card := by
    have : a ∈ T := by simp [hT, typeClass, hP]
    exact_mod_cast Finset.card_pos.mpr ⟨a, this⟩
  have hge := typeClass_card_ge hn hPmem
  set h := (2 : ℝ) ^ ((n : ℝ) * shannonEntropy P) with hh
  have hh0 : 0 < h := by positivity
  have hpoly : (0 : ℝ) < (n + 1 : ℝ) ^ Fintype.card X := by positivity
  have hge' : h ≤ (n + 1 : ℝ) ^ Fintype.card X * T.card := by
    rwa [inv_mul_le_iff₀ hpoly] at hge
  have hsum : (∑ x ∈ T, ∏ i, b (x i) (y i)) ≤ h * ∏ i, ∑ x, P.pmf x * b x (y i) := by
    have h1 : ∀ x ∈ T, ∏ i, b (x i) (y i) = h * ∏ i, (P.pmf (x i) * b (x i) (y i)) := by
      intro x hx
      have hx' : empiricalType hn x = P := by simpa [hT, typeClass] using hx
      have h2 := iid_pmf_own_type hn x
      rw [hx'] at h2
      change ∏ i, P.pmf (x i) = _ at h2
      rw [Finset.prod_mul_distrib, h2, ← mul_assoc, hh, ← Real.rpow_add two_pos, add_neg_cancel,
        Real.rpow_zero, one_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Fintype.prod_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun x => ?_) hh0.le
    exact Finset.prod_nonneg fun i _ => mul_nonneg (P.nonneg _) (hb _ _)
  have heq := sum_perm_eq hn a fun x => ∏ i, b (x i) (y i)
  have hprod0 : 0 ≤ ∏ i, ∑ x, P.pmf x * b x (y i) :=
    Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (hb _ _)
  refine le_of_mul_le_mul_right ?_ hT0
  simp only [Function.comp_apply] at heq
  rw [heq]
  calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ x ∈ T, ∏ i, b (x i) (y i)
      ≤ Fintype.card (Equiv.Perm (Fin n)) * (((n + 1 : ℝ) ^ Fintype.card X * T.card) *
          ∏ i, ∑ x, P.pmf x * b x (y i)) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hge' hprod0
    _ = _ := by ring

/-- Few permutations pass a product test with a large threshold. -/
theorem card_perm_pass_le {n : ℕ} (hn : 0 < n) (a : Fin n → X) (b : X → Y → ℝ)
    (hb : ∀ x y, 0 ≤ b x y) (y : Fin n → Y) {t : ℝ} :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => t ≤ ∏ i, b ((a ∘ σ) i) (y i)).card : ℝ) * t ≤
      Fintype.card (Equiv.Perm (Fin n)) * ((n + 1 : ℝ) ^ Fintype.card X *
        ∏ i, ∑ x, (empiricalType hn a).pmf x * b x (y i)) := by
  refine le_trans ?_ (sum_perm_prod_le hn a b hb y)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  calc _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          t ≤ ∏ i, b ((a ∘ σ) i) (y i)), ∏ i, b (a (σ i)) (y i) :=
        Finset.sum_le_sum fun σ hσ => (Finset.mem_filter.mp hσ).2
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun σ => Finset.prod_nonneg fun i _ => hb _ _

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
