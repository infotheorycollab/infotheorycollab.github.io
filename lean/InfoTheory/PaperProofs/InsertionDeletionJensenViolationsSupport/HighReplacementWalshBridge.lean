import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.HighReplacementWalshCore

/-!
# High-Replacement Walsh Bridge and Conditional Mutual Information Bounds

Bridges the insertion-only channel `IDS(0, 1 - u)` to the conditional density
`condDensity n k x y` given `k` kept bits, and proves the Walsh L²/L³/χ² bounds:
1. `idsProb_insOnly_eq`: exact formula for `idsProb 0 (1 - u)` in terms of `binomPMF` and `condDensity`.
2. `idsMI_insOnly_eq_sum_condMI`: exact decomposition `idsMI 0 (1 - u) n P = ∑ k, binomPMF n u k * condMI_k n k P`.
3. `condMI_k_chi2_bound`: uniform χ² majorant `n * condMI_k n k P ≤ 2^k * k^3 / Real.log 2`.
4. `condMI_k_upper` and `condMI_k_twoConst_lower`: `O_k(n^{-3/2})` Walsh asymptotic for every `k ≥ 1`,
   attained by the uniform two-constant-word prior `twoConstDist n`.
-/

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-! ### 1. Alignment Density, Conditional Output Density, and Exact Channel Bridge -/

/-- Alignment density `∏_{j : Fin k} (1 + x_{P_j} y_{2 P_j - j})` for a kept subset `P : KeptSubset n k`. -/
noncomputable def alignDensity {n k : ℕ} (P : KeptSubset n k) (x : Fin n → Bool)
    (y : Fin (2 * n - k) → Bool) : ℝ :=
  ∏ j : Fin k, (1 + boolSign (x (posOf P j)) * boolSign (y (outPos P j)))

lemma alignDensity_eq_ite {n k : ℕ} (P : KeptSubset n k) (x : Fin n → Bool)
    (y : Fin (2 * n - k) → Bool) :
    alignDensity P x y = if ∀ j : Fin k, y (outPos P j) = x (posOf P j) then (2 : ℝ) ^ k else 0 := by
  unfold alignDensity
  split_ifs with h
  · calc ∏ j : Fin k, (1 + boolSign (x (posOf P j)) * boolSign (y (outPos P j)))
        = ∏ _j : Fin k, (2 : ℝ) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [h j, boolSign_mul_self]; norm_num
      _ = (2 : ℝ) ^ k := by simp
  · push_neg at h
    obtain ⟨j0, hj0⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
    cases hx : x (posOf P j0) <;> cases hy : y (outPos P j0) <;> simp_all [boolSign]

lemma alignDensity_nonneg {n k : ℕ} (P : KeptSubset n k) (x : Fin n → Bool)
    (y : Fin (2 * n - k) → Bool) : 0 ≤ alignDensity P x y := by
  rw [alignDensity_eq_ite]; split_ifs <;> positivity

/-- Conditional output density `f_x(y)` relative to the uniform distribution `Q_k` on `{0, 1}^{2n - k}`. -/
noncomputable def condDensity (n k : ℕ) (x : Fin n → Bool) (y : Fin (2 * n - k) → Bool) : ℝ :=
  (1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k, alignDensity P x y

lemma condDensity_nonneg (n k : ℕ) (x : Fin n → Bool) (y : Fin (2 * n - k) → Bool) :
    0 ≤ condDensity n k x y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun P _ => alignDensity_nonneg P x y)

lemma condDensity_zero (n : ℕ) (x : Fin n → Bool) (y : Fin (2 * n - 0) → Bool) :
    condDensity n 0 x y = 1 := by
  unfold condDensity alignDensity
  have hcard : Fintype.card (KeptSubset n 0) = 1 := by rw [card_keptSubset, Nat.choose_zero_right]
  simp only [Nat.choose_zero_right, Nat.cast_one, div_one, one_mul, Finset.univ_eq_empty,
    Finset.prod_empty, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]

/-- Binomial probability mass `C(n, k) * u^k * (1 - u)^(n - k)`. -/
noncomputable def binomPMF (n : ℕ) (u : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * u ^ k * (1 - u) ^ (n - k)

lemma binomPMF_nonneg {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    0 ≤ binomPMF n u k := by
  unfold binomPMF
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _)) (pow_nonneg (by linarith) _)

lemma binomPMF_sum_one (n : ℕ) (u : ℝ) : ∑ k : Fin (n + 1), binomPMF n u k.1 = 1 := by
  unfold binomPMF
  rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose n k : ℝ) * u ^ k * (1 - u) ^ (n - k)) (n + 1)]
  have h1 := add_pow u (1 - u) n
  rw [show u + (1 - u) = 1 by ring, one_pow] at h1
  exact (Finset.sum_congr rfl fun k _ => by ring).trans h1.symm

lemma posOf_image {n k : ℕ} (P : KeptSubset n k) :
    Finset.univ.image (posOf P) = P.1 := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact posOf_mem P j
  · intro ha
    have hcard : (Finset.univ.image (posOf P)).card = P.1.card := by
      rw [Finset.card_image_of_injective _ (posOf_strictMono P).injective, Finset.card_univ,
        Fintype.card_fin, P.2]
    have hsub : Finset.univ.image (posOf P) ⊆ P.1 := fun x hx => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact posOf_mem P j
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    rw [← heq] at ha
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha
    exact ⟨j, hj⟩

lemma binomPMF_le_pow_div_fact {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : ℕ) :
    binomPMF n u k ≤ (n * u) ^ k / (Nat.factorial k : ℝ) := by
  unfold binomPMF
  have h1 : (1 - u) ^ (n - k) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h2 : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
    have hnat : Nat.choose n k * Nat.factorial k = n.descFactorial k := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    have hle : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
    exact_mod_cast (hnat ▸ hle)
  calc (Nat.choose n k : ℝ) * u ^ k * (1 - u) ^ (n - k)
      ≤ (Nat.choose n k : ℝ) * u ^ k * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu0 _))
    _ = (Nat.choose n k : ℝ) * u ^ k := mul_one _
    _ ≤ ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) * u ^ k :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hu0 _)
    _ = (n * u) ^ k / (Nat.factorial k : ℝ) := by rw [mul_pow, div_mul_eq_mul_div]

/-- Exact sum of `alignDensity` over `KeptSubset (n + 1) k` splits by whether `0 ∈ P`. -/
private lemma sum_alignDensity_succ {n k : ℕ} (hkn : k ≤ n + 1) (x : Fin (n + 1) → Bool)
    (b1 b2 : Bool) (ys : List Bool) (hlen : ys.length = 2 * n - k)
    (y : Fin (2 * (n + 1) - k) → Bool)
    (hy : List.ofFn y = b1 :: b2 :: ys) :
    (∑ P : KeptSubset (n + 1) k, alignDensity P x y) =
      (if hk1 : 1 ≤ k then
        (1 + boolSign (x 0) * boolSign b1) *
          ∑ P' : KeptSubset n (k - 1),
            alignDensity P' (fun i => x i.succ)
              (fun t => (b2 :: ys).get ⟨t.1, by simp [hlen]; omega⟩)
       else 0) +
      (if hkn' : k ≤ n then
        ∑ P' : KeptSubset n k,
          alignDensity P' (fun i => x i.succ)
            (fun t => ys.get ⟨t.1, by omega⟩)
       else 0) := by
  have hlen_y : (b1 :: b2 :: ys).length = 2 * (n + 1) - k := by
    have := congrArg List.length hy; simpa using this.symm
  have hy_get : ∀ t : Fin (2 * (n + 1) - k), y t = (b1 :: b2 :: ys).get ⟨t.1, by omega⟩ := by
    intro t
    have h1 : (List.ofFn y).get ⟨t.1, by simp⟩ = (b1 :: b2 :: ys).get ⟨t.1, by omega⟩ := by
      simp only [List.get_eq_getElem]
      have h2 := congrArg (fun l : List Bool => l[t.1]?) hy
      simp only [List.getElem?_eq_getElem (by simp : t.1 < (List.ofFn y).length),
        List.getElem?_eq_getElem (by omega : t.1 < (b1 :: b2 :: ys).length)] at h2
      exact Option.some.inj h2
    simpa using h1
  -- Partition `KeptSubset (n + 1) k` into `0 ∈ P.1` and `0 ∉ P.1`
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (KeptSubset (n + 1) k))
    (fun P => (0 : Fin (n + 1)) ∈ P.1)]
  congr 1
  · -- Part 1: `0 ∈ P.1`
    split_ifs with hk1
    · rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun P hP => ⟨(P.1.erase 0).preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), by
          rw [Finset.mem_filter] at hP
          have hcard_er : (P.1.erase 0).card = k - 1 := by
            rw [Finset.card_erase_of_mem hP.2, P.2]
          rw [← hcard_er]
          refine Finset.card_bij (fun i _ => i.succ)
            (fun i hi => Finset.mem_preimage.mp hi)
            (fun _ _ _ _ h => Fin.succ_injective _ h)
            (fun j hj => ?_)
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
          exact Finset.mem_preimage.mpr (by rw [Fin.succ_pred]; exact hj)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun P1 h1 P2 h2 heq => by
          rw [Finset.mem_filter] at h1 h2
          apply Subtype.ext; ext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
          · exact iff_of_true h1.2 h2.2
          · have hmem := eq_iff_iff.mp (congrArg (fun Q : KeptSubset n (k - 1) => i ∈ Q.1) heq)
            dsimp only at hmem
            constructor <;> intro hi
            · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp (hmem.mp (Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, hi⟩))))).2
            · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp (hmem.mpr (Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, hi⟩))))).2)
        (fun P' _ => by
          let S : Finset (Fin (n + 1)) := insert 0 (P'.1.image Fin.succ)
          have h0_not : (0 : Fin (n + 1)) ∉ P'.1.image Fin.succ := by simp [Fin.succ_ne_zero]
          have hScard : S.card = k := by
            rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ (Fin.succ_injective _), P'.2]
            omega
          refine ⟨⟨S, hScard⟩, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
          apply Subtype.ext; ext i
          simp [S, Finset.mem_preimage, Finset.mem_erase, Fin.succ_ne_zero])
        (fun P hP => ?_)
      rw [Finset.mem_filter] at hP
      set P' : KeptSubset n (k - 1) := ⟨(P.1.erase 0).preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), _⟩
      have hpos0 : posOf P ⟨0, by omega⟩ = 0 := by
        have hmem : (0 : Fin (n + 1)) ∈ Finset.univ.image (posOf P) := by rw [posOf_image P]; exact hP.2
        have hlt_le : posOf P ⟨0, by omega⟩ ≤ 0 := by
          obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp hmem
          rw [← hj0]
          exact (posOf_strictMono P).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        exact le_antisymm hlt_le (Fin.zero_le _)
      have hpos_succ : ∀ j : Fin (k - 1), posOf P ⟨j.1 + 1, by omega⟩ = (posOf P' j).succ := by
        let f1 : Fin (k - 1) → Fin (n + 1) := fun j => posOf P ⟨j.1 + 1, by omega⟩
        let f2 : Fin (k - 1) → Fin (n + 1) := fun j => (posOf P' j).succ
        have hf1_mono : StrictMono f1 := fun a b hab => posOf_strictMono P (Fin.mk_lt_mk.mpr (by omega))
        have hf2_mono : StrictMono f2 := fun a b hab => Fin.succ_lt_succ_iff.mpr (posOf_strictMono P' hab)
        have himg : Finset.univ.image f1 = Finset.univ.image f2 := by
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and, f1, f2]
          constructor
          · rintro ⟨j, rfl⟩
            have hne0 : posOf P ⟨j.1 + 1, by omega⟩ ≠ 0 := by
              rw [← hpos0]
              exact ne_of_gt (posOf_strictMono P (Fin.mk_lt_mk.mpr (by omega)))
            have hmem_er : posOf P ⟨j.1 + 1, by omega⟩ ∈ P.1.erase 0 :=
              Finset.mem_erase.mpr ⟨hne0, posOf_mem P _⟩
            have hmem_P' : (posOf P ⟨j.1 + 1, by omega⟩).pred hne0 ∈ P'.1 := by
              dsimp only [P']; exact Finset.mem_preimage.mpr (by rw [Fin.succ_pred]; exact hmem_er)
            rw [← posOf_image P'] at hmem_P'
            obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem_P'
            exact ⟨j', by rw [hj', Fin.succ_pred]⟩
          · rintro ⟨j', rfl⟩
            have hmem_P : (posOf P' j').succ ∈ P.1 := by
              have h1 := posOf_mem P' j'
              dsimp only [P'] at h1
              exact (Finset.mem_erase.mp (Finset.mem_preimage.mp h1)).2
            rw [← posOf_image P] at hmem_P
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem_P
            have hj0 : j.1 ≠ 0 := by
              intro h0
              have : posOf P j = 0 := by
                have heq : j = ⟨0, by omega⟩ := Fin.ext h0
                rw [heq, hpos0]
              exact Fin.succ_ne_zero _ (hj.symm.trans this)
            refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
            have heq : (⟨j.1 - 1 + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
            rw [heq, hj]
        have hcard1 : (Finset.univ.image f1).card = k - 1 := by
          rw [Finset.card_image_of_injective _ hf1_mono.injective, Finset.card_univ, Fintype.card_fin]
        have hord1 : ∀ i, (Finset.univ.image f1).orderEmbOfFin hcard1 i = f1 i := by
          have := Finset.orderEmbOfFin_unique hcard1 (fun i => Finset.mem_image_of_mem f1 (Finset.mem_univ i)) hf1_mono
          intro i; exact (congrArg (fun e => e i) this).symm
        have hord2 : ∀ i, (Finset.univ.image f1).orderEmbOfFin hcard1 i = f2 i := by
          have := Finset.orderEmbOfFin_unique hcard1
            (fun i => himg ▸ Finset.mem_image_of_mem f2 (Finset.mem_univ i)) hf2_mono
          intro i; exact (congrArg (fun e => e i) this).symm
        intro j; exact (hord1 j).symm.trans (hord2 j)
      unfold alignDensity
      have hprod_split :
          (∏ j : Fin k, (1 + boolSign (x (posOf P j)) * boolSign (y (outPos P j)))) =
          (1 + boolSign (x (posOf P ⟨0, by omega⟩)) * boolSign (y (outPos P ⟨0, by omega⟩))) *
          ∏ j : Fin (k - 1), (1 + boolSign (x (posOf P ⟨j.1 + 1, by omega⟩)) *
            boolSign (y (outPos P ⟨j.1 + 1, by omega⟩))) := by
        have hk_eq : k = (k - 1) + 1 := by omega
        let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq.symm
        rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
        rfl
      rw [hprod_split]
      congr 1
      · rw [hpos0, hy_get]
        have hout0 : (outPos P ⟨0, by omega⟩).1 = 0 := by
          change 2 * (posOf P ⟨0, by omega⟩).1 - 0 = 0; rw [hpos0]; rfl
        simp [hout0]
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [hpos_succ j, hy_get]
        have hout_eq : (outPos P ⟨j.1 + 1, by omega⟩).1 = (outPos P' j).1 + 1 := by
          change 2 * (posOf P ⟨j.1 + 1, by omega⟩).1 - (j.1 + 1) = (2 * (posOf P' j).1 - j.1) + 1
          rw [hpos_succ j]
          have hge := posOf_ge_rank P' j
          simp only [Fin.val_succ]; omega
        have hget : (b1 :: b2 :: ys).get ⟨(outPos P ⟨j.1 + 1, by omega⟩).1, by omega⟩ =
            (b2 :: ys).get ⟨(outPos P' j).1, by simp [hlen]; omega⟩ := by
          have h1 : (⟨(outPos P ⟨j.1 + 1, by omega⟩).1, by omega⟩ : Fin (b1 :: b2 :: ys).length) =
              ⟨(outPos P' j).1 + 1, by simp [hlen]; omega⟩ := Fin.ext hout_eq
          rw [h1]; rfl
        rw [hget]
    · -- `k = 0`: no `P : KeptSubset (n + 1) 0` contains `0`
      refine Finset.sum_eq_zero fun P hP => ?_
      rw [Finset.mem_filter] at hP
      have hcard := P.2
      have hpos : 0 < P.1.card := Finset.card_pos.mpr ⟨0, hP.2⟩
      omega
  · -- Part 2: `0 ∉ P.1`
    split_ifs with hkn'
    · refine Finset.sum_bij
        (fun P hP => ⟨P.1.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), by
          rw [Finset.mem_filter] at hP
          calc (P.1.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h)).card
              = P.1.card := by
                refine Finset.card_bij (fun i _ => i.succ)
                  (fun i hi => Finset.mem_preimage.mp hi)
                  (fun _ _ _ _ h => Fin.succ_injective _ h)
                  (fun j hj => ?_)
                have hj0 : j ≠ 0 := fun h0 => hP.2 (h0 ▸ hj)
                refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
                exact Finset.mem_preimage.mpr (by rw [Fin.succ_pred]; exact hj)
            _ = k := P.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun P1 h1 P2 h2 heq => by
          rw [Finset.mem_filter] at h1 h2
          apply Subtype.ext; ext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
          · exact iff_of_false h1.2 h2.2
          · have hmem := eq_iff_iff.mp (congrArg (fun Q : KeptSubset n k => i ∈ Q.1) heq)
            dsimp only at hmem
            constructor <;> intro hi
            · exact Finset.mem_preimage.mp (hmem.mp (Finset.mem_preimage.mpr hi))
            · exact Finset.mem_preimage.mp (hmem.mpr (Finset.mem_preimage.mpr hi)))
        (fun P' _ => by
          let S : Finset (Fin (n + 1)) := P'.1.image Fin.succ
          have h0_not : (0 : Fin (n + 1)) ∉ S := by simp [S, Fin.succ_ne_zero]
          have hScard : S.card = k := by
            rw [Finset.card_image_of_injective _ (Fin.succ_injective _), P'.2]
          refine ⟨⟨S, hScard⟩, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h0_not⟩, ?_⟩
          apply Subtype.ext; ext i
          dsimp only
          constructor <;> intro h
          · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp (Finset.mem_preimage.mp h)
            exact Fin.succ_injective _ heq ▸ hj
          · exact Finset.mem_preimage.mpr (Finset.mem_image_of_mem _ h))
        (fun P hP => ?_)
      rw [Finset.mem_filter] at hP
      set P' : KeptSubset n k := ⟨P.1.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective _ h), _⟩
      have hpos_succ : ∀ j : Fin k, posOf P j = (posOf P' j).succ := by
        let f1 : Fin k → Fin (n + 1) := fun j => posOf P j
        let f2 : Fin k → Fin (n + 1) := fun j => (posOf P' j).succ
        have hf1_mono : StrictMono f1 := posOf_strictMono P
        have hf2_mono : StrictMono f2 := fun a b hab => Fin.succ_lt_succ_iff.mpr (posOf_strictMono P' hab)
        have himg : Finset.univ.image f1 = Finset.univ.image f2 := by
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and, f1, f2]
          constructor
          · rintro ⟨j, rfl⟩
            have hne0 : posOf P j ≠ 0 := fun h0 => hP.2 (h0 ▸ posOf_mem P j)
            have hmem_P' : (posOf P j).pred hne0 ∈ P'.1 := by
              dsimp only [P']; exact Finset.mem_preimage.mpr (by rw [Fin.succ_pred]; exact posOf_mem P j)
            rw [← posOf_image P'] at hmem_P'
            obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem_P'
            exact ⟨j', by rw [hj', Fin.succ_pred]⟩
          · rintro ⟨j', rfl⟩
            have hmem_P : (posOf P' j').succ ∈ P.1 := by
              have h1 := posOf_mem P' j'; dsimp only [P'] at h1; exact Finset.mem_preimage.mp h1
            rw [← posOf_image P] at hmem_P
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem_P
            exact ⟨j, hj⟩
        have hcard1 : (Finset.univ.image f1).card = k := by
          rw [Finset.card_image_of_injective _ hf1_mono.injective, Finset.card_univ, Fintype.card_fin]
        have hord1 : ∀ i, (Finset.univ.image f1).orderEmbOfFin hcard1 i = f1 i := by
          have := Finset.orderEmbOfFin_unique hcard1 (fun i => Finset.mem_image_of_mem f1 (Finset.mem_univ i)) hf1_mono
          intro i; exact (congrArg (fun e => e i) this).symm
        have hord2 : ∀ i, (Finset.univ.image f1).orderEmbOfFin hcard1 i = f2 i := by
          have := Finset.orderEmbOfFin_unique hcard1
            (fun i => himg ▸ Finset.mem_image_of_mem f2 (Finset.mem_univ i)) hf2_mono
          intro i; exact (congrArg (fun e => e i) this).symm
        intro j; exact (hord1 j).symm.trans (hord2 j)
      unfold alignDensity
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hpos_succ j, hy_get]
      have hout_eq : (outPos P j).1 = (outPos P' j).1 + 2 := by
        change 2 * (posOf P j).1 - j.1 = (2 * (posOf P' j).1 - j.1) + 2
        rw [hpos_succ j]
        have hge := posOf_ge_rank P' j
        simp only [Fin.val_succ]; omega
      have hget : (b1 :: b2 :: ys).get ⟨(outPos P j).1, by omega⟩ = ys.get ⟨(outPos P' j).1, by omega⟩ := by
        have h1 : (⟨(outPos P j).1, by omega⟩ : Fin (b1 :: b2 :: ys).length) =
            ⟨(outPos P' j).1 + 2, by simp [hlen]⟩ := Fin.ext hout_eq
        rw [h1]; rfl
      rw [hget]
    · -- `k = n + 1`: every `P : KeptSubset (n + 1) (n + 1)` equals `univ`, so `0 ∈ P.1`
      refine Finset.sum_eq_zero fun P hP => ?_
      rw [Finset.mem_filter] at hP
      have hsub : P.1 = Finset.univ := Finset.eq_univ_of_card P.1 (by rw [P.2, Fintype.card_fin]; omega)
      exact absurd (hsub ▸ Finset.mem_univ 0) hP.2

/-- **Exact bridge:** For the insertion-only channel `IDS(0, 1 - u)`, outputs of length `2n - k`
(`0 ≤ k ≤ n`) have transition probability `binomPMF n u k * (1 / 2^(2n - k)) * condDensity n k x y`,
and outputs of length `< n` or `> 2n` have probability `0`. -/
theorem idsProb_insOnly_eq (u : ℝ) :
    ∀ (n : ℕ) (x : Fin n → Bool) (y : List Bool),
      (∀ (k : ℕ) (hkn : k ≤ n) (hlen : y.length = 2 * n - k),
        idsProb 0 (1 - u) (List.ofFn x) y =
          binomPMF n u k * ((1 / (2 : ℝ) ^ (2 * n - k)) *
            condDensity n k x (fun t => y.get ⟨t.1, by omega⟩))) ∧
      (y.length < n ∨ 2 * n < y.length → idsProb 0 (1 - u) (List.ofFn x) y = 0)
  | 0, x, y => by
      constructor
      · intro k hkn hlen
        have hk0 : k = 0 := by omega
        subst hk0
        have hy0 : y = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hy0
        simp [idsProb, binomPMF, condDensity_zero]
      · intro h
        cases y with
        | nil => simp at h
        | cons b ys => simp [idsProb]
  | n + 1, x, y => by
      have ih := idsProb_insOnly_eq u n (fun i => x i.succ)
      have hx : List.ofFn x = x 0 :: List.ofFn (fun i : Fin n => x i.succ) := List.ofFn_succ
      constructor
      · intro k hkn hlen
        match y with
        | [] => simp at hlen; omega
        | [b] =>
            simp only [List.length_singleton] at hlen
            have hn0 : n = 0 := by omega
            have hk1 : k = 1 := by omega
            subst hn0; subst hk1
            rw [hx]
            simp only [List.ofFn_zero, idsProb, zero_mul, zero_add, sub_zero, sub_sub_cancel,
              binomPMF, Nat.choose_self, Nat.cast_one, pow_one, Nat.sub_self, pow_zero, mul_one,
              one_mul, condDensity, div_one]
            -- `KeptSubset 1 1` is a singleton `{univ}`
            let P0 : KeptSubset 1 1 := ⟨Finset.univ, by simp⟩
            have hP_uniq : ∀ P : KeptSubset 1 1, P = P0 := fun P =>
              Subtype.ext (Finset.eq_univ_of_card P.1 (by rw [P.2]; simp))
            have hsum_P : ∑ P : KeptSubset 1 1,
                alignDensity P x (fun t => [b].get ⟨t.1, by simp⟩) =
                1 + boolSign (x 0) * boolSign b := by
              rw [Finset.sum_eq_single P0]
              · unfold alignDensity
                rw [Finset.prod_eq_single (0 : Fin 1)]
                · have hp0 : posOf P0 (0 : Fin 1) = 0 := Subsingleton.elim _ _
                  have ho0 : (outPos P0 (0 : Fin 1)).1 = 0 := by
                    have hlt := (outPos P0 (0 : Fin 1)).isLt
                    omega
                  simp [hp0, ho0, List.get_eq_getElem]
                · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro P _ hne; exact absurd (hP_uniq P) hne
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_P]
            cases hx0 : x 0 <;> cases b <;> simp [boolSign] <;> ring
        | b1 :: b2 :: ys =>
            rw [hx]
            simp only [idsProb, zero_mul, zero_add, sub_zero, sub_sub_cancel]
            simp only [List.length_cons] at hlen
            -- Use `sum_alignDensity_succ`!
            let yFn : Fin (2 * (n + 1) - k) → Bool := fun t => (b1 :: b2 :: ys).get ⟨t.1, by simp; omega⟩
            have hyFn : List.ofFn yFn = b1 :: b2 :: ys := by
              apply List.ext_getElem
              · simp; omega
              · intro i h1 h2; simp [yFn]
            have hsplit := sum_alignDensity_succ hkn x b1 b2 ys (by omega) yFn hyFn
            -- Evaluate the RHS using `binomPMF` and `condDensity`
            have hchoose_pos : (0 : ℝ) < (Nat.choose (n + 1) k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
            have hrhs_rew : binomPMF (n + 1) u k * ((1 / (2 : ℝ) ^ (2 * (n + 1) - k)) * condDensity (n + 1) k x yFn) =
                u ^ k * (1 - u) ^ (n + 1 - k) * (1 / (2 : ℝ) ^ (2 * (n + 1) - k)) *
                  ∑ P : KeptSubset (n + 1) k, alignDensity P x yFn := by
              unfold binomPMF condDensity
              have hne : (Nat.choose (n + 1) k : ℝ) ≠ 0 := ne_of_gt hchoose_pos
              field_simp
            rw [hrhs_rew, hsplit, mul_add]
            congr 1
            · -- First term: `if x 0 = b1 then u * idsProb 0 (1 - u) xs (b2 :: ys) else 0`
              split_ifs with hxb hk1 hk1
              · -- `x 0 = b1` and `1 ≤ k`
                have hih1 := (ih (b2 :: ys)).1 (k - 1) (by omega) (by simp; omega)
                rw [hih1]
                have hchoose_pos' : (0 : ℝ) < (Nat.choose n (k - 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
                have hsign : 1 + boolSign (x 0) * boolSign b1 = 2 := by rw [hxb, boolSign_mul_self]; norm_num
                rw [hsign]
                unfold binomPMF condDensity
                have hpow_u : u * u ^ (k - 1) = u ^ k := by
                  rw [← pow_succ', show k - 1 + 1 = k by omega]
                have hsub_nk : n - (k - 1) = n + 1 - k := by omega
                have hpow2 : (2 : ℝ) ^ (2 * (n + 1) - k) = 2 * (2 : ℝ) ^ (2 * n - (k - 1)) := by
                  rw [← pow_succ', show 2 * n - (k - 1) + 1 = 2 * (n + 1) - k by omega]
                rw [hsub_nk, hpow2]
                have hne : (Nat.choose n (k - 1) : ℝ) ≠ 0 := ne_of_gt hchoose_pos'
                have h2ne : (2 : ℝ) ^ (2 * n - (k - 1)) ≠ 0 := by positivity
                field_simp; rw [← hpow_u]; ring
              · -- `x 0 = b1` and `k = 0`: then `(b2 :: ys).length = 2 * n + 1 > 2 * n`, so `idsProb = 0`!
                have hih0 := (ih (b2 :: ys)).2 (Or.inr (by simp; omega))
                rw [hih0, mul_zero, mul_zero]
              · -- `x 0 ≠ b1` and `1 ≤ k`: `1 + boolSign (x 0) * boolSign b1 = 0`!
                have hsign : 1 + boolSign (x 0) * boolSign b1 = 0 := by
                  cases hx0 : x 0 <;> cases hb1 : b1 <;> simp_all [boolSign]
                rw [hsign, zero_mul, mul_zero]
              · simp
            · -- Second term: `(1 - u) / 4 * idsProb 0 (1 - u) xs ys`
              split_ifs with hkn'
              · have hih2 := (ih ys).1 k hkn' (by omega)
                rw [hih2]
                have hchoose_pos' : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn'
                unfold binomPMF condDensity
                have hpow_1u : (1 - u) * (1 - u) ^ (n - k) = (1 - u) ^ (n + 1 - k) := by
                  rw [← pow_succ', show n - k + 1 = n + 1 - k by omega]
                have hpow2 : (2 : ℝ) ^ (2 * (n + 1) - k) = 4 * (2 : ℝ) ^ (2 * n - k) := by
                  have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
                  rw [this, ← pow_add, show 2 + (2 * n - k) = 2 * (n + 1) - k by omega]
                rw [hpow2]
                have hne : (Nat.choose n k : ℝ) ≠ 0 := ne_of_gt hchoose_pos'
                have h2ne : (2 : ℝ) ^ (2 * n - k) ≠ 0 := by positivity
                field_simp; rw [← hpow_1u]; ring
              · -- `k = n + 1`: `ys.length = 2n - (n + 1) = n - 1 < n`, so `idsProb = 0`!
                have hih0 := (ih ys).2 (Or.inl (by omega))
                rw [hih0, mul_zero, mul_zero]
      · intro h
        match y with
        | [] => rw [hx]; simp [idsProb]
        | [b] =>
            rw [hx]; simp only [idsProb, zero_mul, zero_add, sub_zero, sub_sub_cancel]
            simp only [List.length_singleton] at h
            have hih0 := (ih []).2 (Or.inl (by simp; omega))
            split_ifs <;> simp [hih0]
        | b1 :: b2 :: ys =>
            rw [hx]; simp only [idsProb, zero_mul, zero_add, sub_zero, sub_sub_cancel]
            simp only [List.length_cons] at h
            have h1 : (b2 :: ys).length < n ∨ 2 * n < (b2 :: ys).length := by simp; omega
            have h2 : ys.length < n ∨ 2 * n < ys.length := by omega
            rw [(ih (b2 :: ys)).2 h1, (ih ys).2 h2]
            split_ifs <;> simp

/-! ### 2. Conditional Divergence `condDiv` and Exact Layer Decomposition of `idsMI` -/

/-- Relative entropy (in bits) `D_2(f Q_m || Q_m) = (1 / 2^m) ∑_y f(y) log_2 f(y)` of a density `f`
with respect to the uniform distribution `Q_m` on `{0, 1}^m`. -/
noncomputable def condDiv (n k : ℕ) (f : (Fin (2 * n - k) → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y * Real.logb 2 (f y)

/-- Average conditional density `f̄(y) = ∑_x P(x) f_x(y)`. -/
noncomputable def avgCondDensity (n k : ℕ) (P_in : ProbDist (Fin n → Bool))
    (y : Fin (2 * n - k) → Bool) : ℝ :=
  ∑ x : Fin n → Bool, P_in.pmf x * condDensity n k x y

/-- Conditional mutual information `I_P(X^n; Y | K = k)` (in bits). -/
noncomputable def condMI_k (n k : ℕ) (P_in : ProbDist (Fin n → Bool)) : ℝ :=
  (∑ x : Fin n → Bool, P_in.pmf x * condDiv n k (condDensity n k x)) -
    condDiv n k (avgCondDensity n k P_in)

lemma condDensity_avg_one {n k : ℕ} (hkn : k ≤ n) (x : Fin n → Bool) :
    (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, condDensity n k x y = 1 := by
  unfold condDensity
  rw [← Finset.mul_sum, Finset.sum_comm]
  have halign_avg : ∀ P : KeptSubset n k,
      (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, alignDensity P x y = 1 := by
    intro P
    -- Expand `alignDensity P x y = ∏_j (1 + ...)` via `Finset.prod_one_add`!
    have hexp : ∀ y : Fin (2 * n - k) → Bool,
        alignDensity P x y =
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          (∏ j ∈ A, boolSign (x (posOf P j))) * (∏ j ∈ A, boolSign (y (outPos P j))) := by
      intro y; unfold alignDensity
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun A _ => by rw [Finset.prod_mul_distrib]
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_eq_single (∅ : Finset (Fin k))]
    · simp [Fintype.card_pi, Fintype.card_bool]
    · intro A hA hne
      rw [← Finset.mul_sum, mul_left_comm]
      have himg_eq : ∀ y : Fin (2 * n - k) → Bool,
          (∏ j ∈ A, boolSign (y (outPos P j))) = ∏ t ∈ A.image (outPos P), boolSign (y t) := fun y =>
        (Finset.prod_image (f := fun t => boolSign (y t))
          (fun a _ b _ h => (outPos_strictMono P).injective h)).symm
      simp_rw [himg_eq]
      rw [uniform_expectation_prod_boolSign]
      have hne' : A.image (outPos P) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ((Finset.nonempty_iff_ne_empty.mpr hne).image (outPos P))
      simp [hne']
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h
  have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  calc (1 / (2 : ℝ) ^ (2 * n - k)) * ((1 / (Nat.choose n k : ℝ)) *
        ∑ P : KeptSubset n k, ∑ y : Fin (2 * n - k) → Bool, alignDensity P x y)
      = (1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k,
          ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, alignDensity P x y) := by
        rw [← Finset.mul_sum]; ring
    _ = (1 / (Nat.choose n k : ℝ)) * ∑ _P : KeptSubset n k, (1 : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun P _ => halign_avg P
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_keptSubset, nsmul_eq_mul, mul_one]
        have hne : (Nat.choose n k : ℝ) ≠ 0 := ne_of_gt hchoose_pos
        field_simp

lemma avgCondDensity_nonneg (n k : ℕ) (P_in : ProbDist (Fin n → Bool))
    (y : Fin (2 * n - k) → Bool) : 0 ≤ avgCondDensity n k P_in y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (P_in.nonneg x) (condDensity_nonneg n k x y)

lemma avgCondDensity_avg_one {n k : ℕ} (hkn : k ≤ n) (P_in : ProbDist (Fin n → Bool)) :
    (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, avgCondDensity n k P_in y = 1 := by
  unfold avgCondDensity
  rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ x : Fin n → Bool, (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, P_in.pmf x * condDensity n k x y
      = ∑ x : Fin n → Bool, P_in.pmf x * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, condDensity n k x y) :=
        Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]; ring
    _ = ∑ x : Fin n → Bool, P_in.pmf x * 1 := Finset.sum_congr rfl fun x _ => by rw [condDensity_avg_one hkn x]
    _ = 1 := by simp [P_in.sum_one]

/-- Nonnegativity of `condDiv n k f` (Gibbs' inequality for densities with mean 1). -/
lemma condDiv_nonneg {n k : ℕ} {f : (Fin (2 * n - k) → Bool) → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y)
    (hf_avg : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y = 1) :
    0 ≤ condDiv n k f := by
  unfold condDiv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ y : Fin (2 * n - k) → Bool, f y - 1 ≤ f y * Real.log (f y) := by
    intro y
    rcases eq_or_lt_of_le (hf_nn y) with h0 | hpos
    · rw [← h0]; simp
    · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
      have hne : f y ≠ 0 := ne_of_gt hpos
      have h3 : f y * ((f y)⁻¹ - 1) = 1 - f y := by field_simp
      linarith
  have hsum : 0 ≤ (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y * Real.log (f y) := by
    have h1 : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (f y - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
        mul_sub, hf_avg]
      have hne : (2 : ℝ) ^ (2 * n - k) ≠ 0 := by positivity
      field_simp; ring
    have h2 : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (f y - 1) ≤
        (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y * Real.log (f y) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hterm y) (by positivity)
    linarith
  have hconv : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y * Real.logb 2 (f y) =
      ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y * Real.log (f y)) / Real.log 2 := by
    simp only [Real.logb, ← mul_div_assoc]; rw [← Finset.sum_div, mul_div_assoc]
  rw [hconv]
  exact div_nonneg hsum (le_of_lt hlog2)

/-- χ² upper bound on `condDiv`: `condDiv n k f ≤ (1 / Real.log 2) * E[(f - 1)^2]`. -/
lemma condDiv_le_chi2 {n k : ℕ} {f : (Fin (2 * n - k) → Bool) → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y)
    (hf_avg : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y = 1) :
    condDiv n k f ≤
      (1 / Real.log 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (f y - 1) ^ 2) := by
  unfold condDiv
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ y : Fin (2 * n - k) → Bool, f y * Real.log (f y) ≤ (f y - 1) + (f y - 1) ^ 2 := by
    intro y
    rcases eq_or_lt_of_le (hf_nn y) with h0 | hpos
    · rw [← h0]; norm_num
    · have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
      linarith [show f y * (f y - 1) = (f y - 1) + (f y - 1) ^ 2 by ring]
  have hmean0 : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (f y - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
      mul_sub, hf_avg]
    have hne : (2 : ℝ) ^ (2 * n - k) ≠ 0 := by positivity
    field_simp; ring
  have hsum : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y * Real.log (f y) ≤
      (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (f y - 1) ^ 2 := by
    calc (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y * Real.log (f y)
        ≤ (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, ((f y - 1) + (f y - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hterm y) (by positivity)
      _ = (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (f y - 1) +
          (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (f y - 1) ^ 2 := by
          rw [Finset.sum_add_distrib, mul_add]
      _ = (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (f y - 1) ^ 2 := by
          rw [hmean0, zero_add]
  have hconv : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y * Real.logb 2 (f y) =
      (1 / Real.log 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, f y * Real.log (f y)) := by
    simp only [Real.logb, ← mul_div_assoc]; rw [← Finset.sum_div]; ring
  rw [hconv]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

lemma condMI_k_zero (n : ℕ) (P_in : ProbDist (Fin n → Bool)) : condMI_k n 0 P_in = 0 := by
  unfold condMI_k avgCondDensity
  have h1 : ∀ x, condDiv n 0 (condDensity n 0 x) = 0 := fun x => by
    unfold condDiv; simp [condDensity_zero]
  have h2 : (fun y => ∑ x : Fin n → Bool, P_in.pmf x * condDensity n 0 x y) = fun _ => 1 := by
    ext y; simp [condDensity_zero, P_in.sum_one]
  simp only [h1, h2, mul_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero]
  unfold condDiv; simp [Real.logb_one]

lemma condMI_k_le_avg_condDiv {n k : ℕ} (hkn : k ≤ n) (P_in : ProbDist (Fin n → Bool)) :
    condMI_k n k P_in ≤ ∑ x : Fin n → Bool, P_in.pmf x * condDiv n k (condDensity n k x) := by
  unfold condMI_k
  have hnn := condDiv_nonneg (avgCondDensity_nonneg n k P_in) (avgCondDensity_avg_one hkn P_in)
  linarith

/-- **Exact layer decomposition of `idsMI 0 (1 - u) n P_in`** into `∑_k Bin(n, u)(k) * condMI_k n k P_in`. -/
theorem idsMI_insOnly_eq_sum_condMI {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (P_in : ProbDist (Fin n → Bool)) :
    idsMI 0 (1 - u) n P_in = ∑ k : Fin (n + 1), binomPMF n u k.1 * condMI_k n k.1 P_in := by
  unfold idsMI
  dsimp only
  have h_len_split : ∀ (f : Fin (2 * n + 1) → ℝ), (∀ ℓ : Fin (2 * n + 1), ℓ.1 < n → f ℓ = 0) →
      (∑ ℓ : Fin (2 * n + 1), f ℓ) = ∑ k : Fin (n + 1), f ⟨2 * n - k.1, by omega⟩ := by
    intro f hf
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * n + 1))) (fun ℓ => n ≤ ℓ.1)]
    have h0 : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (2 * n + 1) => ¬ n ≤ ℓ.1), f ℓ = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ => hf ℓ (by rw [Finset.mem_filter] at hℓ; omega)
    rw [h0, add_zero]
    refine Finset.sum_bij (fun ℓ hℓ => ⟨2 * n - ℓ.1, by rw [Finset.mem_filter] at hℓ; have := ℓ.isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun ℓ1 h1 ℓ2 h2 heq => by
        rw [Finset.mem_filter] at h1 h2
        have h1' := ℓ1.isLt; have h2' := ℓ2.isLt
        have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
      (fun k _ => by
        have hk := k.isLt
        exact ⟨⟨2 * n - k.1, by omega⟩, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
      (fun ℓ hℓ => by
        rw [Finset.mem_filter] at hℓ
        have := ℓ.isLt
        congr 1; exact Fin.ext (by dsimp; omega))
  have hneg_mul : ∀ {a b : ℝ}, 0 < a → 0 ≤ b →
      negPLogP (a * b) = -(a * b * Real.logb 2 a) + a * negPLogP b := by
    intro a b ha hb
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [negPLogP]
    · unfold negPLogP log2
      rw [if_neg (not_le.mpr (mul_pos ha hb_pos)), if_neg (not_le.mpr hb_pos),
        Real.log_mul (ne_of_gt ha) (ne_of_gt hb_pos), Real.logb]
      ring
  have hneg_eq : ∀ {b : ℝ}, 0 ≤ b → negPLogP b = -(b * Real.logb 2 b) := by
    intro b hb
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [negPLogP]
    · unfold negPLogP log2; rw [if_neg (not_le.mpr hb_pos), Real.logb]; ring
  rw [Fintype.sum_sigma]
  have hY_rew : (∑ ℓ : Fin (2 * n + 1), ∑ y : Fin ℓ.1 → Bool,
      negPLogP (∑ x : Fin n → Bool, P_in.pmf x * idsProb 0 (1 - u) (List.ofFn x) (List.ofFn y))) =
      ∑ k : Fin (n + 1), ∑ y : Fin (2 * n - k.1) → Bool,
        negPLogP (binomPMF n u k.1 * (1 / (2 : ℝ) ^ (2 * n - k.1)) * avgCondDensity n k.1 P_in y) := by
    rw [h_len_split _ (fun ℓ hℓ => by
      refine Finset.sum_eq_zero fun y _ => ?_
      have h0 : (∑ x : Fin n → Bool, P_in.pmf x * idsProb 0 (1 - u) (List.ofFn x) (List.ofFn y)) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          rw [(idsProb_insOnly_eq u n x (List.ofFn y)).2 (Or.inl (by simp; exact hℓ)), mul_zero]
      rw [h0]; simp [negPLogP])]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
    have hkn : k.1 ≤ n := by omega
    congr 1
    unfold avgCondDensity; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(idsProb_insOnly_eq u n x (List.ofFn y)).1 k.1 hkn (by simp)]
    have hfn : (fun t : Fin (2 * n - k.1) => (List.ofFn y).get ⟨t.1, by simp⟩) = y := by ext t; simp
    rw [hfn]; ring
  have hYX_rew : (∑ x : Fin n → Bool, P_in.pmf x *
      ∑ y : (Σ ℓ : Fin (2 * n + 1), Fin ℓ.1 → Bool),
        negPLogP (idsProb 0 (1 - u) (List.ofFn x) (List.ofFn y.2))) =
      ∑ k : Fin (n + 1), ∑ x : Fin n → Bool, P_in.pmf x *
        ∑ y : Fin (2 * n - k.1) → Bool,
          negPLogP (binomPMF n u k.1 * (1 / (2 : ℝ) ^ (2 * n - k.1)) * condDensity n k.1 x y) := by
    have h1 : ∀ x : Fin n → Bool,
        (∑ y : (Σ ℓ : Fin (2 * n + 1), Fin ℓ.1 → Bool),
          negPLogP (idsProb 0 (1 - u) (List.ofFn x) (List.ofFn y.2))) =
        ∑ k : Fin (n + 1), ∑ y : Fin (2 * n - k.1) → Bool,
          negPLogP (binomPMF n u k.1 * (1 / (2 : ℝ) ^ (2 * n - k.1)) * condDensity n k.1 x y) := by
      intro x; rw [Fintype.sum_sigma]
      rw [h_len_split _ (fun ℓ hℓ => Finset.sum_eq_zero fun y _ => by
        rw [(idsProb_insOnly_eq u n x (List.ofFn y)).2 (Or.inl (by simp; exact hℓ))]; simp [negPLogP])]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
      have hkn : k.1 ≤ n := by omega
      rw [(idsProb_insOnly_eq u n x (List.ofFn y)).1 k.1 hkn (by simp)]
      have hfn : (fun t : Fin (2 * n - k.1) => (List.ofFn y).get ⟨t.1, by simp⟩) = y := by ext t; simp
      rw [hfn, mul_assoc]
    simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hY_rew, hYX_rew, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkn : k.1 ≤ n := by omega
  rcases eq_or_lt_of_le (binomPMF_nonneg hu0 hu1 k.1) with hbk0 | hbk_pos
  · rw [← hbk0]; simp [negPLogP]
  · set a : ℝ := binomPMF n u k.1 * (1 / (2 : ℝ) ^ (2 * n - k.1))
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hY_k : (∑ y : Fin (2 * n - k.1) → Bool, negPLogP (a * avgCondDensity n k.1 P_in y)) =
        -(binomPMF n u k.1 * Real.logb 2 a) - binomPMF n u k.1 * condDiv n k.1 (avgCondDensity n k.1 P_in) := by
      simp_rw [fun y => hneg_mul ha_pos (avgCondDensity_nonneg n k.1 P_in y),
        fun y => hneg_eq (avgCondDensity_nonneg n k.1 P_in y)]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ y : Fin (2 * n - k.1) → Bool, -(a * avgCondDensity n k.1 P_in y * Real.logb 2 a)) =
          -(binomPMF n u k.1 * Real.logb 2 a) := by
        have hsum1 := avgCondDensity_avg_one hkn P_in
        calc (∑ y : Fin (2 * n - k.1) → Bool, -(a * avgCondDensity n k.1 P_in y * Real.logb 2 a))
            = -(binomPMF n u k.1 * Real.logb 2 a * ((1 / (2 : ℝ) ^ (2 * n - k.1)) *
                ∑ y : Fin (2 * n - k.1) → Bool, avgCondDensity n k.1 P_in y)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun y _ => by dsimp only [a]; ring
          _ = -(binomPMF n u k.1 * Real.logb 2 a) := by rw [hsum1, mul_one]
      have h2 : (∑ y : Fin (2 * n - k.1) → Bool, a * -(avgCondDensity n k.1 P_in y * Real.logb 2 (avgCondDensity n k.1 P_in y))) =
          -(binomPMF n u k.1 * condDiv n k.1 (avgCondDensity n k.1 P_in)) := by
        unfold condDiv; dsimp only [a]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [h1, h2]; ring
    have hYX_k : (∑ x : Fin n → Bool, P_in.pmf x *
        ∑ y : Fin (2 * n - k.1) → Bool, negPLogP (a * condDensity n k.1 x y)) =
        -(binomPMF n u k.1 * Real.logb 2 a) -
        binomPMF n u k.1 * ∑ x : Fin n → Bool, P_in.pmf x * condDiv n k.1 (condDensity n k.1 x) := by
      have hx_k : ∀ x : Fin n → Bool,
          (∑ y : Fin (2 * n - k.1) → Bool, negPLogP (a * condDensity n k.1 x y)) =
          -(binomPMF n u k.1 * Real.logb 2 a) - binomPMF n u k.1 * condDiv n k.1 (condDensity n k.1 x) := by
        intro x
        simp_rw [fun y => hneg_mul ha_pos (condDensity_nonneg n k.1 x y),
          fun y => hneg_eq (condDensity_nonneg n k.1 x y)]
        rw [Finset.sum_add_distrib]
        have h1 : (∑ y : Fin (2 * n - k.1) → Bool, -(a * condDensity n k.1 x y * Real.logb 2 a)) =
            -(binomPMF n u k.1 * Real.logb 2 a) := by
          have hsum1 := condDensity_avg_one hkn x
          calc (∑ y : Fin (2 * n - k.1) → Bool, -(a * condDensity n k.1 x y * Real.logb 2 a))
              = -(binomPMF n u k.1 * Real.logb 2 a * ((1 / (2 : ℝ) ^ (2 * n - k.1)) *
                  ∑ y : Fin (2 * n - k.1) → Bool, condDensity n k.1 x y)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun y _ => by dsimp only [a]; ring
            _ = -(binomPMF n u k.1 * Real.logb 2 a) := by rw [hsum1, mul_one]
        have h2 : (∑ y : Fin (2 * n - k.1) → Bool, a * -(condDensity n k.1 x y * Real.logb 2 (condDensity n k.1 x y))) =
            -(binomPMF n u k.1 * condDiv n k.1 (condDensity n k.1 x)) := by
          unfold condDiv; dsimp only [a]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [h1, h2]; ring
      simp_rw [hx_k, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P_in.sum_one, one_mul]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hY_k, hYX_k]; unfold condMI_k; ring

/-! ### 3. Walsh Decomposition, Orthogonality, L² / L³ / χ² Bounds -/

/-- Degree-one Walsh coefficient `c_t(x)` of `condDensity n k x`. -/
noncomputable def degOneCoeff (n k : ℕ) (x : Fin n → Bool) (t : Fin (2 * n - k)) : ℝ :=
  (1 / (Nat.choose n k : ℝ)) *
    ∑ P : KeptSubset n k, ∑ j : Fin k, if outPos P j = t then boolSign (x (posOf P j)) else 0

/-- Degree-one Walsh component `L_x(y) = ∑_t c_t(x) y_t`. -/
noncomputable def degOne (n k : ℕ) (x : Fin n → Bool) (y : Fin (2 * n - k) → Bool) : ℝ :=
  ∑ t : Fin (2 * n - k), degOneCoeff n k x t * boolSign (y t)

/-- Degree-`≥ 2` Walsh component `H_x(y) = f_x(y) - 1 - L_x(y)`. -/
noncomputable def degHigh (n k : ℕ) (x : Fin n → Bool) (y : Fin (2 * n - k) → Bool) : ℝ :=
  condDensity n k x y - 1 - degOne n k x y

lemma abs_degOneCoeff_le_pHit (n k : ℕ) (x : Fin n → Bool) (t : Fin (2 * n - k)) :
    |degOneCoeff n k x t| ≤ pHit n k t := by
  unfold degOneCoeff pHit
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (Nat.choose n k : ℝ)), one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc |∑ P : KeptSubset n k, ∑ j : Fin k, if outPos P j = t then boolSign (x (posOf P j)) else 0|
      ≤ ∑ P : KeptSubset n k, |∑ j : Fin k, if outPos P j = t then boolSign (x (posOf P j)) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ P : KeptSubset n k, if t ∈ outSet P then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun P _ => ?_
        split_ifs with ht
        · obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp ht
          rw [Finset.sum_eq_single j0]
          · rw [if_pos hj0, abs_boolSign]
          · intro j _ hne
            have : outPos P j ≠ t := fun h => hne ((outPos_strictMono P).injective (h.trans hj0.symm))
            rw [if_neg this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          · simp
          · intro j _
            have : outPos P j ≠ t := fun h => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
            rw [if_neg this]
    _ = ((Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card : ℝ) := by
        rw [Finset.card_filter]; push_cast; rfl

lemma degOneCoeff_const (n k : ℕ) (b : Bool) (t : Fin (2 * n - k)) :
    degOneCoeff n k (fun _ => b) t = boolSign b * pHit n k t := by
  unfold degOneCoeff pHit
  have hsum : (∑ P : KeptSubset n k, ∑ j : Fin k, if outPos P j = t then boolSign b else 0) =
      boolSign b * ((Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs with ht
    · obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp ht
      rw [Finset.sum_eq_single j0]
      · rw [if_pos hj0, mul_one]
      · intro j _ hne
        have : outPos P j ≠ t := fun h => hne ((outPos_strictMono P).injective (h.trans hj0.symm))
        rw [if_neg this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [mul_zero, Finset.sum_eq_zero]
      intro j _
      have : outPos P j ≠ t := fun h => ht (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
      rw [if_neg this]
  rw [hsum]; ring

lemma sum_degOneCoeff_sq_le (n k : ℕ) (x : Fin n → Bool) :
    ∑ t : Fin (2 * n - k), (degOneCoeff n k x t) ^ 2 ≤ ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2 := by
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← sq_abs (degOneCoeff n k x t)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_degOneCoeff_le_pHit n k x t) 2

lemma sum_pHit_sq_le (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2 ≤ (k : ℝ) ^ 3 / (n : ℝ) := by
  have hsum_p : ∑ t : Fin (2 * n - k), pHit n k t = (k : ℝ) := by
    unfold pHit
    rw [← Finset.sum_div]
    have hcard : (∑ t : Fin (2 * n - k), (Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card) =
        Nat.choose n k * k := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc (∑ P : KeptSubset n k, ∑ t : Fin (2 * n - k), if t ∈ outSet P then (1 : ℕ) else 0)
          = ∑ P : KeptSubset n k, (outSet P).card :=
            Finset.sum_congr rfl fun P _ => by simp
        _ = ∑ _P : KeptSubset n k, k := Finset.sum_congr rfl fun P _ => outSet_card P
        _ = Nat.choose n k * k := by rw [Finset.sum_const, Finset.card_univ, card_keptSubset, smul_eq_mul]
    have hcast : (∑ t : Fin (2 * n - k), ((Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card : ℝ)) =
        (Nat.choose n k : ℝ) * (k : ℝ) := by exact_mod_cast hcard
    rw [hcast]
    have hpos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    field_simp
  calc ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2
      ≤ ∑ t : Fin (2 * n - k), pHit n k t * ((k : ℝ) ^ 2 / (n : ℝ)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [sq]; exact mul_le_mul_of_nonneg_left (pHit_le n k hk hkn t) (pHit_nonneg _ _ _)
    _ = (∑ t : Fin (2 * n - k), pHit n k t) * ((k : ℝ) ^ 2 / (n : ℝ)) := by rw [← Finset.sum_mul]
    _ = (k : ℝ) ^ 3 / (n : ℝ) := by rw [hsum_p]; ring

/-- Explicit Walsh expansion of `degHigh n k x y` as the average over `P` of all `|A| ≥ 2` Walsh terms. -/
lemma degHigh_eq_walsh {n k : ℕ} (hkn : k ≤ n) (x : Fin n → Bool) (y : Fin (2 * n - k) → Bool) :
    degHigh n k x y =
      (1 / (Nat.choose n k : ℝ)) *
        ∑ P : KeptSubset n k,
          ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
            (∏ j ∈ A, boolSign (x (posOf P j))) * (∏ j ∈ A, boolSign (y (outPos P j))) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  -- First express `condDensity` via `Finset.prod_one_add`
  have hcd : condDensity n k x y =
      (1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k,
        (1 + (∑ j : Fin k, boolSign (x (posOf P j)) * boolSign (y (outPos P j))) +
          ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
            (∏ j ∈ A, boolSign (x (posOf P j))) * (∏ j ∈ A, boolSign (y (outPos P j)))) := by
    unfold condDensity
    congr 1; refine Finset.sum_congr rfl fun P _ => ?_
    unfold alignDensity
    rw [Finset.prod_one_add]
    have hsplit : (Finset.univ : Finset (Fin k)).powerset =
        {∅} ∪ ((Finset.univ : Finset (Fin k)).powerset.filter (fun A => A.card = 1) ∪
               (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card)) := by
      ext A; simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_filter, true_and]
      rcases Nat.lt_trichotomy A.card 1 with h0 | h1 | h2
      · left; exact Finset.card_eq_zero.mp (by omega)
      · right; left; exact h1
      · right; right; omega
    have hd1 : Disjoint ({∅} : Finset (Finset (Fin k)))
        ((Finset.univ : Finset (Fin k)).powerset.filter (fun A => A.card = 1) ∪
         (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card)) := by
      rw [Finset.disjoint_left]; intro A h1 h2
      rw [Finset.mem_singleton] at h1; subst h1
      simp only [Finset.mem_union, Finset.mem_filter, Finset.card_empty] at h2; omega
    have hd2 : Disjoint
        ((Finset.univ : Finset (Fin k)).powerset.filter (fun A => A.card = 1))
        ((Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card)) := by
      rw [Finset.disjoint_left]; intro A h1 h2
      rw [Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, Finset.prod_empty,
      ← add_assoc]
    congr 1
    · congr 1
      symm
      refine Finset.sum_bij (fun (j : Fin k) _ => ({j} : Finset (Fin k)))
        (fun j _ => by simp)
        (fun j1 _ j2 _ h => Finset.singleton_injective h)
        (fun A hA => by
          rw [Finset.mem_filter] at hA
          obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hA.2
          exact ⟨j, Finset.mem_univ _, rfl⟩)
        (fun j _ => by simp)
    · refine Finset.sum_congr rfl fun A _ => Finset.prod_mul_distrib
  -- Now compare `degOne n k x y` with `(1 / C(n, k)) ∑_P ∑_j x_{P_j} y_{outPos P j}`!
  have hdeg1 : degOne n k x y =
      (1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k,
        ∑ j : Fin k, boolSign (x (posOf P j)) * boolSign (y (outPos P j)) := by
    unfold degOne degOneCoeff
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (outPos P j)]
    · simp
    · intro t _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold degHigh
  rw [hcd, hdeg1]
  simp_rw [Finset.sum_add_distrib, mul_add]
  have h1 : (1 / (Nat.choose n k : ℝ)) * ∑ _P : KeptSubset n k, (1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_keptSubset, nsmul_eq_mul, mul_one]
    field_simp
  rw [h1]; ring

/-- Uniform expectation of `degOne n k x y` is `0`. -/
lemma expectation_degOne_eq_zero (n k : ℕ) (x : Fin n → Bool) :
    (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, degOne n k x y = 0 := by
  unfold degOne
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  have hprod : ∀ y : Fin (2 * n - k) → Bool, boolSign (y t) = ∏ s ∈ ({t} : Finset (Fin (2 * n - k))), boolSign (y s) :=
    fun y => (Finset.prod_singleton _ _).symm
  simp_rw [hprod]
  rw [uniform_expectation_prod_boolSign]
  simp

/-- Uniform expectation of `degOne * degHigh` is `0` (orthogonality). -/
lemma expectation_degOne_mul_degHigh_eq_zero {n k : ℕ} (hkn : k ≤ n) (x : Fin n → Bool) :
    (1 / (2 : ℝ) ^ (2 * n - k)) *
      ∑ y : Fin (2 * n - k) → Bool, degOne n k x y * degHigh n k x y = 0 := by
  simp_rw [degHigh_eq_walsh hkn x]
  unfold degOne
  have hterm : ∀ y : Fin (2 * n - k) → Bool,
      (∑ t : Fin (2 * n - k), degOneCoeff n k x t * boolSign (y t)) *
        ((1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k,
          ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
            (∏ j ∈ A, boolSign (x (posOf P j))) * (∏ j ∈ A, boolSign (y (outPos P j)))) =
      (1 / (Nat.choose n k : ℝ)) * ∑ t : Fin (2 * n - k), ∑ P : KeptSubset n k,
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
          (degOneCoeff n k x t * ∏ j ∈ A, boolSign (x (posOf P j))) *
            (boolSign (y t) * ∏ j ∈ A, boolSign (y (outPos P j))) := by
    intro y
    rw [mul_left_comm]; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => by ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_eq_zero_of_right _ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_eq_zero fun P _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_eq_zero fun A hA => ?_
  rw [Finset.mem_filter] at hA
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_eq_zero_of_right _ ?_
  -- `boolSign (y t) * ∏_{j ∈ A} boolSign (y (outPos P j)) = ∏_{s ∈ symmDiff {t} (A.image (outPos P))} boolSign (y s)`
  let B : Finset (Fin (2 * n - k)) := A.image (outPos P)
  have hBcard : 2 ≤ B.card := by
    rw [Finset.card_image_of_injective _ (outPos_strictMono P).injective]; exact hA.2
  have hsd_ne : symmDiff ({t} : Finset (Fin (2 * n - k))) B ≠ ∅ := by
    intro h0
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at h0
    have hcard : ({t} : Finset (Fin (2 * n - k))).card = B.card := congrArg Finset.card h0
    simp only [Finset.card_singleton] at hcard; omega
  have hprod_eq : ∀ y : Fin (2 * n - k) → Bool,
      boolSign (y t) * ∏ j ∈ A, boolSign (y (outPos P j)) =
      ∏ s ∈ symmDiff ({t} : Finset (Fin (2 * n - k))) B, boolSign (y s) := by
    intro y
    have h1 : (∏ j ∈ A, boolSign (y (outPos P j))) = ∏ s ∈ B, boolSign (y s) :=
      (Finset.prod_image (f := fun s => boolSign (y s))
        (fun a _ b _ h => (outPos_strictMono P).injective h)).symm
    rw [h1]
    by_cases htB : t ∈ B
    · have hsd : symmDiff ({t} : Finset (Fin (2 * n - k))) B = B.erase t := by
        ext s; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (⟨rfl, h⟩ | ⟨hs, hne⟩)
          · exact absurd htB h
          · exact ⟨hne, hs⟩
        · rintro ⟨hne, hs⟩; exact Or.inr ⟨hs, hne⟩
      rw [hsd, ← Finset.mul_prod_erase B (fun s => boolSign (y s)) htB, ← mul_assoc, boolSign_mul_self, one_mul]
    · have hsd : symmDiff ({t} : Finset (Fin (2 * n - k))) B = insert t B := by
        ext s; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨hs, _⟩)
          · exact Or.inl rfl
          · exact Or.inr hs
        · rintro (rfl | hs)
          · exact Or.inl ⟨rfl, htB⟩
          · exact Or.inr ⟨hs, fun h => htB (h ▸ hs)⟩
      rw [hsd, Finset.prod_insert htB]
  simp_rw [hprod_eq]
  rw [uniform_expectation_prod_boolSign, if_neg hsd_ne]

/-- Exact L² norm of `degOne`: `E_y[(degOne n k x y)^2] = ∑_t (degOneCoeff n k x t)^2`. -/
lemma expectation_degOne_sq (n k : ℕ) (x : Fin n → Bool) :
    (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (degOne n k x y) ^ 2 =
      ∑ t : Fin (2 * n - k), (degOneCoeff n k x t) ^ 2 := by
  unfold degOne
  have hsq : ∀ y : Fin (2 * n - k) → Bool,
      (∑ t : Fin (2 * n - k), degOneCoeff n k x t * boolSign (y t)) ^ 2 =
      ∑ t1 : Fin (2 * n - k), ∑ t2 : Fin (2 * n - k),
        (degOneCoeff n k x t1 * degOneCoeff n k x t2) * (boolSign (y t1) * boolSign (y t2)) := by
    intro y; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t2 _ => by ring
  simp_rw [hsq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t1 _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [Finset.sum_eq_single t1]
  · simp_rw [boolSign_mul_self, mul_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, sq]
    have hne : (2 : ℝ) ^ (2 * n - k) ≠ 0 := by positivity
    field_simp
  · intro t2 _ hne
    rw [← Finset.mul_sum, mul_left_comm]
    refine mul_eq_zero_of_right _ ?_
    have hprod : ∀ y : Fin (2 * n - k) → Bool,
        boolSign (y t1) * boolSign (y t2) = ∏ s ∈ ({t1, t2} : Finset (Fin (2 * n - k))), boolSign (y s) :=
      fun y => (Finset.prod_pair (f := fun s => boolSign (y s)) (Ne.symm hne)).symm
    simp_rw [hprod]
    rw [uniform_expectation_prod_boolSign]
    have hne' : ({t1, t2} : Finset (Fin (2 * n - k))) ≠ ∅ := by simp
    rw [if_neg hne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Uniform L² bound on `degHigh`: `E_y[(degHigh n k x y)^2] ≤ 2^k * Pr(|outSet P ∩ outSet P'| ≥ 2)`.
In particular, for `k ≤ 1` it is `0`, and for `2 ≤ k ≤ n` it is `≤ 2^k * k^6 / (n * (n - 1))`. -/
lemma expectation_degHigh_sq_le {n k : ℕ} (hkn : k ≤ n) (x : Fin n → Bool) :
    (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (degHigh n k x y) ^ 2 ≤
      if 2 ≤ k then (2 : ℝ) ^ k * ((k : ℝ) ^ 6 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) else 0 := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  by_cases hk2 : 2 ≤ k
  · rw [if_pos hk2]
    -- Expand `degHigh^2` using `degHigh_eq_walsh`!
    simp_rw [degHigh_eq_walsh hkn x]
    have hsq : ∀ y : Fin (2 * n - k) → Bool,
        ((1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k,
          ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
            (∏ j ∈ A, boolSign (x (posOf P j))) * (∏ j ∈ A, boolSign (y (outPos P j)))) ^ 2 =
        (1 / (Nat.choose n k : ℝ) ^ 2) * ∑ P1 : KeptSubset n k, ∑ P2 : KeptSubset n k,
          ∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
          ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
            ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
              ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))) := by
      intro y
      rw [mul_pow, one_div_pow]; congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun P1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun P2 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A2 _ => by ring
    simp_rw [hsq]
    rw [← Finset.mul_sum, mul_left_comm]
    -- Push `E_y` inside the 4 finite sums!
    have hinner : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
        ∑ P1 : KeptSubset n k, ∑ P2 : KeptSubset n k,
          ∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
          ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
            ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
              ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))) ≤
        (2 : ℝ) ^ k * ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
            2 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) := by
      -- Swap `y` past `P1, P2, A1, A2`
      rw [Finset.sum_comm, Finset.mul_sum]
      have hswap : ∀ P1 : KeptSubset n k,
          (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
            ∑ P2 : KeptSubset n k,
              ∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
              ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
                ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
                  ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))) ≤
          ∑ P2 : KeptSubset n k, if 2 ≤ (outSet P1 ∩ outSet P2).card then (2 : ℝ) ^ k else 0 := by
        intro P1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun P2 _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        -- For fixed `(P1, P2)`, each `(A1, A2)` gives `0` unless `A1.image (outPos P1) = A2.image (outPos P2)`!
        have hpair_orth : ∀ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
            (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
              ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
                ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
                  ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))) ≤
            if A1.image (outPos P1) ⊆ outSet P2 then (1 : ℝ) else 0 := by
          intro A1 hA1
          rw [Finset.sum_comm, Finset.mul_sum]
          have hA2_term : ∀ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
              (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
                ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
                  ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))) =
              if A1.image (outPos P1) = A2.image (outPos P2) then
                (∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))
              else 0 := by
            intro A2 _
            rw [← Finset.mul_sum, mul_left_comm]
            have hprod_eq : ∀ y : Fin (2 * n - k) → Bool,
                (∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j))) =
                ∏ s ∈ symmDiff (A1.image (outPos P1)) (A2.image (outPos P2)), boolSign (y s) := by
              intro y
              have h1 : (∏ j ∈ A1, boolSign (y (outPos P1 j))) = ∏ s ∈ A1.image (outPos P1), boolSign (y s) :=
                (Finset.prod_image (f := fun s => boolSign (y s))
                  (fun a _ b _ h => (outPos_strictMono P1).injective h)).symm
              have h2 : (∏ j ∈ A2, boolSign (y (outPos P2 j))) = ∏ s ∈ A2.image (outPos P2), boolSign (y s) :=
                (Finset.prod_image (f := fun s => boolSign (y s))
                  (fun a _ b _ h => (outPos_strictMono P2).injective h)).symm
              rw [h1, h2]
              have hU := Finset.prod_union_inter (s₁ := A1.image (outPos P1)) (s₂ := A2.image (outPos P2))
                (f := fun s => boolSign (y s))
              have hI2 : (∏ s ∈ A1.image (outPos P1) ∩ A2.image (outPos P2), boolSign (y s)) *
                  (∏ s ∈ A1.image (outPos P1) ∩ A2.image (outPos P2), boolSign (y s)) = 1 := by
                rw [← Finset.prod_mul_distrib]
                exact Finset.prod_eq_one fun s _ => boolSign_mul_self (y s)
              have hdisj : Disjoint (symmDiff (A1.image (outPos P1)) (A2.image (outPos P2)))
                  (A1.image (outPos P1) ∩ A2.image (outPos P2)) := by
                rw [Finset.disjoint_left]; intro s h1 h2
                rw [Finset.mem_symmDiff] at h1; rw [Finset.mem_inter] at h2
                rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by tauto)
              have hunion : symmDiff (A1.image (outPos P1)) (A2.image (outPos P2)) ∪
                  (A1.image (outPos P1) ∩ A2.image (outPos P2)) = A1.image (outPos P1) ∪ A2.image (outPos P2) := by
                ext s; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
              rw [← hU, ← hunion, Finset.prod_union hdisj, mul_assoc, hI2, mul_one]
            simp_rw [hprod_eq]
            rw [uniform_expectation_prod_boolSign]
            have hiff : symmDiff (A1.image (outPos P1)) (A2.image (outPos P2)) = ∅ ↔
                A1.image (outPos P1) = A2.image (outPos P2) := by
              rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
            by_cases h : A1.image (outPos P1) = A2.image (outPos P2)
            · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
            · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
          rw [Finset.sum_congr rfl hA2_term]
          -- At most ONE `A2` has `A2.image (outPos P2) = A1.image (outPos P1)` (since `outPos P2` is injective!),
          -- and if one exists then `A1.image (outPos P1) ⊆ outSet P2` and its term is `≤ 1`!
          split_ifs with hsub
          · by_cases hex : ∃ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
                A1.image (outPos P1) = A2.image (outPos P2)
            · obtain ⟨A2, hA2m, hA2eq⟩ := hex
              rw [Finset.sum_eq_single A2]
              · rw [if_pos hA2eq]
                have habs : |(∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))| = 1 := by
                  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
                  simp [abs_boolSign]
                exact (abs_le.mp (le_of_eq habs)).2
              · intro A2' _ hne
                have : A1.image (outPos P1) ≠ A2'.image (outPos P2) := fun h => hne <| by
                  have h1 : A2'.image (outPos P2) = A2.image (outPos P2) := h.symm.trans hA2eq
                  ext j; constructor <;> intro hj
                  · have : outPos P2 j ∈ A2.image (outPos P2) := h1 ▸ Finset.mem_image_of_mem _ hj
                    obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp this
                    exact (outPos_strictMono P2).injective heq ▸ hj'
                  · have : outPos P2 j ∈ A2'.image (outPos P2) := h1.symm ▸ Finset.mem_image_of_mem _ hj
                    obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp this
                    exact (outPos_strictMono P2).injective heq ▸ hj'
                rw [if_neg this]
              · intro h; exact absurd hA2m h
            · push_neg at hex
              rw [Finset.sum_eq_zero fun A2 hA2 => if_neg (hex A2 hA2)]; norm_num
          · rw [Finset.sum_eq_zero fun A2 _ => by
              have hne : A1.image (outPos P1) ≠ A2.image (outPos P2) := fun h => hsub <| by
                rw [h]; exact Finset.image_subset_image (Finset.subset_univ A2)
              rw [if_neg hne]]
        refine le_trans (Finset.sum_le_sum hpair_orth) ?_
        split_ifs with hov
        · calc (∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
                  if A1.image (outPos P1) ⊆ outSet P2 then (1 : ℝ) else 0)
              ≤ ∑ _A1 ∈ (Finset.univ : Finset (Fin k)).powerset, (1 : ℝ) := by
                refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun A1 _ => by split_ifs <;> norm_num) ?_
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
            _ = (2 : ℝ) ^ k := by
                rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_one]; norm_cast
        · rw [Finset.sum_eq_zero]; intro A1 hA1
          rw [Finset.mem_filter] at hA1
          have hnsub : ¬ A1.image (outPos P1) ⊆ outSet P2 := by
            intro hsub
            have hsubI : A1.image (outPos P1) ⊆ outSet P1 ∩ outSet P2 :=
              Finset.subset_inter (Finset.image_subset_image (Finset.subset_univ _)) hsub
            have hcard := Finset.card_le_card hsubI
            rw [Finset.card_image_of_injective _ (outPos_strictMono P1).injective] at hcard
            omega
          rw [if_neg hnsub]
      calc (∑ P1 : KeptSubset n k, (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
              ∑ P2 : KeptSubset n k,
                ∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
                ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
                  ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
                    ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))))
          ≤ ∑ P1 : KeptSubset n k, ∑ P2 : KeptSubset n k,
              if 2 ≤ (outSet P1 ∩ outSet P2).card then (2 : ℝ) ^ k else 0 := Finset.sum_le_sum fun P1 _ => hswap P1
        _ = (2 : ℝ) ^ k * ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
              2 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) := by
            rw [Finset.card_filter, Fintype.sum_prod_type]; push_cast
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P1 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P2 _ => by split_ifs <;> ring
    have hov2 := overlap_ge_two_le n k hk2 hkn
    calc (1 / (Nat.choose n k : ℝ) ^ 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
            ∑ P1 : KeptSubset n k, ∑ P2 : KeptSubset n k,
              ∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
              ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card),
                ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
                  ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))))
        ≤ (1 / (Nat.choose n k : ℝ) ^ 2) * ((2 : ℝ) ^ k *
            ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
              2 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (2 : ℝ) ^ k * (((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
            2 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) / ((Nat.choose n k : ℝ) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ k * ((k : ℝ) ^ 6 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hov2 (by positivity)
  · -- `k ≤ 1`: `degHigh n k x y = 0` identically!
    rw [if_neg hk2]
    have hzero : ∀ y : Fin (2 * n - k) → Bool, degHigh n k x y = 0 := by
      intro y; rw [degHigh_eq_walsh hkn x y]
      have hemp : (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 2 ≤ A.card) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro A _
        have := Finset.card_le_univ A
        rw [Fintype.card_fin] at this; omega
      rw [hemp]; simp
    simp [hzero]

/-- Uniform L∞ bound on `degHigh`: `|degHigh n k x y| ≤ 2^k + 1 + k`. -/
lemma abs_degHigh_le {n k : ℕ} (hkn : k ≤ n) (x : Fin n → Bool) (y : Fin (2 * n - k) → Bool) :
    |degHigh n k x y| ≤ (2 : ℝ) ^ k + 1 + (k : ℝ) := by
  have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hcd_le : condDensity n k x y ≤ (2 : ℝ) ^ k := by
    unfold condDensity
    calc (1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k, alignDensity P x y
        ≤ (1 / (Nat.choose n k : ℝ)) * ∑ _P : KeptSubset n k, (2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => by
            rw [alignDensity_eq_ite]; split_ifs <;> [exact le_rfl; exact pow_nonneg (by norm_num) k]) (by positivity)
      _ = (2 : ℝ) ^ k := by
          rw [Finset.sum_const, Finset.card_univ, card_keptSubset, nsmul_eq_mul]; field_simp
  have hdeg1_le : |degOne n k x y| ≤ (k : ℝ) := by
    unfold degOne
    calc |∑ t : Fin (2 * n - k), degOneCoeff n k x t * boolSign (y t)|
        ≤ ∑ t : Fin (2 * n - k), |degOneCoeff n k x t * boolSign (y t)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : Fin (2 * n - k), |degOneCoeff n k x t| := by
          refine Finset.sum_congr rfl fun t _ => by rw [abs_mul, abs_boolSign, mul_one]
      _ ≤ ∑ t : Fin (2 * n - k), pHit n k t := Finset.sum_le_sum fun t _ => abs_degOneCoeff_le_pHit n k x t
      _ = (k : ℝ) := by
          unfold pHit; rw [← Finset.sum_div]
          have hcard : (∑ t : Fin (2 * n - k), (Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card) =
              Nat.choose n k * k := by
            simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
            calc (∑ P : KeptSubset n k, ∑ t : Fin (2 * n - k), if t ∈ outSet P then (1 : ℕ) else 0)
                = ∑ P : KeptSubset n k, (outSet P).card := Finset.sum_congr rfl fun P _ => by simp
              _ = ∑ _P : KeptSubset n k, k := Finset.sum_congr rfl fun P _ => outSet_card P
              _ = Nat.choose n k * k := by rw [Finset.sum_const, Finset.card_univ, card_keptSubset, smul_eq_mul]
          have hcast : (∑ t : Fin (2 * n - k), ((Finset.univ.filter (fun P : KeptSubset n k => t ∈ outSet P)).card : ℝ)) =
              (Nat.choose n k : ℝ) * (k : ℝ) := by exact_mod_cast hcard
          rw [hcast]; field_simp
  unfold degHigh
  have htri1 := abs_sub (condDensity n k x y - 1) (degOne n k x y)
  have htri2 := abs_sub (condDensity n k x y) 1
  have hcd_abs : |condDensity n k x y| ≤ (2 : ℝ) ^ k := by
    rw [abs_of_nonneg (condDensity_nonneg n k x y)]; exact hcd_le
  linarith [show |(1 : ℝ)| = 1 by norm_num]

/-- Uniform χ² bound on `condDensity`: for `1 ≤ k ≤ n`,
`E_y[(condDensity n k x y - 1)^2] ≤ 2^k * k^3 / n`. -/
lemma expectation_condDensity_sub_one_sq_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (x : Fin n → Bool) :
    (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool, (condDensity n k x y - 1) ^ 2 ≤
      (2 : ℝ) ^ k * ((k : ℝ) ^ 3 / (n : ℝ)) := by
  -- Use `f_x - 1 = L_x + H_x`, orthogonality `L_x ⊥ H_x`, `E[L_x^2] ≤ k^3 / n`, and `E[H_x^2] ≤ 2^k * Pr(I ≥ 2)`?
  -- Even simpler: direct `|A| ≥ 1` bound gives `E[(f_x - 1)^2] ≤ 2^k * Pr(I ≥ 1) ≤ 2^k * k^3 / n` directly!
  -- Or use `E[(f_x - 1)^2] = E[L_x^2] + E[H_x^2]`! Wait: for `k ≥ 2`, `k^6 / (n(n-1))` might exceed `k^3 / n` when `n` is small!
  -- So let's prove the direct `Pr(I ≥ 1)` bound which works for ALL `1 ≤ k ≤ n`!
  have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hcd_sub : ∀ y : Fin (2 * n - k) → Bool,
      condDensity n k x y - 1 =
      (1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k,
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
          (∏ j ∈ A, boolSign (x (posOf P j))) * (∏ j ∈ A, boolSign (y (outPos P j))) := by
    intro y
    have h1 : condDensity n k x y =
        (1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k,
          (1 + ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
            (∏ j ∈ A, boolSign (x (posOf P j))) * (∏ j ∈ A, boolSign (y (outPos P j)))) := by
      unfold condDensity; congr 1; refine Finset.sum_congr rfl fun P _ => ?_
      unfold alignDensity; rw [Finset.prod_one_add]
      have hsplit : (Finset.univ : Finset (Fin k)).powerset =
          {∅} ∪ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card) := by
        ext A; simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_union,
          Finset.mem_singleton, Finset.mem_filter, true_and]
        rcases Nat.eq_zero_or_pos A.card with h0 | hpos
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · exact Or.inr hpos
      have hdisj : Disjoint ({∅} : Finset (Finset (Fin k)))
          ((Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card)) := by
        rw [Finset.disjoint_left]; intro A h1 h2
        rw [Finset.mem_singleton] at h1; subst h1
        rw [Finset.mem_filter] at h2; simp at h2
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.prod_empty]
      congr 1; exact Finset.sum_congr rfl fun A _ => Finset.prod_mul_distrib
    rw [h1, Finset.sum_add_distrib, mul_add]
    have hconst : (1 / (Nat.choose n k : ℝ)) * ∑ _P : KeptSubset n k, (1 : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_keptSubset, nsmul_eq_mul, mul_one]; field_simp
    linarith
  simp_rw [hcd_sub]
  have hsq : ∀ y : Fin (2 * n - k) → Bool,
      ((1 / (Nat.choose n k : ℝ)) * ∑ P : KeptSubset n k,
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
          (∏ j ∈ A, boolSign (x (posOf P j))) * (∏ j ∈ A, boolSign (y (outPos P j)))) ^ 2 =
      (1 / (Nat.choose n k : ℝ) ^ 2) * ∑ P1 : KeptSubset n k, ∑ P2 : KeptSubset n k,
        ∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
        ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
          ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
            ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))) := by
    intro y; rw [mul_pow, one_div_pow]; congr 1
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun P1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P2 _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A2 _ => by ring
  simp_rw [hsq]
  rw [← Finset.mul_sum, mul_left_comm]
  have hinner : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
      ∑ P1 : KeptSubset n k, ∑ P2 : KeptSubset n k,
        ∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
        ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
          ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
            ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))) ≤
      (2 : ℝ) ^ k * ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
          1 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hswap : ∀ P1 : KeptSubset n k,
        (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
          ∑ P2 : KeptSubset n k,
            ∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
            ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
              ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
                ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))) ≤
        ∑ P2 : KeptSubset n k, if 1 ≤ (outSet P1 ∩ outSet P2).card then (2 : ℝ) ^ k else 0 := by
      intro P1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun P2 _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      have hpair_orth : ∀ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
          (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
            ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
              ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
                ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))) ≤
          if A1.image (outPos P1) ⊆ outSet P2 then (1 : ℝ) else 0 := by
        intro A1 hA1
        rw [Finset.sum_comm, Finset.mul_sum]
        have hA2_term : ∀ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
            (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
              ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
                ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))) =
            if A1.image (outPos P1) = A2.image (outPos P2) then
              (∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))
            else 0 := by
          intro A2 _
          rw [← Finset.mul_sum, mul_left_comm]
          have hprod_eq : ∀ y : Fin (2 * n - k) → Bool,
              (∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j))) =
              ∏ s ∈ symmDiff (A1.image (outPos P1)) (A2.image (outPos P2)), boolSign (y s) := by
            intro y
            have h1 : (∏ j ∈ A1, boolSign (y (outPos P1 j))) = ∏ s ∈ A1.image (outPos P1), boolSign (y s) :=
              (Finset.prod_image (f := fun s => boolSign (y s))
                (fun a _ b _ h => (outPos_strictMono P1).injective h)).symm
            have h2 : (∏ j ∈ A2, boolSign (y (outPos P2 j))) = ∏ s ∈ A2.image (outPos P2), boolSign (y s) :=
              (Finset.prod_image (f := fun s => boolSign (y s))
                (fun a _ b _ h => (outPos_strictMono P2).injective h)).symm
            rw [h1, h2]
            have hU := Finset.prod_union_inter (s₁ := A1.image (outPos P1)) (s₂ := A2.image (outPos P2))
              (f := fun s => boolSign (y s))
            have hI2 : (∏ s ∈ A1.image (outPos P1) ∩ A2.image (outPos P2), boolSign (y s)) *
                (∏ s ∈ A1.image (outPos P1) ∩ A2.image (outPos P2), boolSign (y s)) = 1 := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_eq_one fun s _ => boolSign_mul_self (y s)
            have hdisj : Disjoint (symmDiff (A1.image (outPos P1)) (A2.image (outPos P2)))
                (A1.image (outPos P1) ∩ A2.image (outPos P2)) := by
              rw [Finset.disjoint_left]; intro s h1 h2
              rw [Finset.mem_symmDiff] at h1; rw [Finset.mem_inter] at h2
              rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by tauto)
            have hunion : symmDiff (A1.image (outPos P1)) (A2.image (outPos P2)) ∪
                (A1.image (outPos P1) ∩ A2.image (outPos P2)) = A1.image (outPos P1) ∪ A2.image (outPos P2) := by
              ext s; simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]; tauto
            rw [← hU, ← hunion, Finset.prod_union hdisj, mul_assoc, hI2, mul_one]
          simp_rw [hprod_eq]
          rw [uniform_expectation_prod_boolSign]
          have hiff : symmDiff (A1.image (outPos P1)) (A2.image (outPos P2)) = ∅ ↔
              A1.image (outPos P1) = A2.image (outPos P2) := by
            rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
          by_cases h : A1.image (outPos P1) = A2.image (outPos P2)
          · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
        rw [Finset.sum_congr rfl hA2_term]
        split_ifs with hsub
        · by_cases hex : ∃ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
              A1.image (outPos P1) = A2.image (outPos P2)
          · obtain ⟨A2, hA2m, hA2eq⟩ := hex
            rw [Finset.sum_eq_single A2]
            · rw [if_pos hA2eq]
              have habs : |(∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))| = 1 := by
                rw [abs_mul, Finset.abs_prod, Finset.abs_prod]; simp [abs_boolSign]
              exact (abs_le.mp (le_of_eq habs)).2
            · intro A2' _ hne
              have : A1.image (outPos P1) ≠ A2'.image (outPos P2) := fun h => hne <| by
                have h1 : A2'.image (outPos P2) = A2.image (outPos P2) := h.symm.trans hA2eq
                ext j; constructor <;> intro hj
                · have : outPos P2 j ∈ A2.image (outPos P2) := h1 ▸ Finset.mem_image_of_mem _ hj
                  obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp this
                  exact (outPos_strictMono P2).injective heq ▸ hj'
                · have : outPos P2 j ∈ A2'.image (outPos P2) := h1.symm ▸ Finset.mem_image_of_mem _ hj
                  obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp this
                  exact (outPos_strictMono P2).injective heq ▸ hj'
              rw [if_neg this]
            · intro h; exact absurd hA2m h
          · push_neg at hex
            rw [Finset.sum_eq_zero fun A2 hA2 => if_neg (hex A2 hA2)]; norm_num
        · rw [Finset.sum_eq_zero fun A2 _ => by
            have hne : A1.image (outPos P1) ≠ A2.image (outPos P2) := fun h => hsub <| by
              rw [h]; exact Finset.image_subset_image (Finset.subset_univ A2)
            rw [if_neg hne]]
      refine le_trans (Finset.sum_le_sum hpair_orth) ?_
      split_ifs with hov
      · calc (∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
                if A1.image (outPos P1) ⊆ outSet P2 then (1 : ℝ) else 0)
            ≤ ∑ _A1 ∈ (Finset.univ : Finset (Fin k)).powerset, (1 : ℝ) := by
              refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun A1 _ => by split_ifs <;> norm_num) ?_
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by norm_num)
          _ = (2 : ℝ) ^ k := by simp
      · rw [Finset.sum_eq_zero]; intro A1 hA1
        rw [Finset.mem_filter] at hA1
        have hnsub : ¬ A1.image (outPos P1) ⊆ outSet P2 := by
          intro hsub
          have hsubI : A1.image (outPos P1) ⊆ outSet P1 ∩ outSet P2 :=
            Finset.subset_inter (Finset.image_subset_image (Finset.subset_univ _)) hsub
          have hcard := Finset.card_le_card hsubI
          rw [Finset.card_image_of_injective _ (outPos_strictMono P1).injective] at hcard
          omega
        rw [if_neg hnsub]
    calc (∑ P1 : KeptSubset n k, (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
            ∑ P2 : KeptSubset n k,
              ∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
              ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
                ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
                  ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))))
        ≤ ∑ P1 : KeptSubset n k, ∑ P2 : KeptSubset n k,
            if 1 ≤ (outSet P1 ∩ outSet P2).card then (2 : ℝ) ^ k else 0 := Finset.sum_le_sum fun P1 _ => hswap P1
      _ = (2 : ℝ) ^ k * ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
            1 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) := by
          rw [Finset.card_filter, Fintype.sum_prod_type]; push_cast
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P1 _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun P2 _ => by split_ifs <;> ring
  have hov1 := overlap_ge_one_le n k hk1 hkn
  calc (1 / (Nat.choose n k : ℝ) ^ 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y : Fin (2 * n - k) → Bool,
          ∑ P1 : KeptSubset n k, ∑ P2 : KeptSubset n k,
            ∑ A1 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
            ∑ A2 ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun A => 1 ≤ A.card),
              ((∏ j ∈ A1, boolSign (x (posOf P1 j))) * (∏ j ∈ A2, boolSign (x (posOf P2 j)))) *
                ((∏ j ∈ A1, boolSign (y (outPos P1 j))) * (∏ j ∈ A2, boolSign (y (outPos P2 j)))))
      ≤ (1 / (Nat.choose n k : ℝ) ^ 2) * ((2 : ℝ) ^ k *
          ((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
            1 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (2 : ℝ) ^ k * (((Finset.univ.filter (fun pp : KeptSubset n k × KeptSubset n k =>
          1 ≤ (outSet pp.1 ∩ outSet pp.2).card)).card : ℝ) / ((Nat.choose n k : ℝ) ^ 2)) := by ring
    _ ≤ (2 : ℝ) ^ k * ((k : ℝ) ^ 3 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hov1 (by positivity)

/-- **Uniform χ² majorant for dominated convergence:** For every `1 ≤ k ≤ n` and every prior `P_in`,
`n * condMI_k n k P_in ≤ 2^k * k^3 / Real.log 2`. -/
theorem condMI_k_chi2_bound {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (P_in : ProbDist (Fin n → Bool)) :
    (n : ℝ) * condMI_k n k P_in ≤ (2 : ℝ) ^ k * (k : ℝ) ^ 3 / Real.log 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := condMI_k_le_avg_condDiv hkn P_in
  have h2 : ∑ x : Fin n → Bool, P_in.pmf x * condDiv n k (condDensity n k x) ≤
      (1 / Real.log 2) * ((2 : ℝ) ^ k * ((k : ℝ) ^ 3 / (n : ℝ))) := by
    calc ∑ x : Fin n → Bool, P_in.pmf x * condDiv n k (condDensity n k x)
        ≤ ∑ x : Fin n → Bool, P_in.pmf x * ((1 / Real.log 2) * ((2 : ℝ) ^ k * ((k : ℝ) ^ 3 / (n : ℝ)))) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (P_in.nonneg x)
          exact le_trans (condDiv_le_chi2 (condDensity_nonneg n k x) (condDensity_avg_one hkn x))
            (mul_le_mul_of_nonneg_left (expectation_condDensity_sub_one_sq_le hk1 hkn x) (by positivity))
      _ = (1 / Real.log 2) * ((2 : ℝ) ^ k * ((k : ℝ) ^ 3 / (n : ℝ))) := by
          rw [← Finset.sum_mul, P_in.sum_one, one_mul]
  calc (n : ℝ) * condMI_k n k P_in
      ≤ (n : ℝ) * ((1 / Real.log 2) * ((2 : ℝ) ^ k * ((k : ℝ) ^ 3 / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hn_pos)
    _ = (2 : ℝ) ^ k * (k : ℝ) ^ 3 / Real.log 2 := by field_simp

/-! ### 4. Uniform `O_k(n^{-3/2})` Divergence Expansion and Two-Constant-Word Attainment -/

set_option maxHeartbeats 800000 in
/-- **Equation `eq:appC-div` of Appendix C:** Uniformly in `x : Fin n → Bool`, for every `k ≥ 1` and `n ≥ max k 2`,
`|condDiv n k (condDensity n k x) - (∑ t, (degOneCoeff n k x t)^2) / (2 * Real.log 2)| ≤ C_k / n^(3/2)`. -/
theorem abs_condDiv_sub_degOne_le (k : ℕ) (hk1 : 1 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ (n : ℕ), max k 2 ≤ n → ∀ (x : Fin n → Bool),
      |condDiv n k (condDensity n k x) -
          (∑ t : Fin (2 * n - k), (degOneCoeff n k x t) ^ 2) / (2 * Real.log 2)| ≤
        C_k / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_k : ℝ := (1 / Real.log 2) * (4 * (k : ℝ) ^ 5 + 16 * ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 : ℝ) ^ k * (k : ℝ) ^ 6 + 1)
  refine ⟨C_k, by positivity, fun n hn x => ?_⟩
  have hkn : k ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  -- Write `s(y) = f_x(y) - 1 = L_x(y) + H_x(y) ≥ -1`
  let L : (Fin (2 * n - k) → Bool) → ℝ := degOne n k x
  let H : (Fin (2 * n - k) → Bool) → ℝ := degHigh n k x
  have hfx_eq : ∀ y, condDensity n k x y = 1 + (L y + H y) := fun y => by
    dsimp only [L, H, degHigh]; ring
  -- Mean of `L + H` is `0`, `E[L * H] = 0`, `E[L^2] = ∑ c_t^2`, `E[H^2] ≤ ...`
  have hEL : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, L y = 0 := expectation_degOne_eq_zero n k x
  have hELH : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, L y * H y = 0 := expectation_degOne_mul_degHigh_eq_zero hkn x
  have hEL2 : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y) ^ 2 = ∑ t : Fin (2 * n - k), (degOneCoeff n k x t) ^ 2 :=
    expectation_degOne_sq n k x
  have hEL2_le : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y) ^ 2 ≤ (k : ℝ) ^ 3 / (n : ℝ) := by
    rw [hEL2]; exact le_trans (sum_degOneCoeff_sq_le n k x) (sum_pHit_sq_le n k hk1 hkn)
  have hEH2_le : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (H y) ^ 2 ≤
      2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2) := by
    have h1 := expectation_degHigh_sq_le hkn x
    split_ifs at h1 with hk2
    · refine le_trans h1 ?_
      have hnm1 : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        have : n ≤ 2 * (n - 1) := by omega
        have hcast : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hden_pos : 0 < (n : ℝ) * ((n - 1 : ℕ) : ℝ) :=
        mul_pos hn_pos (by exact_mod_cast (show 0 < n - 1 by omega))
      calc (2 : ℝ) ^ k * ((k : ℝ) ^ 6 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)))
          ≤ (2 : ℝ) ^ k * ((k : ℝ) ^ 6 / ((n : ℝ) * ((n : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hnm1 (le_of_lt hn_pos))) (by positivity)
        _ = 2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2) := by ring
    · exact le_trans h1 (by positivity)
  have hEs : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y + H y) = 0 := by
    have h1 := condDensity_avg_one hkn x
    have hsub : ∀ y, L y + H y = condDensity n k x y - 1 := fun y => by linarith [hfx_eq y]
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, mul_sub, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hne : (2 : ℝ) ^ (2 * n - k) ≠ 0 := by positivity
    field_simp; ring
  have hEs2 : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y + H y) ^ 2 =
      ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y) ^ 2) + ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (H y) ^ 2) := by
    have hsq : ∀ y, (L y + H y) ^ 2 = (L y) ^ 2 + 2 * (L y * H y) + (H y) ^ 2 := fun y => by ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    linarith [show (1 / (2 : ℝ) ^ (2 * n - k)) * (2 * ∑ y, L y * H y) =
      2 * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, L y * H y) by ring]
  -- Bound `E[|L|^3]` via Cauchy–Schwarz + Khintchine: `E[|L|^3] ≤ √(E[L^2] * E[L^4]) ≤ √3 * (E[L^2])^(3/2) ≤ 2 * k^(9/2) / n^(3/2) ≤ 2 * k^5 / (n √n)`
  have hEL3_le : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |L y| ^ 3 ≤ 2 * (k : ℝ) ^ 5 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    -- Cauchy–Schwarz: `(E[|L| * L^2])^2 ≤ E[L^2] * E[L^4] ≤ 3 * (E[L^2])^3`!
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 * n - k) → Bool))
      (fun y => |L y|) (fun y => (L y) ^ 2)
    have h1 : (∑ y : Fin (2 * n - k) → Bool, |L y| ^ 3) ^ 2 ≤
        (∑ y : Fin (2 * n - k) → Bool, (L y) ^ 2) * (∑ y : Fin (2 * n - k) → Bool, (L y) ^ 4) := by
      have hl : ∀ y, |L y| * (L y) ^ 2 = |L y| ^ 3 := fun y => by
        rw [← sq_abs (L y)]; ring
      have hr1 : ∀ y, |L y| ^ 2 = (L y) ^ 2 := fun y => sq_abs (L y)
      have hr2 : ∀ y, ((L y) ^ 2) ^ 2 = (L y) ^ 4 := fun y => by ring
      simpa only [hl, hr1, hr2] using hcs
    have hkh := khintchine_fourth_moment (degOneCoeff n k x)
    -- Scale `h1` by `(1 / 2^(2n - k))^2`:
    have hE_sq : ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |L y| ^ 3) ^ 2 ≤
        3 * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y) ^ 2) ^ 3 := by
      have hscale : ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |L y| ^ 3) ^ 2 ≤
          ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y) ^ 2) *
          ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y) ^ 4) := by
        rw [mul_pow, show ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y) ^ 2) *
          ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y) ^ 4) =
          (1 / (2 : ℝ) ^ (2 * n - k)) ^ 2 * ((∑ y, (L y) ^ 2) * (∑ y, (L y) ^ 4)) by ring]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      refine le_trans hscale ?_
      rw [hEL2]
      calc (∑ t : Fin (2 * n - k), (degOneCoeff n k x t) ^ 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y) ^ 4)
          ≤ (∑ t : Fin (2 * n - k), (degOneCoeff n k x t) ^ 2) *
              (3 * (∑ t : Fin (2 * n - k), (degOneCoeff n k x t) ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hkh (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = 3 * (∑ t : Fin (2 * n - k), (degOneCoeff n k x t) ^ 2) ^ 3 := by ring
    -- Compare `3 * (k^3 / n)^3 ≤ (2 * k^5 / (n √n))^2 = 4 * k^10 / n^3`!
    have hE_nn : 0 ≤ (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |L y| ^ 3 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) 3)
    have hbound_sq : ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |L y| ^ 3) ^ 2 ≤
        (2 * (k : ℝ) ^ 5 / ((n : ℝ) * Real.sqrt (n : ℝ))) ^ 2 := by
      refine le_trans hE_sq ?_
      have h3 : 3 * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y) ^ 2) ^ 3 ≤ 3 * ((k : ℝ) ^ 3 / (n : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hEL2_le 3) (by norm_num)
      refine le_trans h3 ?_
      have h1 : (2 * (k : ℝ) ^ 5 / ((n : ℝ) * Real.sqrt (n : ℝ))) ^ 2 = (4 * (k : ℝ) ^ 10) / (n : ℝ) ^ 3 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]; ring
      have h2 : 3 * ((k : ℝ) ^ 3 / (n : ℝ)) ^ 3 = (3 * (k : ℝ) ^ 9) / (n : ℝ) ^ 3 := by
        rw [div_pow]; ring
      rw [h1, h2]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hk910 : (k : ℝ) ^ 9 ≤ (k : ℝ) ^ 10 := by
        have : (k : ℝ) ^ 9 * 1 ≤ (k : ℝ) ^ 9 * (k : ℝ) := mul_le_mul_of_nonneg_left hk_ge1 (by positivity)
        linarith [show (k : ℝ) ^ 9 * (k : ℝ) = (k : ℝ) ^ 10 by ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 9]) (by positivity)
    have h_rhs_nn : 0 ≤ 2 * (k : ℝ) ^ 5 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by positivity
    nlinarith [sq_nonneg ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |L y| ^ 3 - 2 * (k : ℝ) ^ 5 / ((n : ℝ) * Real.sqrt (n : ℝ)))]
  -- Bound `E[|H|^3] ≤ ‖H‖_∞ * E[H^2]`
  have hEH3_le : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |H y| ^ 3 ≤
      ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2)) := by
    have h1 : ∑ y : Fin (2 * n - k) → Bool, |H y| ^ 3 ≤
        ((2 : ℝ) ^ k + 1 + (k : ℝ)) * ∑ y : Fin (2 * n - k) → Bool, (H y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [show |H y| ^ 3 = |H y| * (H y) ^ 2 by rw [← sq_abs (H y)]; ring]
      exact mul_le_mul_of_nonneg_right (abs_degHigh_le hkn x y) (sq_nonneg _)
    calc (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |H y| ^ 3
        ≤ (1 / (2 : ℝ) ^ (2 * n - k)) * (((2 : ℝ) ^ k + 1 + (k : ℝ)) * ∑ y, (H y) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 : ℝ) ^ k + 1 + (k : ℝ)) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (H y) ^ 2) := by ring
      _ ≤ ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hEH2_le (by positivity)
  -- Now apply `abs_ent_quad_err` to `s = L y + H y ≥ -1`!
  have hconv : condDiv n k (condDensity n k x) -
      (∑ t : Fin (2 * n - k), (degOneCoeff n k x t) ^ 2) / (2 * Real.log 2) =
      (1 / Real.log 2) * (
        ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y,
          ((1 + (L y + H y)) * Real.log (1 + (L y + H y)) - (L y + H y) - (L y + H y) ^ 2 / 2)) +
        (1 / 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (H y) ^ 2)) := by
    unfold condDiv
    have hlogb : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, condDensity n k x y * Real.logb 2 (condDensity n k x y) =
        (1 / Real.log 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (1 + (L y + H y)) * Real.log (1 + (L y + H y))) := by
      simp only [hfx_eq, Real.logb, ← mul_div_assoc]; rw [← Finset.sum_div]; ring
    rw [hlogb]
    have hsplit : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y,
        ((1 + (L y + H y)) * Real.log (1 + (L y + H y)) - (L y + H y) - (L y + H y) ^ 2 / 2) =
        ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (1 + (L y + H y)) * Real.log (1 + (L y + H y))) -
        ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y + H y)) -
        (1 / 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (L y + H y) ^ 2) := by
      have hsum_sub : ∑ y : Fin (2 * n - k) → Bool,
          ((1 + (L y + H y)) * Real.log (1 + (L y + H y)) - (L y + H y) - (L y + H y) ^ 2 / 2) =
          (∑ y, (1 + (L y + H y)) * Real.log (1 + (L y + H y))) -
          (∑ y, (L y + H y)) - (∑ y, (L y + H y) ^ 2) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [hsum_sub]; ring
    rw [hsplit, hEs, hEs2, hEL2]; ring
  rw [hconv, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.log 2)]
  -- Bound the remainder sum using `abs_ent_quad_err` and `|a + b|^3 ≤ 4 |a|^3 + 4 |b|^3`!
  have hrem_le : |(1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y,
      ((1 + (L y + H y)) * Real.log (1 + (L y + H y)) - (L y + H y) - (L y + H y) ^ 2 / 2)| ≤
      2 * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |L y| ^ 3) +
      2 * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |H y| ^ 3) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 : ℝ) ^ (2 * n - k))]
    have hpt : ∀ y : Fin (2 * n - k) → Bool,
        |(1 + (L y + H y)) * Real.log (1 + (L y + H y)) - (L y + H y) - (L y + H y) ^ 2 / 2| ≤
        2 * |L y| ^ 3 + 2 * |H y| ^ 3 := by
      intro y
      have hs_ge : -1 ≤ L y + H y := by linarith [hfx_eq y, condDensity_nonneg n k x y]
      have h1 := abs_ent_quad_err hs_ge
      -- `|a + b|^3 ≤ (|a| + |b|)^3 ≤ 4 (|a|^3 + |b|^3)`!
      have hcube : |L y + H y| ^ 3 ≤ 4 * |L y| ^ 3 + 4 * |H y| ^ 3 := by
        have htri : |L y + H y| ≤ |L y| + |H y| := abs_add_le _ _
        have h2 := pow_le_pow_left₀ (abs_nonneg _) htri 3
        have h3 : (|L y| + |H y|) ^ 3 ≤ 4 * |L y| ^ 3 + 4 * |H y| ^ 3 := by
          have ha := abs_nonneg (L y); have hb := abs_nonneg (H y)
          nlinarith [sq_nonneg (|L y| - |H y|)]
        exact le_trans h2 h3
      linarith
    calc (1 / (2 : ℝ) ^ (2 * n - k)) * |∑ y, ((1 + (L y + H y)) * Real.log (1 + (L y + H y)) - (L y + H y) - (L y + H y) ^ 2 / 2)|
        ≤ (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (2 * |L y| ^ 3 + 2 * |H y| ^ 3) :=
          mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => hpt y)) (by positivity)
      _ = 2 * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |L y| ^ 3) +
          2 * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, |H y| ^ 3) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  -- Compare `1 / n^2 ≤ 1 / (n √n)` since `√n ≤ n` for `n ≥ 1`!
  have hinv_n2 : 1 / ((n : ℝ) ^ 2) ≤ 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hn_pos)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [Real.sq_sqrt (le_of_lt hn_pos), Real.sqrt_nonneg (n : ℝ)]
  have hH_part : 2 * (((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2))) +
      (1 / 2) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2)) ≤
      (16 * ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 : ℝ) ^ k * (k : ℝ) ^ 6) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hcoeff : 2 * (((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6)) +
        (1 / 2) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6) ≤
        16 * ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 : ℝ) ^ k * (k : ℝ) ^ 6 := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k + 1 + (k : ℝ) := by
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity, Nat.cast_nonneg (α := ℝ) k]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k * (k : ℝ) ^ 6 by positivity]
    calc 2 * (((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2))) +
          (1 / 2) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2))
        = (2 * (((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6)) +
          (1 / 2) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6)) * (1 / ((n : ℝ) ^ 2)) := by ring
      _ ≤ (16 * ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 : ℝ) ^ k * (k : ℝ) ^ 6) * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) :=
          mul_le_mul hcoeff hinv_n2 (by positivity) (by positivity)
      _ = (16 * ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 : ℝ) ^ k * (k : ℝ) ^ 6) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
  have htri := abs_add_le
    ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y,
      ((1 + (L y + H y)) * Real.log (1 + (L y + H y)) - (L y + H y) - (L y + H y) ^ 2 / 2))
    ((1 / 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (H y) ^ 2))
  have hH_abs : |(1 / 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (H y) ^ 2)| =
      (1 / 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (H y) ^ 2) :=
    abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hinner_tot : |((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y,
        ((1 + (L y + H y)) * Real.log (1 + (L y + H y)) - (L y + H y) - (L y + H y) ^ 2 / 2)) +
      (1 / 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (H y) ^ 2)| ≤
      (4 * (k : ℝ) ^ 5 + 16 * ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 : ℝ) ^ k * (k : ℝ) ^ 6 + 1) /
        ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hL_part : 2 * (2 * (k : ℝ) ^ 5 / ((n : ℝ) * Real.sqrt (n : ℝ))) =
        4 * (k : ℝ) ^ 5 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    have hpos1 : (0 : ℝ) ≤ 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by positivity
    rw [add_div, add_div]
    linarith [htri, hrem_le, hEL3_le, hEH3_le, hEH2_le, hH_abs, hH_part, hL_part, hpos1]
  calc (1 / Real.log 2) * |((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y,
          ((1 + (L y + H y)) * Real.log (1 + (L y + H y)) - (L y + H y) - (L y + H y) ^ 2 / 2)) +
        (1 / 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (H y) ^ 2)|
      ≤ (1 / Real.log 2) * ((4 * (k : ℝ) ^ 5 + 16 * ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (2 : ℝ) ^ k * (k : ℝ) ^ 6 + 1) /
          ((n : ℝ) * Real.sqrt (n : ℝ))) := mul_le_mul_of_nonneg_left hinner_tot (by positivity)
    _ = C_k / ((n : ℝ) * Real.sqrt (n : ℝ)) := by dsimp only [C_k]; ring

/-- Uniform prior on the two constant codewords `{0^n, 1^n}` (for `n ≥ 1`, where `0^n ≠ 1^n`). -/
noncomputable def twoConstDist (n : ℕ) (hn : 1 ≤ n) : ProbDist (Fin n → Bool) where
  pmf := fun x =>
    if x = (fun _ => false) then (1 / 2 : ℝ)
    else if x = (fun _ => true) then (1 / 2 : ℝ)
    else 0
  nonneg := fun x => by split_ifs <;> norm_num
  sum_one := by
    have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
      have := congrFun h ⟨0, by omega⟩; simp at this
    rw [Finset.sum_eq_add (fun _ : Fin n => false) (fun _ : Fin n => true) hne]
    · rw [if_pos rfl, if_neg hne.symm, if_pos rfl]; norm_num
    · intro x _ ⟨h1, h2⟩; simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

/-- For every `k ≥ 1`, `n * condMI_k n k P_in` is uniformly bounded above by
`n * (∑_t p_t^2) / (2 ln 2) + C_k / √n`, and attained by `twoConstDist n` up to `O_k(1 / √n)`! -/
theorem condMI_k_upper_and_twoConst (k : ℕ) (hk1 : 1 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧ ∀ (n : ℕ) (hn : max k 2 ≤ n),
      (∀ P_in : ProbDist (Fin n → Bool),
        (n : ℝ) * condMI_k n k P_in ≤
          ((n : ℝ) * ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) +
            C_k / Real.sqrt (n : ℝ)) ∧
      (((n : ℝ) * ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) -
          C_k / Real.sqrt (n : ℝ) ≤
        (n : ℝ) * condMI_k n k (twoConstDist n (by omega))) := by
  obtain ⟨C1, hC1_pos, hdiv⟩ := abs_condDiv_sub_degOne_le k hk1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_k : ℝ := C1 + 2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / Real.log 2 + 1
  refine ⟨C_k, by positivity, fun n hn => ?_⟩
  have hkn : k ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  constructor
  · -- Upper bound for arbitrary `P_in`
    intro P_in
    have h1 := condMI_k_le_avg_condDiv hkn P_in
    have h2 : ∑ x : Fin n → Bool, P_in.pmf x * condDiv n k (condDensity n k x) ≤
        (∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) + C1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      calc ∑ x : Fin n → Bool, P_in.pmf x * condDiv n k (condDensity n k x)
          ≤ ∑ x : Fin n → Bool, P_in.pmf x *
              ((∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) + C1 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (P_in.nonneg x)
            have hx := (abs_le.mp (hdiv n hn x)).2
            have hsum_le := div_le_div_of_nonneg_right (sum_degOneCoeff_sq_le n k x) (by positivity : 0 ≤ 2 * Real.log 2)
            linarith
        _ = (∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) + C1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
            rw [← Finset.sum_mul, P_in.sum_one, one_mul]
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hn_pos)
    have hrew1 : (n : ℝ) * ((∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) +
        C1 / ((n : ℝ) * Real.sqrt (n : ℝ))) =
        ((n : ℝ) * ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) + C1 / Real.sqrt (n : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp
    have hC_le : C1 / Real.sqrt (n : ℝ) ≤ C_k / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_right (by dsimp only [C_k]; linarith [show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / Real.log 2 by positivity])
        (le_of_lt hsqrt_pos)
    linarith
  · -- Lower bound for `twoConstDist n`:
    -- 1. For `x = const b`, `∑ c_t^2 = ∑ p_t^2`!
    -- 2. In `avgCondDensity`, the degree-one terms cancel identically (`boolSign false + boolSign true = 0`)!
    set P2 := twoConstDist n (by omega)
    have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := fun h => by
      have := congrFun h ⟨0, by omega⟩; simp at this
    have havg_term : ∑ x : Fin n → Bool, P2.pmf x * condDiv n k (condDensity n k x) =
        (1 / 2 : ℝ) * condDiv n k (condDensity n k (fun _ => false)) +
        (1 / 2 : ℝ) * condDiv n k (condDensity n k (fun _ => true)) := by
      rw [Finset.sum_eq_add (fun _ : Fin n => false) (fun _ : Fin n => true) hne]
      · simp [P2, twoConstDist, hne.symm]
      · intro x _ ⟨h1, h2⟩; simp [P2, twoConstDist, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hconst_sq : ∀ b : Bool,
        ∑ t : Fin (2 * n - k), (degOneCoeff n k (fun _ => b) t) ^ 2 =
        ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2 := fun b =>
      Finset.sum_congr rfl fun t _ => by
        rw [degOneCoeff_const, mul_pow, show boolSign b ^ 2 = 1 by cases b <;> norm_num [boolSign], one_mul]
    have hfirst_ge : (∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) -
        C1 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        ∑ x : Fin n → Bool, P2.pmf x * condDiv n k (condDensity n k x) := by
      rw [havg_term]
      have hf := (abs_le.mp (hdiv n hn (fun _ => false))).1
      have ht := (abs_le.mp (hdiv n hn (fun _ => true))).1
      rw [hconst_sq false] at hf
      rw [hconst_sq true] at ht
      linarith
    -- Now bound `condDiv n k (avgCondDensity n k P2) ≤ (1 / log 2) * E[(f̄ - 1)^2]`!
    have havg_sub : ∀ y : Fin (2 * n - k) → Bool,
        avgCondDensity n k P2 y - 1 =
        (1 / 2 : ℝ) * (degHigh n k (fun _ => false) y + degHigh n k (fun _ => true) y) := by
      intro y
      have havg_y : avgCondDensity n k P2 y =
          (1 / 2 : ℝ) * condDensity n k (fun _ => false) y +
          (1 / 2 : ℝ) * condDensity n k (fun _ => true) y := by
        unfold avgCondDensity
        rw [Finset.sum_eq_add (fun _ : Fin n => false) (fun _ : Fin n => true) hne]
        · simp [P2, twoConstDist, hne.symm]
        · intro x _ ⟨h1, h2⟩; simp [P2, twoConstDist, h1, h2]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcancel : degOne n k (fun _ => false) y + degOne n k (fun _ => true) y = 0 := by
        unfold degOne
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [degOneCoeff_const, degOneCoeff_const]; cases y t <;> simp [boolSign]
      rw [havg_y]
      unfold degHigh at *
      linarith
    have havg_div_le : condDiv n k (avgCondDensity n k P2) ≤
        (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / Real.log 2) / ((n : ℝ) ^ 2) := by
      refine le_trans (condDiv_le_chi2 (avgCondDensity_nonneg n k P2) (avgCondDensity_avg_one hkn P2)) ?_
      have hsq_le : ∀ y : Fin (2 * n - k) → Bool,
          (avgCondDensity n k P2 y - 1) ^ 2 ≤
          (1 / 2 : ℝ) * (degHigh n k (fun _ => false) y) ^ 2 +
          (1 / 2 : ℝ) * (degHigh n k (fun _ => true) y) ^ 2 := fun y => by
        rw [havg_sub y]
        nlinarith [sq_nonneg (degHigh n k (fun _ => false) y - degHigh n k (fun _ => true) y)]
      have hEH_le : ∀ b : Bool,
          (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (degHigh n k (fun _ => b) y) ^ 2 ≤
          2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2) := fun b => by
        have h1 := expectation_degHigh_sq_le hkn (fun _ => b)
        split_ifs at h1 with hk2
        · refine le_trans h1 ?_
          have hnm1 : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
            have : n ≤ 2 * (n - 1) := by omega
            have hcast : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          calc (2 : ℝ) ^ k * ((k : ℝ) ^ 6 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)))
              ≤ (2 : ℝ) ^ k * ((k : ℝ) ^ 6 / ((n : ℝ) * ((n : ℝ) / 2))) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (mul_le_mul_of_nonneg_left hnm1 (le_of_lt hn_pos))) (by positivity)
            _ = 2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2) := by ring
        · exact le_trans h1 (by positivity)
      have hE_le : (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (avgCondDensity n k P2 y - 1) ^ 2 ≤
          2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2) := by
        calc (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (avgCondDensity n k P2 y - 1) ^ 2
            ≤ (1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y,
                ((1 / 2 : ℝ) * (degHigh n k (fun _ => false) y) ^ 2 +
                 (1 / 2 : ℝ) * (degHigh n k (fun _ => true) y) ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hsq_le y) (by positivity)
          _ = (1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (degHigh n k (fun _ => false) y) ^ 2) +
              (1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (degHigh n k (fun _ => true) y) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
          _ ≤ 2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2) := by linarith [hEH_le false, hEH_le true]
      calc (1 / Real.log 2) * ((1 / (2 : ℝ) ^ (2 * n - k)) * ∑ y, (avgCondDensity n k P2 y - 1) ^ 2)
          ≤ (1 / Real.log 2) * (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / ((n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hE_le (by positivity)
        _ = (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / Real.log 2) / ((n : ℝ) ^ 2) := by ring
    -- Combine `hfirst_ge` and `havg_div_le`, multiply by `n`, and use `1 / n ≤ 1 / √n`!
    unfold condMI_k
    have hsub_ge : (∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) -
        C1 / ((n : ℝ) * Real.sqrt (n : ℝ)) -
        (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / Real.log 2) / ((n : ℝ) ^ 2) ≤
        (∑ x : Fin n → Bool, P2.pmf x * condDiv n k (condDensity n k x)) -
          condDiv n k (avgCondDensity n k P2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub_ge (le_of_lt hn_pos)
    have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hrew : (n : ℝ) * ((∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) -
        C1 / ((n : ℝ) * Real.sqrt (n : ℝ)) -
        (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / Real.log 2) / ((n : ℝ) ^ 2)) =
        ((n : ℝ) * ∑ t : Fin (2 * n - k), (pHit n k t) ^ 2) / (2 * Real.log 2) -
        C1 / Real.sqrt (n : ℝ) -
        (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / Real.log 2) / (n : ℝ) := by field_simp
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith [Real.sq_sqrt (le_of_lt hn_pos), Real.sqrt_nonneg (n : ℝ)]
    have hdiv_le : (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / Real.log 2) / (n : ℝ) ≤
        (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / Real.log 2) / Real.sqrt (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
    have hC_ge : C1 / Real.sqrt (n : ℝ) + (2 * (2 : ℝ) ^ k * (k : ℝ) ^ 6 / Real.log 2) / Real.sqrt (n : ℝ) ≤
        C_k / Real.sqrt (n : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by dsimp only [C_k]; linarith) (le_of_lt hsqrt_pos)
    linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations

