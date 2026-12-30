import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2JointArrays

/-! Second moment estimate for disjoint-alphabet injective-projection codes. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### Paley–Zygmund zero-probability bound on `TournamentBits n` -/

theorem paley_zygmund_zero_prob {n : ℕ} (Z : TournamentBits n → ℝ)
    (hZnn : ∀ ori, 0 ≤ Z ori) (hEpos : 0 < randomTournamentExpect n Z) :
    randomTournamentProb n (fun ori => Z ori = 0) ≤
      randomTournamentExpect n (fun ori => (Z ori) ^ 2) / (randomTournamentExpect n Z) ^ 2 - 1 := by
  set M := (Fintype.card (TournamentBits n) : ℝ)
  have hMpos : 0 < M := by positivity
  -- Cauchy–Schwarz on `∑_{Z > 0} Z * 1`:
  set Spos := Finset.univ.filter (fun ori : TournamentBits n => Z ori ≠ 0)
  have hsum_eq : ∑ ori : TournamentBits n, Z ori = ∑ ori ∈ Spos, Z ori := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ori _ hnot
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Spos Z (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  have hsq_le : ∑ ori ∈ Spos, (Z ori) ^ 2 ≤ ∑ ori : TournamentBits n, (Z ori) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun ori => sq_nonneg _)
  have hcs2 : (∑ ori : TournamentBits n, Z ori) ^ 2 ≤
      (∑ ori : TournamentBits n, (Z ori) ^ 2) * (Spos.card : ℝ) := by
    rw [hsum_eq]
    exact hcs.trans (mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg _))
  -- Divide by `M^2`: `(E[Z])^2 ≤ E[Z^2] * P(Z ≠ 0)`.
  have hEZ_sq : (randomTournamentExpect n Z) ^ 2 ≤
      randomTournamentExpect n (fun ori => (Z ori) ^ 2) * ((Spos.card : ℝ) / M) := by
    unfold randomTournamentExpect
    rw [div_pow, div_mul_div_comm, sq M]
    exact div_le_div_of_nonneg_right hcs2 (by positivity)
  have hE2_pos : 0 < randomTournamentExpect n (fun ori => (Z ori) ^ 2) := by
    have hpos_card : 0 ≤ (Spos.card : ℝ) / M := by positivity
    by_contra hle
    push_neg at hle
    have h0 : randomTournamentExpect n (fun ori => (Z ori) ^ 2) * ((Spos.card : ℝ) / M) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hpos_card
    nlinarith [sq_pos_of_pos hEpos]
  have hcomp : randomTournamentProb n (fun ori => Z ori = 0) + (Spos.card : ℝ) / M = 1 := by
    let P (ω : TournamentBits n) := Z ω = 0
    have hcard := @Finset.card_filter_add_card_filter_not (TournamentBits n) Finset.univ P
      (fun ω => Classical.propDecidable (P ω)) (fun ω => Classical.propDecidable (¬ P ω))
    change randomTournamentProb n P + (Spos.card : ℝ) / M = 1
    unfold randomTournamentProb
    rw [← add_div, ← Nat.cast_add]
    have hposEq :
        (@Finset.filter (TournamentBits n) (fun ω => ¬ P ω)
          (fun ω => Classical.propDecidable (¬ P ω)) Finset.univ).card = Spos.card := by
      congr 1
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Spos]
    rw [hposEq] at hcard
    rw [hcard, Finset.card_univ, div_self hMpos.ne']
  -- `1 - P(Z = 0) = P(Z ≠ 0) ≥ (E[Z])^2 / E[Z^2]`, so `P(Z = 0) ≤ 1 - 1/R ≤ R - 1` where `R = E[Z^2]/(E[Z])^2`!
  set R := randomTournamentExpect n (fun ori => (Z ori) ^ 2) / (randomTournamentExpect n Z) ^ 2
  have hRpos : 0 < R := div_pos hE2_pos (sq_pos_of_pos hEpos)
  have h1 : 1 / R ≤ (Spos.card : ℝ) / M := by
    dsimp [R]
    rw [one_div_div, div_le_iff₀ hE2_pos, mul_comm]
    exact hEZ_sq
  have h2 : 1 - 1 / R ≤ R - 1 := by
    have hsq : 0 ≤ (R - 1) ^ 2 / R := div_nonneg (sq_nonneg _) hRpos.le
    have hid : (R - 1) ^ 2 / R = (R - 1) - (1 - 1 / R) := by field_simp [hRpos.ne'] <;> ring
    linarith
  linarith

/-! ### Disjoint-alphabet second-moment lower bound (Eq. (12)–(13) of `main.tex`) -/

set_option maxHeartbeats 1000000 in
/-- Helper: counting embeddings `g : Fin m ↪ Fin N` having exact image overlap `b` with a fixed
    `m`-element subset `U ⊆ Fin N`:
    `|{g : Fin m ↪ Fin N | |(image g) ∩ U| = b}| / (N.descFactorial m) ≤ (m² / (N - m))^b`. -/
theorem emb_overlap_fraction_le {N m b : ℕ} (hmb : b ≤ m) (hmN : m < N) :
    ∀ U : Finset (Fin N), U.card = m →
      (((Finset.univ : Finset (Fin m ↪ Fin N)).filter (fun (g : Fin m ↪ Fin N) =>
        ((Finset.univ.image g) ∩ U).card = b)).card : ℝ) / (N.descFactorial m : ℝ) ≤
      ((m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ))) ^ b := by
  intro U hU
  set S := (Finset.univ : Finset (Fin m ↪ Fin N)).filter (fun (g : Fin m ↪ Fin N) => ((Finset.univ.image g) ∩ U).card = b)
  -- Every `g ∈ S` is determined by:
  -- 1. `I := {r : Fin m | g r ∈ U}` (a `b`-subset of `Fin m`, `m.choose b` choices),
  -- 2. the restriction `g|_I : I ↪ U` (`m.descFactorial b` choices),
  -- 3. the restriction `g|_{Iᶜ} : Iᶜ ↪ Uᶜ` (`(N - m).descFactorial (m - b)` choices).
  have hcard_S : S.card ≤ m.choose b * m.descFactorial b * (N - m).descFactorial (m - b) := by
    let rows (g : Fin m ↪ Fin N) := Finset.univ.filter (fun r => g r ∈ U)
    have hrows (g : Fin m ↪ Fin N) : (rows g).card = ((Finset.univ.image g) ∩ U).card := by
      have himg : (rows g).image g = (Finset.univ.image g) ∩ U := by
        ext x
        simp only [rows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨r, hr, rfl⟩
          exact ⟨⟨r, rfl⟩, hr⟩
        · rintro ⟨⟨r, rfl⟩, hr⟩
          exact ⟨r, hr, rfl⟩
      rw [← Finset.card_image_of_injective (rows g) g.injective, himg]
    have hmaps : (S : Set (Fin m ↪ Fin N)).MapsTo rows ((Finset.univ : Finset (Fin m)).powersetCard b) := by
      intro g hg
      have h : ((Finset.univ.image g) ∩ U).card = b := (Finset.mem_filter.mp hg).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hrows g).trans h⟩
    have hsplit : S.card = ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
        (S.filter (fun g => Finset.univ.filter (fun r => g r ∈ U) = I)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsplit]
    have hfiber : ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
        (S.filter (fun g => Finset.univ.filter (fun r => g r ∈ U) = I)).card ≤
          m.descFactorial b * (N - m).descFactorial (m - b) := by
      intro I hI
      have hIcard : I.card = b := (Finset.mem_powersetCard.mp hI).2
      have hIccard : Iᶜ.card = m - b := by
        rw [Finset.card_compl, Fintype.card_fin, hIcard]
      have hUccard : Uᶜ.card = N - m := by
        rw [Finset.card_compl, Fintype.card_fin, hU]
      let Ic : Finset (Fin m) := Iᶜ
      let Uc : Finset (Fin N) := Uᶜ
      let F := S.filter (fun g => Finset.univ.filter (fun r => g r ∈ U) = I)
      let restrict (g : F) : (I ↪ U) × (Ic ↪ Uc) :=
        let hg : Finset.univ.filter (fun r => g.1 r ∈ U) = I := (Finset.mem_filter.mp g.2).2
        (⟨fun r => ⟨g.1 r.1, (Finset.mem_filter.mp (show r.1 ∈
              Finset.univ.filter (fun j => g.1 j ∈ U) by rw [hg]; exact r.2)).2⟩,
            fun r₁ r₂ h => Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩,
         ⟨fun r => ⟨g.1 r.1, by
              change g.1 r.1 ∈ Uᶜ
              rw [Finset.mem_compl]
              intro hin
              have hr : r.1 ∈ I := by
                rw [← hg]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩
              exact (Finset.mem_compl.mp (show r.1 ∈ Iᶜ from r.2)) hr⟩,
            fun r₁ r₂ h => Subtype.ext (g.1.injective (congrArg Subtype.val h))⟩)
      have hInj : Function.Injective restrict := by
        intro g₁ g₂ heq
        apply Subtype.ext
        apply Function.Embedding.ext
        intro r
        by_cases hr : r ∈ I
        · exact congrArg (fun p : (I ↪ U) × (Ic ↪ Uc) => (p.1 ⟨r, hr⟩).1) heq
        · have hrc : r ∈ Ic := Finset.mem_compl.mpr hr
          exact congrArg (fun p : (I ↪ U) × (Ic ↪ Uc) => (p.2 ⟨r, hrc⟩).1) heq
      have hcard_prod : Fintype.card ((I ↪ U) × (Ic ↪ Uc)) =
          m.descFactorial b * (N - m).descFactorial (m - b) := by
        rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq]
        simp only [Fintype.card_coe, hIcard, hU, Ic, Uc, hIccard, hUccard]
      change F.card ≤ _
      rw [← hcard_prod, ← Fintype.card_coe]
      exact Fintype.card_le_of_injective restrict hInj
    calc ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
            (S.filter (fun g => Finset.univ.filter (fun r => g r ∈ U) = I)).card
        ≤ ∑ _I ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
            (m.descFactorial b * (N - m).descFactorial (m - b)) := Finset.sum_le_sum hfiber
      _ = m.choose b * (m.descFactorial b * (N - m).descFactorial (m - b)) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = m.choose b * m.descFactorial b * (N - m).descFactorial (m - b) := by ring
  -- Now compare with `N.descFactorial m = N.descFactorial b * (N - b).descFactorial (m - b)`!
  have hdesc_split : N.descFactorial m = N.descFactorial b * (N - b).descFactorial (m - b) := by
    rw [mul_comm]
    exact (Nat.descFactorial_mul_descFactorial (n := N) hmb).symm
  have hdesc_mono : (N - m).descFactorial (m - b) ≤ (N - b).descFactorial (m - b) :=
    Nat.descFactorial_le _ (by omega)
  have hdesc_lb_aux (j : ℕ) (hj : j ≤ m) : (N - m) ^ j ≤ N.descFactorial j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.descFactorial_succ]
      have h1 : (N - m) ^ j ≤ N.descFactorial j := ih (by omega)
      have h2 : N - m ≤ N - j := by omega
      simpa only [mul_comm] using Nat.mul_le_mul h1 h2
  have hdesc_lb := hdesc_lb_aux b hmb
  have hpos_den : (0 : ℝ) < (N.descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hpos_Nm : (0 : ℝ) < ((N : ℝ) - (m : ℝ)) := by
    have : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
    linarith
  have hcho_le : m.choose b ≤ m ^ b :=
    (Nat.choose_le_descFactorial m b).trans (Nat.descFactorial_le_pow m b)
  have hdesc_m_le : m.descFactorial b ≤ m ^ b := Nat.descFactorial_le_pow m b
  rw [div_pow, div_le_div_iff₀ hpos_den (pow_pos hpos_Nm b)]
  have hNsub : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub hmN.le
  have hnat_final : S.card * (N - m) ^ b ≤ (m ^ 2) ^ b * N.descFactorial m := by
    calc S.card * (N - m) ^ b
        ≤ (m.choose b * m.descFactorial b * (N - m).descFactorial (m - b)) * (N - m) ^ b :=
          Nat.mul_le_mul_right _ hcard_S
      _ = (m.choose b * m.descFactorial b) * ((N - m) ^ b * (N - m).descFactorial (m - b)) := by ring
      _ ≤ (m ^ b * m ^ b) * (N.descFactorial b * (N - b).descFactorial (m - b)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hcho_le hdesc_m_le) (Nat.mul_le_mul hdesc_lb hdesc_mono)
      _ = (m ^ 2) ^ b * N.descFactorial m := by
          rw [← hdesc_split, ← mul_pow, sq]
  rw [← hNsub]
  exact_mod_cast hnat_final

set_option maxHeartbeats 3000000 in
/-- **Disjoint-Alphabet Second-Moment Lower Bound (Theorem 2, Part 1 core):**
    Fix `k ≥ 2`, `N = n / k`, `1 ≤ m < N`, and prescribed disjoint blocks `B_i = {i*N + j | j < N}`.
    Let `r := (m² / (N - m)) * exp(λ_k * m / (2 k))`. If `r < 1`, then the probability that NO
    length-`k` disjoint-alphabet Sperner code of size `m` exists inside `B_0 × ... × B_{k-1}` is
    at most `(1 - r)^{-k} - 1`. In particular `P[d_k(T_n) < m] ≤ (1 - r)^{-k} - 1`. -/
theorem disjoint_lower_prob_le {n k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmN : m < n / k)
    (hr : ((m : ℝ) ^ 2 / (((n / k : ℕ) : ℝ) - (m : ℝ))) *
        Real.exp (lambdaK k * (m : ℝ) / (2 * (k : ℝ))) < 1) :
    let N := n / k
    let r := ((m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ))) * Real.exp (lambdaK k * (m : ℝ) / (2 * (k : ℝ)))
    randomTournamentProb n (fun ori =>
      ¬ ∃ C : Finset (Fin k → Fin n),
        IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k C ∧ C.card = m ∧
        ∀ x ∈ C, ∀ i : Fin k, i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N) ≤
      (1 - r) ^ (-(k : ℤ)) - 1 := by
  intro N r
  have hkN_le : k * N ≤ n := Nat.mul_div_le n k
  let Cand := Fin k → (Fin m ↪ Fin N)
  let emb : Cand → Fin m → Fin k → Fin n := fun A r_idx i =>
    ⟨i.1 * N + (A i r_idx).1, by
      have hi : i.1 + 1 ≤ k := i.2
      have h1 : (i.1 + 1) * N ≤ k * N := Nat.mul_le_mul_right N hi
      have h2 := (A i r_idx).2
      nlinarith⟩
  have hemb_inj : ∀ (A : Cand) (i : Fin k), Function.Injective (fun r_idx => emb A r_idx i) := by
    intro A i r₁ r₂ h
    have hval := congrArg Fin.val h
    simp only [emb] at hval
    exact (A i).injective (Fin.ext (by omega))
  have hemb_disj : ∀ (A : Cand) (i₁ i₂ : Fin k), i₁ ≠ i₂ →
      ∀ r₁ r₂ : Fin m, emb A r₁ i₁ ≠ emb A r₂ i₂ := by
    intro A i₁ i₂ hne r₁ r₂ h
    have hval := congrArg Fin.val h
    simp only [emb] at hval
    have h1 := (A i₁ r₁).2; have h2 := (A i₂ r₂).2
    have hne' : i₁.1 ≠ i₂.1 := Fin.val_ne_of_ne hne
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (i₁.1 + 1) * N ≤ i₂.1 * N := Nat.mul_le_mul_right N hlt
      nlinarith
    · have : (i₂.1 + 1) * N ≤ i₁.1 * N := Nat.mul_le_mul_right N hgt
      nlinarith
  let Good (A : Cand) (ori : TournamentBits n) : Prop :=
    ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ → ∃ i : Fin k, (tournamentOfBits n ori).edge (emb A r₁ i) (emb A r₂ i)
  let Z : TournamentBits n → ℝ := fun ori =>
    ((Finset.univ.filter (fun A : Cand => Good A ori)).card : ℝ)
  -- If `Z ori ≠ 0`, then the witness `A` yields a size-`m` disjoint code inside the prescribed blocks!
  have hsub_zero : Finset.univ.filter (fun ori : TournamentBits n =>
      ¬ ∃ C : Finset (Fin k → Fin n),
        IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k C ∧ C.card = m ∧
        ∀ x ∈ C, ∀ i : Fin k, i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N) ⊆
      Finset.univ.filter (fun ori : TournamentBits n => Z ori = 0) := by
    intro ori hori
    rw [Finset.mem_filter] at hori ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hne
    have hpos : 0 < (Finset.univ.filter (fun A : Cand => Good A ori)).card := by
      dsimp [Z] at hne; exact Nat.pos_of_ne_zero (by exact_mod_cast hne)
    obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
    have hAgood : Good A ori := (Finset.mem_filter.mp hA).2
    apply hori.2
    let C : Finset (Fin k → Fin n) := Finset.univ.image (emb A)
    have hrow_inj : Function.Injective (emb A) := fun r₁ r₂ h =>
      hemb_inj A ⟨0, by omega⟩ (congrFun h ⟨0, by omega⟩)
    refine ⟨C, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨r₂, _, rfl⟩
      exact hAgood r₁ r₂ (fun h => hxy (congrArg (emb A) h))
    · intro i x hx y hy heq
      rcases Finset.mem_image.mp hx with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨r₂, _, rfl⟩
      exact congrArg (emb A) (hemb_inj A i heq)
    · intro i₁ i₂ hne' x hx y hy
      rcases Finset.mem_image.mp hx with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨r₂, _, rfl⟩
      exact hemb_disj A i₁ i₂ hne' r₁ r₂
    · rw [Finset.card_image_of_injective _ hrow_inj, Finset.card_univ, Fintype.card_fin]
    · intro x hx i
      rcases Finset.mem_image.mp hx with ⟨r₁, _, rfl⟩
      dsimp [emb]
      have hlt := (A i r₁).2
      constructor <;> nlinarith
  -- Compute `E[Z] = |Cand| * p_k^{C(m, 2)} > 0`!
  have hEZ : randomTournamentExpect n Z = (Fintype.card Cand : ℝ) * (pkParam k) ^ (m.choose 2) := by
    unfold randomTournamentExpect
    have hsum : ∑ ori : TournamentBits n, Z ori =
        ∑ A : Cand, ((Finset.univ.filter (Good A)).card : ℝ) := by
      have h1 : ∀ ori : TournamentBits n, Z ori = ∑ A : Cand, if Good A ori then (1 : ℝ) else 0 := by
        intro ori; dsimp [Z]; rw [Finset.sum_boole]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _
      rw [Finset.sum_boole]
    rw [hsum, Finset.sum_div]
    have hterm : ∀ A : Cand,
        ((Finset.univ.filter (Good A)).card : ℝ) / (Fintype.card (TournamentBits n) : ℝ) =
        (pkParam k) ^ (m.choose 2) := by
      intro A
      have h := disjoint_array_prob_eq hk (emb A) (hemb_inj A) (hemb_disj A)
      unfold randomTournamentProb at h
      convert h using 2
      apply congrArg (fun c : ℕ => (c : ℝ))
      apply congrArg Finset.card
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good]
    rw [Finset.sum_congr rfl (fun A _ => hterm A), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCand_card : Fintype.card Cand = (N.descFactorial m) ^ k := by
    simp [Cand, Fintype.card_fun, Fintype.card_embedding_eq, Fintype.card_fin]
  have hCand_pos : 0 < Fintype.card Cand := by
    rw [hCand_card]; exact pow_pos (Nat.descFactorial_pos.mpr hmN.le) k
  have hEZ_pos : 0 < randomTournamentExpect n Z := by
    rw [hEZ]; exact mul_pos (by exact_mod_cast hCand_pos) (pow_pos (pkParam_pos hk) _)
  -- Pair bound: for any `A, A' : Cand`, letting `b i := ((image (A i)) ∩ (image (A' i))).card`,
  -- `P(Good A ∧ Good A') ≤ p_k^{2 C(m, 2)} * exp((λ_k * m / (2 k)) * ∑ i, b i)`!
  have hpair_bound : ∀ A A' : Cand,
      randomTournamentProb n (fun ori => Good A ori ∧ Good A' ori) ≤
        (pkParam k) ^ (2 * m.choose 2) *
        Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) *
          ∑ i : Fin k, (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card : ℝ)) := by
    intro A A'
    -- Let `E_A` be the edge bits used by `A`, `E_A'` by `A'`, and `S = E_A ∩ E_A'`!
    let E := { p : Fin n × Fin n // p.1 < p.2 }
    let P := { q : Fin m × Fin m // q.1 < q.2 }
    let edgeOf (B : Cand) := arrayEdgeOf (emb B) (hemb_inj B)
    let EA : Finset E := Finset.univ.image (edgeOf A)
    let EA' : Finset E := Finset.univ.image (edgeOf A')
    let S : Finset E := EA ∩ EA'
    -- Bound `S.card ≤ ∑ i, (b_i).choose 2`!
    have hS_card : S.card ≤ ∑ i : Fin k, (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card).choose 2 := by
      -- Every `e ∈ S` lies in `EA`, so `e = edgeBit (emb A r₁ i) (emb A r₂ i)` for some unique `i`;
      -- and since `e ∈ EA'`, both endpoints lie in `(image (A i)) ∩ (image (A' i))` (shifted by `i * N`)!
      let pairSet (i : Fin k) : Finset E :=
        (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).powersetCard 2).biUnion (fun s =>
          Finset.univ.filter (fun e : E =>
            ∃ u ∈ s, ∃ v ∈ s, u < v ∧
              e.1.1.1 = i.1 * N + u.1 ∧ e.1.2.1 = i.1 * N + v.1))
      have hS_sub : S ⊆ Finset.univ.biUnion pairSet := by
        intro e he
        have heA : e ∈ EA := (Finset.mem_inter.mp he).1
        have heA' : e ∈ EA' := (Finset.mem_inter.mp he).2
        rcases Finset.mem_image.mp heA with ⟨⟨p, i⟩, _, hpe⟩
        rcases Finset.mem_image.mp heA' with ⟨⟨p', i'⟩, _, hp'e⟩
        -- Show `i = i'` because endpoints lie in disjoint blocks!
        have hii' : i = i' := by
          by_contra hne
          have hval : (edgeOf A (p, i)).1 = (edgeOf A' (p', i')).1 := congrArg Subtype.val (hpe.trans hp'e.symm)
          -- First coordinate of `edgeOf A (p, i)` lies in `[i*N, (i+1)*N)`, while of `edgeOf A' (p', i')` lies in `[i'*N, (i'+1)*N)`!
          have hin_block : ∀ (B : Cand) (q : P) (j : Fin k),
              j.1 * N ≤ (edgeOf B (q, j)).1.1.1 ∧ (edgeOf B (q, j)).1.1.1 < (j.1 + 1) * N := by
            intro B q j; unfold edgeOf arrayEdgeOf edgeBit emb
            split_ifs
            · have hlt := (B j q.1.1).2; constructor <;> nlinarith
            · have hlt := (B j q.1.2).2; constructor <;> nlinarith
          have hb1 := hin_block A p i
          have hb2 := hin_block A' p' i'
          rw [hval] at hb1
          have hne' : i.1 ≠ i'.1 := Fin.val_ne_of_ne hne
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have : (i.1 + 1) * N ≤ i'.1 * N := Nat.mul_le_mul_right N hlt; omega
          · have : (i'.1 + 1) * N ≤ i.1 * N := Nat.mul_le_mul_right N hgt; omega
        subst hii'
        -- Extract `u < v` in `(image (A i)) ∩ (image (A' i))` representing `e`!
        have hex_uv : ∀ (B : Cand) (q : P), edgeOf B (q, i) = e →
            ∃ u ∈ Finset.univ.image (B i), ∃ v ∈ Finset.univ.image (B i),
              u < v ∧ e.1.1.1 = i.1 * N + u.1 ∧ e.1.2.1 = i.1 * N + v.1 := by
          intro B q hq
          rw [← hq]; unfold edgeOf arrayEdgeOf edgeBit emb
          split_ifs with hlt
          · refine ⟨B i q.1.1, Finset.mem_image.mpr ⟨q.1.1, Finset.mem_univ _, rfl⟩,
              B i q.1.2, Finset.mem_image.mpr ⟨q.1.2, Finset.mem_univ _, rfl⟩, ?_, rfl, rfl⟩
            change (B i q.1.1).1 < (B i q.1.2).1
            have : i.1 * N + (B i q.1.1).1 < i.1 * N + (B i q.1.2).1 := hlt
            omega
          · refine ⟨B i q.1.2, Finset.mem_image.mpr ⟨q.1.2, Finset.mem_univ _, rfl⟩,
              B i q.1.1, Finset.mem_image.mpr ⟨q.1.1, Finset.mem_univ _, rfl⟩, ?_, rfl, rfl⟩
            have hne_q : (B i q.1.1).1 ≠ (B i q.1.2).1 := fun h =>
              ne_of_lt q.2 ((B i).injective (Fin.ext h))
            have hge : i.1 * N + (B i q.1.2).1 ≤ i.1 * N + (B i q.1.1).1 := not_lt.mp hlt
            change (B i q.1.2).1 < (B i q.1.1).1
            omega
        obtain ⟨u, huA, v, hvA, huv, he1, he2⟩ := hex_uv A p hpe
        obtain ⟨u', hu'A', v', hv'A', _, he1', he2'⟩ := hex_uv A' p' hp'e
        have hu_eq : u = u' := Fin.ext (by omega)
        have hv_eq : v = v' := Fin.ext (by omega)
        rw [← hu_eq] at hu'A'; rw [← hv_eq] at hv'A'
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨{u, v}, ?_, ?_⟩⟩
        · rw [Finset.mem_powersetCard]
          refine ⟨Finset.insert_subset (Finset.mem_inter.mpr ⟨huA, hu'A'⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hvA, hv'A'⟩)),
            Finset.card_pair (ne_of_lt huv)⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, Finset.mem_insert_self _ _,
            v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), huv, he1, he2⟩
      calc S.card
          ≤ (Finset.univ.biUnion pairSet).card := Finset.card_le_card hS_sub
        _ ≤ ∑ i : Fin k, (pairSet i).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin k, (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card).choose 2 := by
            apply Finset.sum_le_sum; intro i _
            calc (pairSet i).card
                ≤ ∑ s ∈ ((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).powersetCard 2,
                    (Finset.univ.filter (fun e : E => ∃ u ∈ s, ∃ v ∈ s, u < v ∧
                      e.1.1.1 = i.1 * N + u.1 ∧ e.1.2.1 = i.1 * N + v.1)).card := Finset.card_biUnion_le
              _ ≤ ∑ _s ∈ ((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).powersetCard 2, 1 := by
                    apply Finset.sum_le_sum; intro s hs
                    rw [Finset.card_le_one]
                    intro e₁ he₁ e₂ he₂
                    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
                    rcases (Finset.mem_filter.mp he₁).2 with ⟨u₁, hu₁, v₁, hv₁, huv₁, h1a, h1b⟩
                    rcases (Finset.mem_filter.mp he₂).2 with ⟨u₂, hu₂, v₂, hv₂, huv₂, h2a, h2b⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hv₁ hu₂ hv₂
                    have hu_eq : u₁ = u₂ ∧ v₁ = v₂ := by
                      rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl <;>
                      rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl
                      all_goals first | exact ⟨rfl, rfl⟩ | exact absurd huv₁ (lt_irrefl _) |
                        exact absurd huv₂ (lt_irrefl _) | exact absurd huv₁ (lt_asymm huv₂)
                    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
              _ = (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card).choose 2 := by
                    rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_one]
    let F (b : Bool) : Fin m → Fin k → Fin n := if b then emb A' else emb A
    have hF_inj (b : Bool) (i : Fin k) : Function.Injective (fun r : Fin m => F b r i) := by
      cases b
      · exact hemb_inj A i
      · exact hemb_inj A' i
    have hF_disj (b : Bool) (i j : Fin k) (h : i ≠ j) (r s : Fin m) : F b r i ≠ F b s j := by
      cases b
      · exact hemb_disj A i j h r s
      · exact hemb_disj A' i j h r s
    have hGood : (fun ω : TournamentBits n => Good A ω ∧ Good A' ω) =
        (fun ω : TournamentBits n => ∀ b (r s : Fin m), r ≠ s →
          ∃ i : Fin k, (tournamentOfBits n ω).edge (F b r i) (F b s i)) := by
      funext ω
      apply propext
      constructor
      · intro h b
        cases b
        · exact h.1
        · exact h.2
      · intro h
        exact ⟨h false, h true⟩
    have h1 := disjoint_arrays_joint_prob_le hk F hF_inj hF_disj
    change randomTournamentProb n (fun ω => ∀ b (r s : Fin m), r ≠ s →
      ∃ i : Fin k, (tournamentOfBits n ω).edge (F b r i) (F b s i)) ≤
      pkParam k ^ (2 * m.choose 2) * pkParam k ^ (-(S.card : ℝ) / (k : ℝ)) at h1
    rw [← hGood] at h1
    refine h1.trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (pkParam_pos hk).le _)
    rw [Real.rpow_def_of_pos (pkParam_pos hk)]
    apply Real.exp_le_exp.mpr
    have hrew : Real.log (pkParam k) * (-(S.card : ℝ) / (k : ℝ)) =
        (lambdaK k / (k : ℝ)) * (S.card : ℝ) := by unfold lambdaK; ring
    rw [hrew]
    have hlam_nn : 0 ≤ lambdaK k / (k : ℝ) := by
      have : 0 < lambdaK k := by unfold lambdaK; rw [neg_pos]; exact Real.log_neg (pkParam_pos hk) (pkParam_lt_one hk)
      positivity
    have hS_le : (S.card : ℝ) ≤ ((m : ℝ) / 2) *
        ∑ i : Fin k, (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card : ℝ) := by
      have h1' : (S.card : ℝ) ≤ ∑ i : Fin k,
          ((((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card).choose 2 : ℝ) := by
        exact_mod_cast hS_card
      refine h1'.trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      set bi := ((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card
      have hbi_le_m : bi ≤ m :=
        (Finset.card_le_card Finset.inter_subset_left).trans
          (Finset.card_image_le.trans (by simp))
      have hcho : 2 * bi.choose 2 ≤ m * bi := by
        rw [Nat.choose_two_right]
        have hdiv : bi * (bi - 1) / 2 * 2 = bi * (bi - 1) :=
          Nat.div_mul_cancel (Nat.even_mul_pred_self bi).two_dvd
        have hle : bi * (bi - 1) ≤ m * bi := by
          rw [mul_comm m bi]; exact Nat.mul_le_mul_left bi (by omega)
        omega
      have hchoR : 2 * (bi.choose 2 : ℝ) ≤ (m : ℝ) * (bi : ℝ) := by exact_mod_cast hcho
      linarith
    have hscale : lambdaK k / (k : ℝ) * ((m : ℝ) / 2) =
        lambdaK k * (m : ℝ) / (2 * (k : ℝ)) := by
      rw [div_mul_div_comm, mul_comm (k : ℝ) 2]
    exact (mul_le_mul_of_nonneg_left hS_le hlam_nn).trans_eq (by rw [← mul_assoc, hscale])
  -- Step 3: Sum `hpair_bound` over `A, A' : Cand` to bound `E[Z^2] / (E[Z])^2 ≤ (1 - r)^{-k}`!
  have hEZ2_ratio : randomTournamentExpect n (fun ori => (Z ori) ^ 2) / (randomTournamentExpect n Z) ^ 2 ≤
      (1 - r) ^ (-(k : ℤ)) := by
    have hEZ2_eq : randomTournamentExpect n (fun ori => (Z ori) ^ 2) =
        ∑ A : Cand, ∑ A' : Cand, randomTournamentProb n (fun ori => Good A ori ∧ Good A' ori) := by
      unfold randomTournamentExpect randomTournamentProb
      simp_rw [← Finset.sum_div]
      congr 1
      have hsq_ori : ∀ ori : TournamentBits n,
          (Z ori) ^ 2 = ∑ A : Cand, ∑ A' : Cand, if Good A ori ∧ Good A' ori then (1 : ℝ) else 0 := by
        intro ori
        dsimp [Z]
        rw [sq, ← Finset.sum_boole (s := Finset.univ) (p := fun A : Cand => Good A ori),
          Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro A _
        apply Finset.sum_congr rfl; intro A' _
        split_ifs <;> simp_all
      simp_rw [hsq_ori]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A' _
      rw [Finset.sum_boole]
      apply congrArg (fun c : ℕ => (c : ℝ))
      apply congrArg Finset.card
      ext ori
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hEZ2_eq, hEZ, mul_pow, ← pow_mul, mul_comm (m.choose 2) 2]
    have hdiv_le : (∑ A : Cand, ∑ A' : Cand, randomTournamentProb n (fun ori => Good A ori ∧ Good A' ori)) /
        ((Fintype.card Cand : ℝ) ^ 2 * (pkParam k) ^ (2 * m.choose 2)) ≤
        (1 / (Fintype.card Cand : ℝ)) * ∑ A : Cand,
          (1 / (Fintype.card Cand : ℝ)) * ∑ A' : Cand,
            Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) *
              ∑ i : Fin k, (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card : ℝ)) := by
      have hp2 : (0 : ℝ) < (pkParam k) ^ (2 * m.choose 2) := pow_pos (pkParam_pos hk) _
      have hC2 : (0 : ℝ) < (Fintype.card Cand : ℝ) := by exact_mod_cast hCand_pos
      calc (∑ A : Cand, ∑ A' : Cand, randomTournamentProb n (fun ori => Good A ori ∧ Good A' ori)) /
            ((Fintype.card Cand : ℝ) ^ 2 * (pkParam k) ^ (2 * m.choose 2))
          ≤ (∑ A : Cand, ∑ A' : Cand, (pkParam k) ^ (2 * m.choose 2) *
              Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) *
                ∑ i : Fin k, (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card : ℝ))) /
            ((Fintype.card Cand : ℝ) ^ 2 * (pkParam k) ^ (2 * m.choose 2)) :=
              div_le_div_of_nonneg_right
                (Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun A' _ => hpair_bound A A') (by positivity)
        _ = (1 / (Fintype.card Cand : ℝ)) * ∑ A : Cand,
              (1 / (Fintype.card Cand : ℝ)) * ∑ A' : Cand,
                Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) *
                  ∑ i : Fin k, (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card : ℝ)) := by
              simp_rw [← Finset.mul_sum]
              field_simp [hp2.ne', hC2.ne']
    refine hdiv_le.trans ?_
    -- For each fixed `A : Cand`, the inner average over `A'` factors across `i : Fin k`,
    -- and each coordinate factor is `≤ (1 - r)^{-1}`!
    have hinner_A : ∀ A : Cand,
        (1 / (Fintype.card Cand : ℝ)) * ∑ A' : Cand,
          Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) *
            ∑ i : Fin k, (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card : ℝ)) ≤
        (1 - r) ^ (-(k : ℤ)) := by
      intro A
      have hprod_A' : ∀ A' : Cand,
          Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) *
            ∑ i : Fin k, (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card : ℝ)) =
          ∏ i : Fin k, Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) *
            (((Finset.univ.image (A i)) ∩ (Finset.univ.image (A' i))).card : ℝ)) := by
        intro A'; rw [Finset.mul_sum, Real.exp_sum]
      simp only [hprod_A']
      rw [← Fintype.prod_sum (fun i : Fin k => fun g : Fin m ↪ Fin N =>
        Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) *
          (((Finset.univ.image (A i)) ∩ (Finset.univ.image g)).card : ℝ)))]
      have hweight : 1 / (Fintype.card Cand : ℝ) =
          ∏ _i : Fin k, (N.descFactorial m : ℝ)⁻¹ := by
        rw [hCand_card, Nat.cast_pow, one_div, ← inv_pow, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      rw [hweight, ← Finset.prod_mul_distrib]
      have hcoord : ∀ i : Fin k,
          ((N.descFactorial m : ℝ)⁻¹ * ∑ g : Fin m ↪ Fin N,
            Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) *
              (((Finset.univ.image (A i)) ∩ (Finset.univ.image g)).card : ℝ))) ≤ (1 - r)⁻¹ := by
        intro i
        set U := Finset.univ.image (A i)
        have hUcard : U.card = m := by
          rw [Finset.card_image_of_injective _ (A i).injective, Finset.card_univ, Fintype.card_fin]
        have hfiber : ∑ g : Fin m ↪ Fin N,
            Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) * ((U ∩ (Finset.univ.image g)).card : ℝ)) =
            ∑ b ∈ Finset.range (m + 1),
              (((Finset.univ : Finset (Fin m ↪ Fin N)).filter (fun g : Fin m ↪ Fin N =>
                ((Finset.univ.image g) ∩ U).card = b)).card : ℝ) *
              Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) * (b : ℝ)) := by
          have hmem : ∀ g ∈ (Finset.univ : Finset (Fin m ↪ Fin N)),
              ((Finset.univ.image g) ∩ U).card ∈ Finset.range (m + 1) := by
            intro g _; rw [Finset.mem_range]
            have : ((Finset.univ.image g) ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
            omega
          rw [← Finset.sum_fiberwise_of_maps_to hmem]
          apply Finset.sum_congr rfl; intro b _
          have hconst : ∀ g ∈ Finset.univ.filter (fun g : Fin m ↪ Fin N => ((Finset.univ.image g) ∩ U).card = b),
              Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) * ((U ∩ (Finset.univ.image g)).card : ℝ)) =
              Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) * (b : ℝ)) := by
            intro g hg
            rw [Finset.inter_comm, (Finset.mem_filter.mp hg).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [hfiber, Finset.mul_sum]
        have hgeom_sum : ∑ b ∈ Finset.range (m + 1), r ^ b ≤ (1 - r)⁻¹ := by
          have hr0 : 0 ≤ r := by
            dsimp [r]; have : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
            positivity
          have hr1 : r < 1 := hr
          have h1mr : 0 < 1 - r := sub_pos.mpr hr1
          calc
            _ = (1 - r ^ (m + 1)) * (1 - r)⁻¹ := by
              rw [geom_sum_eq hr1.ne]
              field_simp [h1mr.ne', sub_ne_zero.mpr hr1.ne] <;> ring
            _ ≤ _ := by
              simpa only [one_mul] using
                mul_le_mul_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 (m + 1)))
                  (inv_nonneg.mpr h1mr.le)
        refine le_trans ?_ hgeom_sum
        apply Finset.sum_le_sum; intro b hb
        have hbm : b ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        have hfrac := emb_overlap_fraction_le hbm hmN U hUcard
        have hr_pow : r ^ b = ((m : ℝ) ^ 2 / ((N : ℝ) - (m : ℝ))) ^ b *
            Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) * (b : ℝ)) := by
          dsimp [r]; rw [mul_pow, ← Real.exp_nat_mul, mul_comm (b : ℝ)]
        rw [hr_pow, ← mul_assoc, inv_mul_eq_div]
        exact mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le
      calc ∏ i : Fin k, ((N.descFactorial m : ℝ)⁻¹ * ∑ g : Fin m ↪ Fin N,
              Real.exp ((lambdaK k * (m : ℝ) / (2 * (k : ℝ))) *
                (((Finset.univ.image (A i)) ∩ (Finset.univ.image g)).card : ℝ)))
          ≤ ∏ _i : Fin k, (1 - r)⁻¹ := Finset.prod_le_prod₀
            (fun i _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
            (fun i _ => hcoord i)
        _ = (1 - r) ^ (-(k : ℤ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_neg, zpow_natCast, inv_pow]
    calc (1 / (Fintype.card Cand : ℝ)) * ∑ A : Cand, _
        ≤ (1 / (Fintype.card Cand : ℝ)) * ∑ _A : Cand, (1 - r) ^ (-(k : ℤ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => hinner_A A) (by positivity)
      _ = (1 - r) ^ (-(k : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel (by exact_mod_cast hCand_pos.ne'), one_mul]
  -- Combine `hsub_zero`, `paley_zygmund_zero_prob`, and `hEZ2_ratio`!
  have hmono : randomTournamentProb n (fun ori =>
      ¬ ∃ C : Finset (Fin k → Fin n),
        IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k C ∧ C.card = m ∧
        ∀ x ∈ C, ∀ i : Fin k, i.1 * N ≤ (x i).1 ∧ (x i).1 < (i.1 + 1) * N) ≤
      randomTournamentProb n (fun ori => Z ori = 0) := by
    unfold randomTournamentProb
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro ori h
    have hImp := Finset.subset_iff.mp hsub_zero
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hImp h ⊢
    exact hImp h
  have hpz := paley_zygmund_zero_prob Z (fun ori => Nat.cast_nonneg _) hEZ_pos
  linarith

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
