import InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBoundsSupport.Schmidt

/-!
# Proposition 1 (`prop:twospike`): Two-Spike `APPT_{m,n}` Criterion and Dual Equivalence

Proves:
- `twoSpikeMat`: diagonal bipartite matrix with two-spike spectrum `(l₁, l₂, b, ..., b)`.
- `pureStatePT_diagonalization`: Hildebrand's pure-state partial-transpose spectrum
  `{s_i^2, ± s_i s_j, 0}` via an explicit unitary eigenbasis.
- `prop_twospike_appt_iff` (Proposition 1, part 1): for `3 ≤ m ≤ n`, a two-spike density spectrum
  `(l₁, l₂, b, ..., b)` lies in `APPT_{m,n}` iff `(l₁ - b)^2 + (l₂ - b)^2 ≤ 4 b^2`.
- `prop_twospike_as_eq_appt_iff` (Proposition 1, part 2): `AS_{m,n}` coincides with `APPT_{m,n}`
  on the two-spike family iff every `W ∈ W_{m,n}` satisfies `2 √((μ_1^-(W))^2 + (μ_2^-(W))^2) ≤ Tr(W)`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds

section TwoSpikeDefs

/-- Two-spike spectrum vector `(l₁, l₂, b, ..., b)` on `Fin D`. -/
def twoSpikeVec (D : ℕ) (l₁ l₂ b : ℝ) : Fin D → ℝ :=
  fun r => if r.1 = 0 then l₁ else if r.1 = 1 then l₂ else b

/-- Diagonal bipartite matrix with spectrum `(l₁, l₂, b, ..., b)`. -/
noncomputable def twoSpikeMat (m n : ℕ) (l₁ l₂ b : ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.diagonal fun p => (twoSpikeVec (Fintype.card (Fin m × Fin n)) l₁ l₂ b
    (Fintype.equivFin (Fin m × Fin n) p) : ℂ)

lemma twoSpikeMat_isHermitian (m n : ℕ) (l₁ l₂ b : ℝ) :
    (twoSpikeMat m n l₁ l₂ b).IsHermitian := by
  ext p q
  simp only [twoSpikeMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : p = q
  · subst h; simp
  · simp [h, Ne.symm h]

lemma twoSpikeMat_posSemidef {m n : ℕ} {l₁ l₂ b : ℝ} (h1 : 0 ≤ l₁) (h2 : 0 ≤ l₂) (hb : 0 ≤ b) :
    (twoSpikeMat m n l₁ l₂ b).PosSemidef := by
  rw [twoSpikeMat, Matrix.posSemidef_diagonal_iff]
  intro p
  simp only [twoSpikeVec]
  split_ifs <;> exact_mod_cast ‹_›

lemma twoSpikeMat_trace_re {m n : ℕ} (hD : 2 ≤ m * n) (l₁ l₂ b : ℝ) :
    (twoSpikeMat m n l₁ l₂ b).trace.re = l₁ + l₂ + ((m * n - 2 : ℕ) : ℝ) * b := by
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by simp
  rw [twoSpikeMat, Matrix.trace_diagonal, Complex.re_sum]
  have hre : ∀ p : Fin m × Fin n,
      ((twoSpikeVec (Fintype.card (Fin m × Fin n)) l₁ l₂ b
        (Fintype.equivFin (Fin m × Fin n) p) : ℂ)).re =
      twoSpikeVec (Fintype.card (Fin m × Fin n)) l₁ l₂ b
        (Fintype.equivFin (Fin m × Fin n) p) := fun _ => Complex.ofReal_re _
  simp_rw [hre]
  rw [Equiv.sum_comp (Fintype.equivFin (Fin m × Fin n))
    (twoSpikeVec (Fintype.card (Fin m × Fin n)) l₁ l₂ b)]
  have hpos0 : 0 < Fintype.card (Fin m × Fin n) := by omega
  have hpos1 : 1 < Fintype.card (Fin m × Fin n) := by omega
  let r0 : Fin (Fintype.card (Fin m × Fin n)) := ⟨0, hpos0⟩
  let r1 : Fin (Fintype.card (Fin m × Fin n)) := ⟨1, hpos1⟩
  have hne : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r1⟩)]
  have h0 : twoSpikeVec (Fintype.card (Fin m × Fin n)) l₁ l₂ b r0 = l₁ := by simp [twoSpikeVec, r0]
  have h1 : twoSpikeVec (Fintype.card (Fin m × Fin n)) l₁ l₂ b r1 = l₂ := by simp [twoSpikeVec, r1]
  have hrest : ∀ r ∈ (Finset.univ.erase r0).erase r1,
      twoSpikeVec (Fintype.card (Fin m × Fin n)) l₁ l₂ b r = b := by
    intro r hr
    rw [Finset.mem_erase, Finset.mem_erase] at hr
    have hr0 : r.1 ≠ 0 := fun h => hr.2.1 (Fin.ext h)
    have hr1 : r.1 ≠ 1 := fun h => hr.1 (Fin.ext h)
    simp [twoSpikeVec, hr0, hr1]
  rw [h0, h1, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul]
  have hcard_erase : ((Finset.univ.erase r0).erase r1).card = m * n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r1⟩),
      Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, Fintype.card_fin, hcard]
    omega
  rw [hcard_erase]
  ring

private lemma multiset_map_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → γ) :
    Finset.univ.val.map (f ∘ e) = Finset.univ.val.map f := by
  have huniv : Finset.univ.map e.toEmbedding = (Finset.univ : Finset β) := by
    ext b; simp
  rw [← Multiset.map_map]
  have hval : Finset.univ.val.map e = (Finset.univ : Finset β).val := by
    simpa [Finset.map_val] using congrArg Finset.val huniv
  rw [hval]

/-- Two monotone functions on `Fin k` with the same multiset of values are equal. -/
lemma monotone_eq_of_map_eq {k : ℕ} {g₁ g₂ : Fin k → ℝ}
    (hg₁ : Monotone g₁) (hg₂ : Monotone g₂)
    (hm : Finset.univ.val.map g₁ = Finset.univ.val.map g₂) : g₁ = g₂ := by
  have hle : ∀ (f₁ f₂ : Fin k → ℝ), Monotone f₁ → Monotone f₂ →
      Finset.univ.val.map f₁ = Finset.univ.val.map f₂ → ∀ r : Fin k, f₁ r ≤ f₂ r := by
    intro f₁ f₂ hf₁ hf₂ hmap r
    by_contra hlt
    push Not at hlt
    have hcount := congrArg (Multiset.countP (fun x : ℝ => decide (x ≤ f₂ r))) hmap
    rw [Multiset.countP_map, Multiset.countP_map] at hcount
    have hcard_eq : ∀ f : Fin k → ℝ,
        Multiset.countP (fun x : Fin k => decide (f x ≤ f₂ r)) Finset.univ.val =
        (Finset.univ.filter fun x : Fin k => f x ≤ f₂ r).card := by
      intro f
      rw [Multiset.countP_eq_card_filter]
      rfl
    have hge : r.1 + 1 ≤ (Finset.univ.filter fun j : Fin k => f₂ j ≤ f₂ r).card := by
      have hsub : Finset.univ.filter (fun j : Fin k => j.1 ≤ r.1) ⊆
          Finset.univ.filter (fun j : Fin k => f₂ j ≤ f₂ r) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hf₂ (Fin.mk_le_mk.mpr hj)
      have hcard_le : (Finset.univ.filter fun j : Fin k => j.1 ≤ r.1).card = r.1 + 1 := by
        have hbij : (Finset.univ.filter fun j : Fin k => j.1 ≤ r.1).card =
            (Finset.range (r.1 + 1)).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro a ha
            have ha' : a ≤ r.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            exact ⟨⟨a, lt_of_le_of_lt ha' r.2⟩, by simp [Fin.mk_le_mk.mpr ha'], rfl⟩
        rw [hbij, Finset.card_range]
      rw [← hcard_le]
      exact Finset.card_le_card hsub
    have hlt_card : (Finset.univ.filter fun j : Fin k => f₁ j ≤ f₂ r).card ≤ r.1 := by
      have hsub : Finset.univ.filter (fun j : Fin k => f₁ j ≤ f₂ r) ⊆
          Finset.univ.filter (fun j : Fin k => j.1 < r.1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hnot
        have : f₁ r ≤ f₁ j := hf₁ (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hnot))
        linarith
      have hcard_lt : (Finset.univ.filter fun j : Fin k => j.1 < r.1).card = r.1 := by
        have hbij : (Finset.univ.filter fun j : Fin k => j.1 < r.1).card =
            (Finset.range r.1).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro a ha
            have ha' : a < r.1 := Finset.mem_range.mp ha
            exact ⟨⟨a, lt_trans ha' r.2⟩, by simp [Fin.mk_lt_mk.mpr ha'], rfl⟩
        rw [hbij, Finset.card_range]
      rw [← hcard_lt]
      exact Finset.card_le_card hsub
    have heq_card : (Finset.univ.filter fun j : Fin k => f₁ j ≤ f₂ r).card =
        (Finset.univ.filter fun j : Fin k => f₂ j ≤ f₂ r).card := by
      rw [← hcard_eq f₁, ← hcard_eq f₂]
      simpa only [Multiset.countP_eq_card_filter] using hcount
    omega
  ext r
  exact le_antisymm (hle g₁ g₂ hg₁ hg₂ hm r) (hle g₂ g₁ hg₂ hg₁ hm.symm r)

lemma charpoly_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U D : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (U * D * Uᴴ).charpoly = D.charpoly := by
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.charpoly_mul_comm (U * D) Uᴴ, ← Matrix.mul_assoc, hUl, Matrix.one_mul]

/-- If `A = U * diagonal d * Uᴴ` with `U` unitary and `d` real, then `eigAsc hA` is the sorted
    tuple of `d`. -/
lemma eigAsc_eq_sort_of_unitary_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℂ} (hA : A.IsHermitian) (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (d : ι → ℝ) (hspec : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    eigAsc hA = (d ∘ (Fintype.equivFin ι).symm) ∘ Tuple.sort (d ∘ (Fintype.equivFin ι).symm) := by
  have hcp1 : A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (d i : ℂ)) := by
    rw [hspec, charpoly_unitary_conj hU, Matrix.charpoly_diagonal]
  have hcp2 : A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (hA.eigenvalues i : ℂ)) := by
    obtain ⟨V, hV_mem, hV_spec⟩ : ∃ V : Matrix ι ι ℂ, V ∈ Matrix.unitaryGroup ι ℂ ∧
        A = V * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Vᴴ :=
      ⟨(hA.eigenvectorUnitary : Matrix ι ι ℂ), hA.eigenvectorUnitary.2, by
        simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem⟩
    conv_lhs => rw [hV_spec]
    rw [charpoly_unitary_conj hV_mem, Matrix.charpoly_diagonal]
  have hroots := congrArg Polynomial.roots (hcp2.symm.trans hcp1)
  have hroots_prod : ∀ f : ι → ℂ,
      (∏ i : ι, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
    intro f
    have haux : ∀ s : Finset ι,
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).roots = s.val.map f := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Polynomial.roots_mul, Polynomial.roots_X_sub_C, ih,
          Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.singleton_add]
        exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)
    exact haux Finset.univ
  rw [hroots_prod, hroots_prod] at hroots
  let e := Fintype.equivFin ι
  let g : Fin (Fintype.card ι) → ℝ := (d ∘ e.symm) ∘ Tuple.sort (d ∘ e.symm)
  have hmap1 : Finset.univ.val.map (fun r => (eigAsc hA r : ℂ)) =
      Finset.univ.val.map (fun i => (hA.eigenvalues i : ℂ)) :=
    multiset_map_equiv ((Tuple.sort (hA.eigenvalues ∘ e.symm)).trans e.symm)
      (fun i => (hA.eigenvalues i : ℂ))
  have hmap2 : Finset.univ.val.map (fun r => (g r : ℂ)) =
      Finset.univ.val.map (fun i => (d i : ℂ)) :=
    multiset_map_equiv ((Tuple.sort (d ∘ e.symm)).trans e.symm) (fun i => (d i : ℂ))
  have hmultiset : Finset.univ.val.map (eigAsc hA) = Finset.univ.val.map g := by
    have hroots' : Finset.univ.val.map (fun r => (eigAsc hA r : ℂ)) =
        Finset.univ.val.map (fun r => (g r : ℂ)) := by rw [hmap1, hmap2, hroots]
    have hre := congrArg (Multiset.map Complex.re) hroots'
    simpa [Multiset.map_map, Function.comp_def] using hre
  exact monotone_eq_of_map_eq (eigAsc_monotone hA) (Tuple.monotone_sort _) hmultiset

/-- For a diagonal Hermitian matrix with antitone entries `f : Fin (card ι) → ℝ`,
    `eigDesc` equals `f`. -/
lemma eigDesc_diagonal_of_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Fin (Fintype.card ι) → ℝ) (hf : Antitone f) :
    eigDesc (A := Matrix.diagonal fun p : ι => (f (Fintype.equivFin ι p) : ℂ))
      (by
        ext p q
        simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : p = q
        · subst h; simp
        · simp [h, Ne.symm h]) = f := by
  let D : Matrix ι ι ℂ := Matrix.diagonal fun p => (f (Fintype.equivFin ι p) : ℂ)
  have hD : D.IsHermitian := by
    ext p q
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : p = q
    · subst h; simp
    · simp [h, Ne.symm h]
  have h1 := eigAsc_eq_sort_of_unitary_diag hD (Submonoid.one_mem _)
    (fun p => f (Fintype.equivFin ι p)) (by simp [D])
  have hcomp : ((fun p => f (Fintype.equivFin ι p)) ∘ (Fintype.equivFin ι).symm) = f := by
    ext r; simp
  rw [hcomp] at h1
  have hsort_rev : f ∘ Fin.rev = f ∘ Tuple.sort f := by
    refine monotone_eq_of_map_eq (fun _ _ hij => hf (Fin.rev_le_rev.mpr hij))
      (Tuple.monotone_sort f) ?_
    have ha : Finset.univ.val.map (f ∘ Fin.rev) = Finset.univ.val.map f :=
      multiset_map_equiv Fin.revPerm f
    have hb : Finset.univ.val.map (f ∘ Tuple.sort f) = Finset.univ.val.map f :=
      multiset_map_equiv (Tuple.sort f) f
    rw [ha, hb]
  ext r
  change eigAsc hD r.rev = f r
  rw [h1, ← hsort_rev]
  simp

/-- Pairing a two-spike matrix `twoSpikeMat m n l₁ l₂ b` with any Hermitian matrix `W` via
    descending-ascending eigenvalues simplifies to `b Tr(W) + (l₁ - b) μ₁(W) + (l₂ - b) μ₂(W)`. -/
lemma twoSpike_spectral_pairing {m n : ℕ} (hD : 2 ≤ m * n)
    {l₁ l₂ b : ℝ} (h12 : l₂ ≤ l₁) (h2b : b ≤ l₂)
    {W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hW : W.IsHermitian) :
    ∑ r : Fin (Fintype.card (Fin m × Fin n)),
      eigDesc (twoSpikeMat_isHermitian m n l₁ l₂ b) r * eigAsc hW r =
    b * W.trace.re +
      (l₁ - b) * eigAsc hW ⟨0, by simp only [Fintype.card_prod, Fintype.card_fin]; omega⟩ +
      (l₂ - b) * eigAsc hW ⟨1, by simp only [Fintype.card_prod, Fintype.card_fin]; omega⟩ := by
  have hanti : Antitone (twoSpikeVec (Fintype.card (Fin m × Fin n)) l₁ l₂ b) := by
    intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    simp only [twoSpikeVec]
    split_ifs <;> first | linarith | omega
  have heig : eigDesc (twoSpikeMat_isHermitian m n l₁ l₂ b) =
      twoSpikeVec (Fintype.card (Fin m × Fin n)) l₁ l₂ b :=
    eigDesc_diagonal_of_antitone _ hanti
  rw [heig]
  have hpos0 : 0 < Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  have hpos1 : 1 < Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  let r0 : Fin (Fintype.card (Fin m × Fin n)) := ⟨0, hpos0⟩
  let r1 : Fin (Fintype.card (Fin m × Fin n)) := ⟨1, hpos1⟩
  have hne : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
  have hdecomp : ∀ r : Fin (Fintype.card (Fin m × Fin n)),
      twoSpikeVec (Fintype.card (Fin m × Fin n)) l₁ l₂ b r * eigAsc hW r =
      b * eigAsc hW r + (if r = r0 then (l₁ - b) * eigAsc hW r0 else 0) +
        (if r = r1 then (l₂ - b) * eigAsc hW r1 else 0) := by
    intro r
    by_cases h0 : r = r0
    · subst h0; simp [twoSpikeVec, r0, hne]; ring
    · by_cases h1 : r = r1
      · subst h1; simp [twoSpikeVec, r1, Ne.symm hne]; ring
      · have hr0 : r.1 ≠ 0 := fun h => h0 (Fin.ext h)
        have hr1 : r.1 ≠ 1 := fun h => h1 (Fin.ext h)
        simp [twoSpikeVec, hr0, hr1, h0, h1]
  simp only [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [sum_eigAsc_eq_sum_eigenvalues, ← trace_re_eq_sum_eigenvalues]

end TwoSpikeDefs

section HildebrandPureStatePT

/-- Schmidt-canonical vector `|ψ_s⟩ = ∑_{i<m} s_i |i, i⟩` on `Fin m × Fin n`. -/
def schmidtVec {m n : ℕ} (s : Fin m → ℝ) : Fin m × Fin n → ℂ :=
  fun p => if p.1.1 = p.2.1 then (s p.1 : ℂ) else 0

/-- Exact eigenvalue function of `(ketbra (schmidtVec s))^Γ` indexed by `Fin m × Fin n`:
    - `(i, i) ↦ s_i^2`
    - `(i, j)` with `i < j < m ↦ + s_i s_j`
    - `(i, j)` with `j < i < m ↦ - s_i s_j`
    - `(i, a)` with `a ≥ m ↦ 0`. -/
def pureStatePTEigVal {m n : ℕ} (s : Fin m → ℝ) (p : Fin m × Fin n) : ℝ :=
  if h : p.2.1 < m then
    if p.1.1 = p.2.1 then s p.1 ^ 2
    else if p.1.1 < p.2.1 then s p.1 * s ⟨p.2.1, h⟩
    else -(s p.1 * s ⟨p.2.1, h⟩)
  else 0

/-- Explicit unitary matrix diagonalizing `(ketbra (schmidtVec s))^Γ` into `pureStatePTEigVal s`. -/
noncomputable def pureStatePTUnitary (m n : ℕ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  Matrix.of fun p q =>
    if q.2.1 < m then
      if q.1.1 = q.2.1 then
        if p = q then 1 else 0
      else if q.1.1 < q.2.1 then
        if p = q ∨ (p.1.1 = q.2.1 ∧ p.2.1 = q.1.1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
      else
        if p = q then ((1 / Real.sqrt 2 : ℝ) : ℂ)
        else if p.1.1 = q.2.1 ∧ p.2.1 = q.1.1 then -((1 / Real.sqrt 2 : ℝ) : ℂ)
        else 0
    else if p = q then 1 else 0

private lemma pureStatePTUnitary_isHermitian (m n : ℕ) (hmn : m ≤ n) :
    (pureStatePTUnitary m n)ᴴ * pureStatePTUnitary m n = 1 := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  have hsqrt2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    exact_mod_cast this
  have hstar_s2 : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  by_cases hq₁ : q₁.2.1 < m
  · by_cases heq₁ : q₁.1.1 = q₁.2.1
    · rw [Finset.sum_eq_single q₁]
      · simp only [pureStatePTUnitary, Matrix.of_apply, hq₁, heq₁, ↓reduceIte, star_one, one_mul]
        by_cases hq₂ : q₂.2.1 < m
        · by_cases heq₂ : q₂.1.1 = q₂.2.1
          · simp only [hq₂, heq₂, ↓reduceIte]
          · have hne : q₁ ≠ q₂ := fun h => heq₂ (h ▸ heq₁)
            have hns : ¬(q₁.2.1 = q₂.2.1 ∧ q₁.2.1 = q₂.1.1) := fun h => heq₂ (by omega)
            simp [hq₂, heq₂, hne, hns]
        · have hne : q₁ ≠ q₂ := fun h => hq₂ (h ▸ hq₁)
          simp [hq₂, hne]
      · intro p _ hp
        simp [pureStatePTUnitary, hq₁, heq₁, hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · let q₁' : Fin m × Fin n := (⟨q₁.2.1, hq₁⟩, ⟨q₁.1.1, lt_of_lt_of_le q₁.1.2 hmn⟩)
      have hne_swap : q₁ ≠ q₁' := fun h => heq₁ (congrArg (fun p : Fin m × Fin n => p.1.1) h)
      have hsupp : ∀ p : Fin m × Fin n, p ≠ q₁ → p ≠ q₁' →
          star (pureStatePTUnitary m n p q₁) * pureStatePTUnitary m n p q₂ = 0 := by
        intro p hp1 hp2
        have hns : ¬(p.1.1 = q₁.2.1 ∧ p.2.1 = q₁.1.1) := fun h =>
          hp2 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
        simp [pureStatePTUnitary, hq₁, heq₁, hp1, hns]
      rw [← Finset.sum_subset (s₁ := {q₁, q₁'}) (Finset.subset_univ _)
        (fun p _ hp => hsupp p (fun h => hp (by simp [h])) (fun h => hp (by simp [h])))]
      rw [Finset.sum_pair hne_swap]
      by_cases hq₂_eq : q₂ = q₁
      · rw [hq₂_eq]
        simp only [↓reduceIte, pureStatePTUnitary, Matrix.of_apply, hq₁, heq₁, q₁',
          hne_swap.symm, and_self, or_true, true_or]
        by_cases hlt : q₁.1.1 < q₁.2.1
        · simp only [hlt, ↓reduceIte, hstar_s2, hsqrt2]
          norm_num
        · simp only [hlt, ↓reduceIte, star_neg, hstar_s2, neg_mul, mul_neg, neg_neg, hsqrt2]
          norm_num
      · by_cases hq₂_swap : q₂ = q₁'
        · have hq₁'_lt_m : q₁'.2.1 < m := q₁.1.2
          have hq₁'_ne : q₁'.1.1 ≠ q₁'.2.1 := Ne.symm heq₁
          rw [hq₂_swap]
          simp only [hne_swap, ↓reduceIte, pureStatePTUnitary, Matrix.of_apply, hq₁, heq₁,
            hq₁'_lt_m, hq₁'_ne, hne_swap.symm, q₁', and_self, or_true, true_or]
          by_cases hlt : q₁.1.1 < q₁.2.1
          · have hnot : ¬(q₁.2.1 < q₁.1.1) := by omega
            simp only [hlt, hnot, ↓reduceIte, hstar_s2, mul_neg, hsqrt2]; ring
          · have hgt : q₁.2.1 < q₁.1.1 := by omega
            simp only [hlt, hgt, ↓reduceIte, star_neg, hstar_s2, neg_mul, hsqrt2]; ring
        · have h1 : pureStatePTUnitary m n q₁ q₂ = 0 := by
            have hne1 : q₁ ≠ q₂ := Ne.symm hq₂_eq
            have hns1 : ¬(q₁.1.1 = q₂.2.1 ∧ q₁.2.1 = q₂.1.1) := fun h =>
              hq₂_swap (Prod.ext (Fin.ext h.2.symm) (Fin.ext h.1.symm))
            simp only [pureStatePTUnitary, Matrix.of_apply]
            split_ifs <;> simp_all
          have h2 : pureStatePTUnitary m n q₁' q₂ = 0 := by
            have hne2 : q₁' ≠ q₂ := Ne.symm hq₂_swap
            have hns2 : ¬(q₁'.1.1 = q₂.2.1 ∧ q₁'.2.1 = q₂.1.1) := fun h =>
              hq₂_eq (Prod.ext (Fin.ext h.2.symm) (Fin.ext h.1.symm))
            simp only [pureStatePTUnitary, Matrix.of_apply]
            split_ifs <;> simp_all
          simp [h1, h2, Ne.symm hq₂_eq]
  · rw [Finset.sum_eq_single q₁]
    · simp only [pureStatePTUnitary, Matrix.of_apply, hq₁, ↓reduceIte, star_one, one_mul]
      by_cases hq₂ : q₂.2.1 < m
      · have hne : q₁ ≠ q₂ := fun h => hq₁ (h ▸ hq₂)
        have hns : ¬(q₁.1.1 = q₂.2.1 ∧ q₁.2.1 = q₂.1.1) := fun h => by
          have : q₁.2.1 < m := h.2 ▸ q₂.1.2
          exact hq₁ this
        simp [hq₂, hne, hns]
      · simp [hq₂]
    · intro p _ hp
      simp [pureStatePTUnitary, hq₁, hp]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma pureStatePTUnitary_mem_unitaryGroup (m n : ℕ) (hmn : m ≤ n) :
    pureStatePTUnitary m n ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  exact pureStatePTUnitary_isHermitian m n hmn

/-- **Hildebrand's Pure-State Partial-Transpose Diagonalization:**
    `(ketbra (schmidtVec s))^Γ = U * diagonal (pureStatePTEigVal s) * Uᴴ`. -/
lemma pureStatePT_diagonalization {m n : ℕ} (hmn : m ≤ n) (s : Fin m → ℝ) :
    partialTranspose (ketbra (schmidtVec s)) =
      pureStatePTUnitary m n *
        Matrix.diagonal (fun p => (pureStatePTEigVal s p : ℂ)) *
        (pureStatePTUnitary m n)ᴴ := by
  have hU_mem := pureStatePTUnitary_mem_unitaryGroup m n hmn
  have hUU : pureStatePTUnitary m n * (pureStatePTUnitary m n)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hU_mem
  suffices hmul : partialTranspose (ketbra (schmidtVec s)) * pureStatePTUnitary m n =
      pureStatePTUnitary m n * Matrix.diagonal (fun p => (pureStatePTEigVal s p : ℂ)) by
    calc partialTranspose (ketbra (schmidtVec s))
        = partialTranspose (ketbra (schmidtVec s)) *
            (pureStatePTUnitary m n * (pureStatePTUnitary m n)ᴴ) := by rw [hUU, Matrix.mul_one]
      _ = (partialTranspose (ketbra (schmidtVec s)) * pureStatePTUnitary m n) *
            (pureStatePTUnitary m n)ᴴ := by rw [Matrix.mul_assoc]
      _ = pureStatePTUnitary m n * Matrix.diagonal (fun p => (pureStatePTEigVal s p : ℂ)) *
            (pureStatePTUnitary m n)ᴴ := by rw [hmul]
  ext ⟨i, a⟩ ⟨q1, q2⟩
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hW_entry : ∀ p r : Fin m × Fin n,
      partialTranspose (ketbra (schmidtVec s)) p r =
      if p.1.1 = r.2.1 ∧ r.1.1 = p.2.1 then (s p.1 : ℂ) * (s r.1 : ℂ) else 0 := by
    intro ⟨p1, p2⟩ ⟨r1, r2⟩
    simp only [partialTranspose, ketbra, vecOuter, schmidtVec, Matrix.of_apply]
    by_cases h1 : p1.1 = r2.1 <;> by_cases h2 : r1.1 = p2.1 <;> simp [h1, h2]
  simp_rw [hW_entry]
  by_cases ha : a.1 < m
  · let r0 : Fin m × Fin n := (⟨a.1, ha⟩, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
    rw [Finset.sum_eq_single r0]
    · simp only [r0, ↓reduceIte, pureStatePTUnitary, pureStatePTEigVal, Matrix.of_apply]
      by_cases hq : q2.1 < m
      · simp only [hq, ↓reduceDIte, ↓reduceIte]
        by_cases hq_eq : q1.1 = q2.1
        · simp only [hq_eq, ↓reduceIte]
          by_cases h1 : r0 = (q1, q2)
          · have h1a : a.1 = q1.1 := by simpa [r0] using congrArg (fun p : Fin m × Fin n => p.1.1) h1
            have h1b : i.1 = q2.1 := by simpa [r0] using congrArg (fun p : Fin m × Fin n => p.2.1) h1
            have h2 : (i, a) = (q1, q2) :=
              Prod.ext (Fin.ext (by change i.1 = q1.1; omega)) (Fin.ext (by change a.1 = q2.1; omega))
            have hia : i = ⟨a.1, ha⟩ := Fin.ext (by change i.1 = a.1; omega)
            have hiq : i = q1 := Fin.ext (by omega)
            have haq : a = q2 := congrArg Prod.snd h2
            have hq21 : (⟨q2.1, hq⟩ : Fin m) = q1 := Fin.ext hq_eq.symm
            simp only [r0] at h1
            simp [h1, hq_eq, ← hia, hiq, haq, hq21]
            ring
          · have h2 : (i, a) ≠ (q1, q2) := fun h => by
              have h1a : i.1 = q1.1 := congrArg (fun p : Fin m × Fin n => p.1.1) h
              have h1b : a.1 = q2.1 := congrArg (fun p : Fin m × Fin n => p.2.1) h
              exact h1 (Prod.ext (Fin.ext (by change a.1 = q1.1; omega)) (Fin.ext (by change i.1 = q2.1; omega)))
            simp only [r0] at h1
            simp [h1, h2, hq_eq]
        · by_cases hq_lt : q1.1 < q2.1
          · simp only [hq_lt, ↓reduceIte]
            by_cases hmatch : (i, a) = (q1, q2) ∨ (i.1 = q2.1 ∧ a.1 = q1.1)
            · have hmatch' : (⟨a.1, ha⟩, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) = (q1, q2) ∨
                  (a.1 = q2.1 ∧ i.1 = q1.1) := by
                rcases hmatch with h | ⟨hi, ha'⟩
                · have h1a : i.1 = q1.1 := congrArg (fun p : Fin m × Fin n => p.1.1) h
                  have h1b : a.1 = q2.1 := congrArg (fun p : Fin m × Fin n => p.2.1) h
                  exact Or.inr ⟨h1b, h1a⟩
                · exact Or.inl (Prod.ext (Fin.ext ha') (Fin.ext hi))
              have hprod : (s i : ℂ) * (s ⟨a.1, ha⟩ : ℂ) = (s q1 : ℂ) * (s ⟨q2.1, hq⟩ : ℂ) := by
                rcases hmatch with h | ⟨hi, ha'⟩
                · have h1a : i = q1 := congrArg Prod.fst h
                  have h1b : (⟨a.1, ha⟩ : Fin m) = ⟨q2.1, hq⟩ := Fin.ext (congrArg (fun p : Fin m × Fin n => p.2.1) h)
                  rw [h1a, h1b]
                · have h1 : i = ⟨q2.1, hq⟩ := Fin.ext hi
                  have h2 : (⟨a.1, ha⟩ : Fin m) = q1 := Fin.ext ha'
                  rw [h1, h2, mul_comm]
              simp only [hq_eq, hq_lt, ↓reduceIte, Prod.mk.injEq] at hmatch hmatch' ⊢
              simp [hmatch', hmatch, hprod]
              ring
            · have hmatch' : ¬((⟨a.1, ha⟩, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) = (q1, q2) ∨
                  (a.1 = q2.1 ∧ i.1 = q1.1)) := by
                rintro (h | ⟨ha', hi⟩)
                · have h1a : a.1 = q1.1 := by simpa using congrArg (fun p : Fin m × Fin n => p.1.1) h
                  have h1b : i.1 = q2.1 := by simpa using congrArg (fun p : Fin m × Fin n => p.2.1) h
                  exact hmatch (Or.inr ⟨h1b, h1a⟩)
                · exact hmatch (Or.inl (Prod.ext (Fin.ext hi) (Fin.ext ha')))
              simp only [hq_eq, hq_lt, ↓reduceIte, Prod.mk.injEq] at hmatch hmatch' ⊢
              simp [hmatch', hmatch]
          · simp only [hq_lt, ↓reduceIte]
            have hq21_ne : (⟨q2.1, hq⟩ : Fin m) ≠ q1 := fun h => hq_eq (congrArg Fin.val h).symm
            by_cases h1 : (i, a) = (q1, q2)
            · have h1a : i = q1 := congrArg Prod.fst h1
              have h1b : a = q2 := congrArg Prod.snd h1
              have hswap : a.1 = q2.1 ∧ i.1 = q1.1 := ⟨congrArg Fin.val h1b, congrArg Fin.val h1a⟩
              simp only [hq_eq, hq_lt, ↓reduceIte, Prod.mk.injEq]
              simp [h1a, h1b, hq21_ne]
              ring
            · by_cases h2 : i.1 = q2.1 ∧ a.1 = q1.1
              · have h1' : (⟨a.1, ha⟩, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) = (q1, q2) :=
                  Prod.ext (Fin.ext h2.2) (Fin.ext h2.1)
                have hi : i = ⟨q2.1, hq⟩ := Fin.ext h2.1
                have ha' : (⟨a.1, ha⟩ : Fin m) = q1 := Fin.ext h2.2
                simp only [hq_eq, hq_lt, ↓reduceIte, Prod.mk.injEq] at h1 h1' ⊢
                simp [h1', h2, hi, ha', hq21_ne]
                ring
              · have h1' : (⟨a.1, ha⟩, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) ≠ (q1, q2) := fun h => by
                  have h1a : a.1 = q1.1 := by simpa using congrArg (fun p : Fin m × Fin n => p.1.1) h
                  have h1b : i.1 = q2.1 := by simpa using congrArg (fun p : Fin m × Fin n => p.2.1) h
                  exact h2 ⟨h1b, h1a⟩
                have h2' : ¬(a.1 = q2.1 ∧ i.1 = q1.1) := fun h =>
                  h1 (Prod.ext (Fin.ext h.2) (Fin.ext h.1))
                simp only [hq_eq, ↓reduceIte, Prod.mk.injEq] at h1 h1' ⊢
                simp [h2', h1, h2]
                intro ha1 hi1; exact absurd (Prod.ext ha1 hi1) h1'
      · simp only [hq, ↓reduceDIte, ↓reduceIte]
        have hne : (⟨a.1, ha⟩, ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) ≠ (q1, q2) := fun h => by
          have : q2.1 = i.1 := (congrArg (fun p : Fin m × Fin n => p.2.1) h).symm
          exact hq (this ▸ i.2)
        simp only [hne, ↓reduceIte]; simp
    · intro r _ hr
      have hnot : ¬(i.1 = r.2.1 ∧ r.1.1 = a.1) := fun h =>
        hr (Prod.ext (Fin.ext h.2) (Fin.ext h.1.symm))
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hL : (∑ r : Fin m × Fin n,
        (if i.1 = r.2.1 ∧ r.1.1 = a.1 then (s i : ℂ) * (s r.1 : ℂ) else 0) *
          pureStatePTUnitary m n r (q1, q2)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : r.1.1 ≠ a.1 := fun h => ha (h ▸ r.1.2)
      simp [hne]
    rw [hL]
    by_cases hq : q2.1 < m
    · have hne : (i, a) ≠ (q1, q2) := fun h => ha (congrArg (fun p : Fin m × Fin n => p.2.1) h ▸ hq)
      have hns : ¬(i.1 = q2.1 ∧ a.1 = q1.1) := fun h => ha (h.2 ▸ q1.2)
      simp [pureStatePTUnitary, hq, hne, hns]
    · simp [pureStatePTEigVal, hq]

/-- For `3 ≤ m ≤ n` and antitone `s ≥ 0`, the two smallest eigenvalues of `(ketbra (schmidtVec s))^Γ`
    are `-s 0 * s 1` and `-s 0 * s 2`. -/
lemma pureStatePT_eigAsc_zero_one {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (s : Fin m → ℝ) (hs_anti : Antitone s) (hs0 : ∀ i, 0 ≤ s i) :
    let W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := partialTranspose (ketbra (schmidtVec s))
    let hW : W.IsHermitian := partialTranspose_isHermitian (ketbra_isHermitian _)
    eigAsc hW ⟨0, by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith⟩ =
      -(s ⟨0, by omega⟩ * s ⟨1, by omega⟩) ∧
    eigAsc hW ⟨1, by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith⟩ =
      -(s ⟨0, by omega⟩ * s ⟨2, by omega⟩) := by
  intro W hW
  have hdiag := pureStatePT_diagonalization hmn s
  have hsort := eigAsc_eq_sort_of_unitary_diag hW (pureStatePTUnitary_mem_unitaryGroup m n hmn)
    (pureStatePTEigVal s) hdiag
  let e := Fintype.equivFin (Fin m × Fin n)
  let σ := Tuple.sort (pureStatePTEigVal s ∘ e.symm)
  let π : Fin (Fintype.card (Fin m × Fin n)) ≃ Fin m × Fin n := σ.trans e.symm
  have hval : ∀ r, eigAsc hW r = pureStatePTEigVal s (π r) := fun r => by
    rw [hsort]; rfl
  have hpos0 : 0 < Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  have hpos1 : 1 < Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  let p01 : Fin m × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let p02 : Fin m × Fin n := (⟨2, by omega⟩, ⟨0, by omega⟩)
  have hp01_val : pureStatePTEigVal s p01 = -(s ⟨0, by omega⟩ * s ⟨1, by omega⟩) := by
    simp only [pureStatePTEigVal, p01]
    have h0m : (0 : ℕ) < m := by omega
    simp [h0m, mul_comm]
  have hp02_val : pureStatePTEigVal s p02 = -(s ⟨0, by omega⟩ * s ⟨2, by omega⟩) := by
    simp only [pureStatePTEigVal, p02]
    have h0m : (0 : ℕ) < m := by omega
    simp [h0m, mul_comm]
  have hall_ge_01 : ∀ p : Fin m × Fin n, -(s ⟨0, by omega⟩ * s ⟨1, by omega⟩) ≤ pureStatePTEigVal s p := by
    intro ⟨i, a⟩
    simp only [pureStatePTEigVal]
    split_ifs with ha heq hlt
    · nlinarith [hs0 ⟨0, by omega⟩, hs0 ⟨1, by omega⟩, sq_nonneg (s i)]
    · nlinarith [hs0 ⟨0, by omega⟩, hs0 ⟨1, by omega⟩, hs0 i, hs0 ⟨a.1, ha⟩]
    · have h1 : s ⟨a.1, ha⟩ ≤ s ⟨0, by omega⟩ := hs_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have h2 : s i ≤ s ⟨1, by omega⟩ := hs_anti (Fin.mk_le_mk.mpr (by omega))
      nlinarith [hs0 i, hs0 ⟨a.1, ha⟩, hs0 ⟨0, by omega⟩, hs0 ⟨1, by omega⟩]
    · nlinarith [hs0 ⟨0, by omega⟩, hs0 ⟨1, by omega⟩]
  have hother_ge_02 : ∀ p : Fin m × Fin n, p ≠ p01 →
      -(s ⟨0, by omega⟩ * s ⟨2, by omega⟩) ≤ pureStatePTEigVal s p := by
    intro ⟨i, a⟩ hne
    simp only [pureStatePTEigVal]
    split_ifs with ha heq hlt
    · nlinarith [hs0 ⟨0, by omega⟩, hs0 ⟨2, by omega⟩, sq_nonneg (s i)]
    · nlinarith [hs0 ⟨0, by omega⟩, hs0 ⟨2, by omega⟩, hs0 i, hs0 ⟨a.1, ha⟩]
    · have hi2 : 2 ≤ i.1 := by
        by_contra hlt2
        have ha0 : a.1 = 0 := by omega
        have hi1 : i.1 = 1 := by omega
        exact hne (Prod.ext (Fin.ext hi1) (Fin.ext ha0))
      have h1 : s ⟨a.1, ha⟩ ≤ s ⟨0, by omega⟩ := hs_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have h2 : s i ≤ s ⟨2, by omega⟩ := hs_anti (Fin.mk_le_mk.mpr hi2)
      nlinarith [hs0 i, hs0 ⟨a.1, ha⟩, hs0 ⟨0, by omega⟩, hs0 ⟨2, by omega⟩]
    · nlinarith [hs0 ⟨0, by omega⟩, hs0 ⟨2, by omega⟩]
  constructor
  · apply le_antisymm
    · calc eigAsc hW ⟨0, hpos0⟩
          ≤ eigAsc hW (π.symm p01) := eigAsc_monotone hW (Fin.mk_le_mk.mpr (Nat.zero_le _))
        _ = pureStatePTEigVal s p01 := by rw [hval, Equiv.apply_symm_apply]
        _ = -(s ⟨0, by omega⟩ * s ⟨1, by omega⟩) := hp01_val
    · rw [hval]; exact hall_ge_01 (π ⟨0, hpos0⟩)
  · apply le_antisymm
    · have hp_ne : p01 ≠ p02 := by intro h; have := congrArg (fun p => p.1.1) h; simp [p01, p02] at this
      by_cases h1 : (1 : ℕ) ≤ (π.symm p02).1
      · calc eigAsc hW ⟨1, hpos1⟩
            ≤ eigAsc hW (π.symm p02) := eigAsc_monotone hW (Fin.mk_le_mk.mpr h1)
          _ = pureStatePTEigVal s p02 := by rw [hval, Equiv.apply_symm_apply]
          _ = -(s ⟨0, by omega⟩ * s ⟨2, by omega⟩) := hp02_val
      · have h0 : π.symm p02 = ⟨0, hpos0⟩ := Fin.ext (by simp only; omega)
        have h1' : (1 : ℕ) ≤ (π.symm p01).1 := by
          by_contra hlt
          have h0' : π.symm p01 = ⟨0, hpos0⟩ := Fin.ext (by simp only; omega)
          exact hp_ne (π.symm.injective (h0'.trans h0.symm))
        calc eigAsc hW ⟨1, hpos1⟩
            ≤ eigAsc hW (π.symm p01) := eigAsc_monotone hW (Fin.mk_le_mk.mpr h1')
          _ = pureStatePTEigVal s p01 := by rw [hval, Equiv.apply_symm_apply]
          _ = -(s ⟨0, by omega⟩ * s ⟨1, by omega⟩) := hp01_val
          _ ≤ -(s ⟨0, by omega⟩ * s ⟨2, by omega⟩) := by
              have h12 : s ⟨2, by omega⟩ ≤ s ⟨1, by omega⟩ := hs_anti (Fin.mk_le_mk.mpr (by omega))
              nlinarith [hs0 ⟨0, by omega⟩]
    · by_cases heq : π ⟨1, hpos1⟩ = p01
      · have hne0 : π ⟨0, hpos0⟩ ≠ p01 := fun h => by
          have := congrArg Fin.val (π.injective (h.trans heq.symm))
          simp at this
        calc -(s ⟨0, by omega⟩ * s ⟨2, by omega⟩)
            ≤ pureStatePTEigVal s (π ⟨0, hpos0⟩) := hother_ge_02 _ hne0
          _ = eigAsc hW ⟨0, hpos0⟩ := (hval _).symm
          _ ≤ eigAsc hW ⟨1, hpos1⟩ := eigAsc_monotone hW (Fin.mk_le_mk.mpr (by omega))
      · rw [hval]; exact hother_ge_02 _ heq

end HildebrandPureStatePT

section Proposition1

private lemma quad_partialTranspose_eq {m n : ℕ}
    (UA : Matrix (Fin m) (Fin m) ℂ) (UB : Matrix (Fin n) (Fin n) ℂ)
    (U A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (s : Fin m → ℝ) (ψ₁ : Fin m × Fin n → ℂ)
    (hψ₁_eq : ψ₁ = (kronProd UA UB).mulVec (schmidtVec s)) :
    (star ψ₁ ⬝ᵥ (partialTranspose (U * A * Uᴴ)).mulVec ψ₁).re =
    (partialTranspose (ketbra (schmidtVec s)) *
      (((kronProd UA (UB.map (starRingEnd ℂ)))ᴴ * U) * A *
        ((kronProd UA (UB.map (starRingEnd ℂ)))ᴴ * U)ᴴ)).trace.re := by
  rw [← trace_mul_ketbra, hψ₁_eq, ← ketbra_conj_unitary, ← trace_mul_partialTranspose]
  have hpt : partialTranspose (kronProd UA UB * ketbra (schmidtVec s) * (kronProd UA UB)ᴴ) =
      kronProd UA (UB.map (starRingEnd ℂ)) * partialTranspose (ketbra (schmidtVec s)) *
        (kronProd UA (UB.map (starRingEnd ℂ)))ᴴ := by
    have h1 := partialTranspose_conj_kronProd UA UBᵀ (ketbra (schmidtVec s))
    rw [Matrix.transpose_transpose] at h1
    have h2 : UBᵀᴴ = UB.map (starRingEnd ℂ) := by
      ext a b; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have h3 : kronProd UAᴴ UBᵀ = (kronProd UA (UB.map (starRingEnd ℂ)))ᴴ := by
      rw [kronProd_conjTranspose]
      congr 1
      ext a b; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [h2, h3] at h1
    exact h1
  rw [hpt, Matrix.trace_mul_comm (U * A * Uᴴ)]
  apply congrArg Complex.re
  generalize kronProd UA (UB.map (starRingEnd ℂ)) = V
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (V * partialTranspose (ketbra (schmidtVec s)) * Vᴴ * (U * A * Uᴴ)).trace
      = (partialTranspose (ketbra (schmidtVec s)) * (Vᴴ * (U * A * Uᴴ) * V)).trace := by
          rw [Matrix.mul_assoc V, Matrix.mul_assoc V, Matrix.trace_mul_comm V]
          simp only [Matrix.mul_assoc]
    _ = (partialTranspose (ketbra (schmidtVec s)) * (Vᴴ * U * A * (Uᴴ * V))).trace := by
          simp only [Matrix.mul_assoc]

/-- **Proposition 1 (`prop:twospike`), Part 1:**
    For `3 ≤ m ≤ n`, a two-spike density spectrum `(l₁, l₂, b, ..., b)`
    (`l₁ ≥ l₂ ≥ b ≥ 0`, `l₁ + l₂ + (mn - 2) b = 1`) lies in `APPT_{m,n}` if and only if
    `(l₁ - b)^2 + (l₂ - b)^2 ≤ 4 b^2`. -/
theorem prop_twospike_appt_iff {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    {l₁ l₂ b : ℝ} (h12 : l₂ ≤ l₁) (h2b : b ≤ l₂) (hb0 : 0 ≤ b)
    (_hsum : l₁ + l₂ + ((m * n - 2 : ℕ) : ℝ) * b = 1) :
    IsAbsPPT (twoSpikeMat m n l₁ l₂ b) ↔ (l₁ - b) ^ 2 + (l₂ - b) ^ 2 ≤ 4 * b ^ 2 := by
  have hD : 2 ≤ m * n := by nlinarith
  let ρ := twoSpikeMat m n l₁ l₂ b
  have hρ : ρ.IsHermitian := twoSpikeMat_isHermitian m n l₁ l₂ b
  let x₁ : ℝ := l₁ - b
  let x₂ : ℝ := l₂ - b
  have hx₁ : 0 ≤ x₁ := by dsimp [x₁]; linarith
  have hx₂ : 0 ≤ x₂ := by dsimp [x₂]; linarith
  have hx12 : x₂ ≤ x₁ := by dsimp [x₁, x₂]; linarith
  have happt_iff_s : IsAbsPPT ρ ↔
      ∀ (s : Fin m → ℝ), Antitone s → (∀ i, 0 ≤ s i) → (∑ i : Fin m, s i ^ 2 = 1) →
        x₁ * s ⟨0, by omega⟩ * s ⟨1, by omega⟩ + x₂ * s ⟨0, by omega⟩ * s ⟨2, by omega⟩ ≤ b := by
    constructor
    · intro happt s hs_anti hs0 hs_sum
      let W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := partialTranspose (ketbra (schmidtVec s))
      have hW : W.IsHermitian := partialTranspose_isHermitian (ketbra_isHermitian _)
      have htrW : W.trace.re = 1 := by
        have h1 : W.trace = (ketbra (schmidtVec (n := n) s)).trace := by
          have := trace_mul_partialTranspose (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
            (ketbra (schmidtVec (n := n) s))
          simpa [W, partialTranspose_one] using this
        rw [h1, trace_ketbra_re]
        simp only [schmidtVec, Fintype.sum_prod_type]
        rw [← hs_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le i.2 hmn⟩]
        · simp [Real.norm_of_nonneg (hs0 i)]
        · intro a _ ha
          have hne : i.1 ≠ a.1 := fun h => ha (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hU_all : ∀ U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ,
          0 ≤ (W * (U * ρ * Uᴴ)).trace.re := by
        intro U hU
        change 0 ≤ (partialTranspose (ketbra (schmidtVec s)) * (U * ρ * Uᴴ)).trace.re
        rw [← trace_mul_partialTranspose, Matrix.trace_mul_comm, trace_mul_ketbra]
        have hpsd := happt U hU
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (schmidtVec s)
        exact (Complex.le_def.mp h).1
      have hspec := (forall_unitary_trace_nonneg_iff_eigDesc_eigAsc hW hρ).mp hU_all
      rw [twoSpike_spectral_pairing hD h12 h2b hW] at hspec
      obtain ⟨he0, he1⟩ := pureStatePT_eigAsc_zero_one hm hmn s hs_anti hs0
      rw [htrW, he0, he1] at hspec
      dsimp [x₁, x₂] at *
      linarith
    · intro hbound U hU
      have hPT_herm : (partialTranspose (U * ρ * Uᴴ)).IsHermitian := by
        refine partialTranspose_isHermitian ?_
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hPT_herm, fun ψ => ?_⟩
      rw [Complex.le_def]
      refine ⟨?_, by simp [isHermitian_quad_im_zero hPT_herm ψ]⟩
      by_cases hψ0 : ∑ p : Fin m × Fin n, ‖ψ p‖ ^ 2 = 0
      · have hzero : ψ = 0 := by
          ext p
          have hsq : ‖ψ p‖ ^ 2 = 0 :=
            le_antisymm (hψ0 ▸ Finset.single_le_sum (f := fun q => ‖ψ q‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ p)) (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        simp [hzero]
      · have hψpos : 0 < ∑ p : Fin m × Fin n, ‖ψ p‖ ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hψ0)
        let c : ℝ := Real.sqrt (∑ p : Fin m × Fin n, ‖ψ p‖ ^ 2)
        have hcpos : 0 < c := Real.sqrt_pos.mpr hψpos
        let ψ₁ : Fin m × Fin n → ℂ := fun p => ((c⁻¹ : ℝ) : ℂ) * ψ p
        have hψ₁_norm : ∑ p : Fin m × Fin n, ‖ψ₁ p‖ ^ 2 = 1 := by
          have h1 : ∀ p, ‖ψ₁ p‖ ^ 2 = (∑ q, ‖ψ q‖ ^ 2)⁻¹ * ‖ψ p‖ ^ 2 := fun p => by
            simp only [ψ₁, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
              abs_of_pos hcpos, mul_pow, inv_pow, c, Real.sq_sqrt hψpos.le]
          simp_rw [h1, ← Finset.mul_sum]
          exact inv_mul_cancel₀ hψ0
        have hscale : (star ψ ⬝ᵥ (partialTranspose (U * ρ * Uᴴ)).mulVec ψ).re =
            c ^ 2 * (star ψ₁ ⬝ᵥ (partialTranspose (U * ρ * Uᴴ)).mulVec ψ₁).re := by
          have hψ_eq : ψ = fun p => (c : ℂ) * ψ₁ p := by
            ext p; simp only [ψ₁]; rw [← mul_assoc, ← Complex.ofReal_mul,
              mul_inv_cancel₀ hcpos.ne', Complex.ofReal_one, one_mul]
          conv_lhs => rw [hψ_eq]
          have hmul : (star (fun p => (c : ℂ) * ψ₁ p) ⬝ᵥ
              (partialTranspose (U * ρ * Uᴴ)).mulVec (fun p => (c : ℂ) * ψ₁ p)) =
              ((c ^ 2 : ℝ) : ℂ) * (star ψ₁ ⬝ᵥ (partialTranspose (U * ρ * Uᴴ)).mulVec ψ₁) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_mul, Complex.star_def,
              Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_pow]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
          rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hscale]
        refine mul_nonneg (sq_nonneg c) ?_
        obtain ⟨UA, UB, s, hUA, hUB, hs_anti, hs0, hs_sum, hψ₁_eq⟩ := exists_schmidt_decomp hmn ψ₁
        rw [hψ₁_norm] at hs_sum
        have hUB_c : UB.map (starRingEnd ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff]
          ext a b
          have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hUB) a) b
          have hc := congrArg (starRingEnd ℂ) h
          simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.one_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj,
            apply_ite (starRingEnd ℂ), map_one, map_zero] at hc
          simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.map_apply, Matrix.one_apply, Complex.star_def, Complex.conj_conj]
          exact hc
        obtain ⟨Vloc, hVloc, hVloc_eq⟩ : ∃ Vloc : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
            Vloc ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ ∧
            Vloc = kronProd UA (UB.map (starRingEnd ℂ)) :=
          ⟨kronProd UA (UB.map (starRingEnd ℂ)), kronProd_mem_unitaryGroup hUA hUB_c, rfl⟩
        obtain ⟨U', hU', hU'_eq⟩ : ∃ U' : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
            U' ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ ∧ U' = Vlocᴴ * U := by
          have hV' : Vlocᴴ ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
              Matrix.conjTranspose_conjTranspose]
            exact Matrix.mem_unitaryGroup_iff'.mp hVloc
          exact ⟨Vlocᴴ * U, Submonoid.mul_mem _ hV' hU, rfl⟩
        have hquad_eq : (star ψ₁ ⬝ᵥ (partialTranspose (U * ρ * Uᴴ)).mulVec ψ₁).re =
            (partialTranspose (ketbra (schmidtVec s)) * (U' * ρ * U'ᴴ)).trace.re := by
          rw [hU'_eq, hVloc_eq]
          exact quad_partialTranspose_eq UA UB U ρ s ψ₁ hψ₁_eq
        rw [hquad_eq]
        let W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ := partialTranspose (ketbra (schmidtVec s))
        have hW : W.IsHermitian := partialTranspose_isHermitian (ketbra_isHermitian _)
        refine (forall_unitary_trace_nonneg_iff_eigDesc_eigAsc hW hρ).mpr ?_ U' hU'
        rw [twoSpike_spectral_pairing hD h12 h2b hW]
        obtain ⟨he0, he1⟩ := pureStatePT_eigAsc_zero_one hm hmn s hs_anti hs0
        have htrW : W.trace.re = 1 := by
          have h1 : W.trace = (ketbra (schmidtVec (n := n) s)).trace := by
            have := trace_mul_partialTranspose (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
              (ketbra (schmidtVec (n := n) s))
            simpa [W, partialTranspose_one] using this
          rw [h1, trace_ketbra_re]
          simp only [schmidtVec, Fintype.sum_prod_type]
          rw [← hs_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single ⟨i.1, lt_of_lt_of_le i.2 hmn⟩]
          · simp [Real.norm_of_nonneg (hs0 i)]
          · intro a _ ha
            have hne : i.1 ≠ a.1 := fun h => ha (Fin.ext h.symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [htrW, he0, he1]
        have hbnd := hbound s hs_anti hs0 hs_sum
        dsimp [x₁, x₂] at hbnd
        linarith
  rw [happt_iff_s]
  constructor
  · intro hall
    by_cases hx0 : x₁ ^ 2 + x₂ ^ 2 = 0
    · nlinarith [sq_nonneg b]
    · have hxpos : 0 < x₁ ^ 2 + x₂ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hx0)
      let r : ℝ := Real.sqrt (x₁ ^ 2 + x₂ ^ 2)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hxpos
      let s : Fin m → ℝ := fun i =>
        if i.1 = 0 then 1 / Real.sqrt 2
        else if i.1 = 1 then x₁ / (Real.sqrt 2 * r)
        else if i.1 = 2 then x₂ / (Real.sqrt 2 * r)
        else 0
      have hs0 : ∀ i, 0 ≤ s i := fun i => by
        simp only [s]; split_ifs <;> positivity
      have hs_anti : Antitone s := by
        intro i j hij
        have hij' : i.1 ≤ j.1 := hij
        have hx1_le_r : x₁ ≤ r := by
          have h1 : x₁ ^ 2 ≤ r ^ 2 := by rw [Real.sq_sqrt hxpos.le]; nlinarith [sq_nonneg x₂]
          nlinarith [hrpos, hx₁]
        have hx2_le_r : x₂ ≤ r := by linarith
        have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        simp only [s]
        split_ifs with hj0 hi0 hi1 hi2 hj1 hj2
        · exact le_rfl
        · omega
        · omega
        · omega
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · exact le_rfl
        · omega
        · omega
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        · exact div_le_div_of_nonneg_right hx12 (by positivity)
        · exact le_rfl
        · omega
        · positivity
        · positivity
        · positivity
        · exact le_rfl
      have hs_sum : ∑ i : Fin m, s i ^ 2 = 1 := by
        let i0 : Fin m := ⟨0, by omega⟩
        let i1 : Fin m := ⟨1, by omega⟩
        let i2 : Fin m := ⟨2, by omega⟩
        have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
        have h12' : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
        rw [← Finset.sum_subset (s₁ := {i0, i1, i2}) (Finset.subset_univ _)]
        · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12']
          simp only [s, i0, i1, i2, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
            show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hr2 : r ^ 2 = x₁ ^ 2 + x₂ ^ 2 := Real.sq_sqrt hxpos.le
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2), hrpos.ne']
          rw [h2, hr2]; ring
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have h0 : i.1 ≠ 0 := fun h => hi.1 (Fin.ext h)
          have h1 : i.1 ≠ 1 := fun h => hi.2.1 (Fin.ext h)
          have h2 : i.1 ≠ 2 := fun h => hi.2.2 (Fin.ext h)
          simp [s, h0, h1, h2]
      have hle := hall s hs_anti hs0 hs_sum
      simp only [s, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide] at hle
      have hval : x₁ * (1 / Real.sqrt 2) * (x₁ / (Real.sqrt 2 * r)) +
          x₂ * (1 / Real.sqrt 2) * (x₂ / (Real.sqrt 2 * r)) = r / 2 := by
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hr2 : r * r = x₁ ^ 2 + x₂ ^ 2 := Real.mul_self_sqrt hxpos.le
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2), hrpos.ne']
        nlinarith [h2, hr2]
      rw [hval] at hle
      have hr2 : r ^ 2 = x₁ ^ 2 + x₂ ^ 2 := Real.sq_sqrt hxpos.le
      nlinarith [hrpos, hb0, hr2]
  · intro hcirc s _ hs0 hs_sum
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let i2 : Fin m := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
    have h12' : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
    have hsum3 : s i0 ^ 2 + s i1 ^ 2 + s i2 ^ 2 ≤ 1 := by
      rw [← hs_sum]
      calc s i0 ^ 2 + s i1 ^ 2 + s i2 ^ 2
          = ∑ i ∈ ({i0, i1, i2} : Finset (Fin m)), s i ^ 2 := by
              rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12']; ring
        _ ≤ ∑ i : Fin m, s i ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hcs : (x₁ * s i1 + x₂ * s i2) ^ 2 ≤ (x₁ ^ 2 + x₂ ^ 2) * (s i1 ^ 2 + s i2 ^ 2) := by
      nlinarith [sq_nonneg (x₁ * s i2 - x₂ * s i1)]
    have hamgm : s i0 ^ 2 * (s i1 ^ 2 + s i2 ^ 2) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (s i0 ^ 2 - 1 / 2), hsum3, sq_nonneg (s i0)]
    have hsq : (x₁ * s i0 * s i1 + x₂ * s i0 * s i2) ^ 2 ≤ b ^ 2 := by
      calc (x₁ * s i0 * s i1 + x₂ * s i0 * s i2) ^ 2
          = s i0 ^ 2 * (x₁ * s i1 + x₂ * s i2) ^ 2 := by ring
        _ ≤ s i0 ^ 2 * ((x₁ ^ 2 + x₂ ^ 2) * (s i1 ^ 2 + s i2 ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (x₁ ^ 2 + x₂ ^ 2) * (s i0 ^ 2 * (s i1 ^ 2 + s i2 ^ 2)) := by ring
        _ ≤ (x₁ ^ 2 + x₂ ^ 2) * (1 / 4) :=
              mul_le_mul_of_nonneg_left hamgm (by positivity)
        _ ≤ (4 * b ^ 2) * (1 / 4) := by linarith
        _ = b ^ 2 := by ring
    nlinarith [hb0, sq_nonneg (x₁ * s i0 * s i1 + x₂ * s i0 * s i2)]

/-- **Proposition 1 (`prop:twospike`), Part 2 (Dual Circle Equivalence):**
    For `3 ≤ m ≤ n`, every two-spike `APPT_{m,n}` spectrum lies in `AS_{m,n}` if and only if
    every `W ∈ W_{m,n}` satisfies `2 √((μ_1^-(W))^2 + (μ_2^-(W))^2) ≤ Tr(W)`. -/
theorem prop_twospike_as_eq_appt_iff {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    (∀ (l₁ l₂ b : ℝ), l₂ ≤ l₁ → b ≤ l₂ → 0 ≤ b →
      l₁ + l₂ + ((m * n - 2 : ℕ) : ℝ) * b = 1 →
      IsAbsPPT (twoSpikeMat m n l₁ l₂ b) → IsAbsSeparable (twoSpikeMat m n l₁ l₂ b)) ↔
    (∀ (W : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (hW : IsBlockPositive W),
      2 * Real.sqrt (eigNegPart hW.1 ⟨0, by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith⟩ ^ 2 +
        eigNegPart hW.1 ⟨1, by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith⟩ ^ 2) ≤ W.trace.re) := by
  have hD : 2 ≤ m * n := by nlinarith
  have hpos0 : 0 < Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  have hpos1 : 1 < Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith
  constructor
  · intro hall W hW
    set μ₁ := eigAsc hW.1 ⟨0, hpos0⟩
    set μ₂ := eigAsc hW.1 ⟨1, hpos1⟩
    set n₁ := eigNegPart hW.1 ⟨0, hpos0⟩
    set n₂ := eigNegPart hW.1 ⟨1, hpos1⟩
    have hn₁ : 0 ≤ n₁ := eigNegPart_nonneg hW.1 _
    have hn₂ : 0 ≤ n₂ := eigNegPart_nonneg hW.1 _
    have hn12 : n₂ ≤ n₁ := eigNegPart_antitone hW.1 (Fin.mk_le_mk.mpr (by omega))
    have htr0 : 0 ≤ W.trace.re := isBlockPositive_trace_nonneg hW
    have htest : ∀ w₁ w₂ : ℝ, w₂ ≤ w₁ → 0 ≤ w₂ → w₁ ^ 2 + w₂ ^ 2 ≤ 4 →
        -(w₁ * μ₁ + w₂ * μ₂) ≤ W.trace.re := by
      intro w₁ w₂ hw12 hw2 hwcirc
      let denom : ℝ := (m * n : ℕ) + w₁ + w₂
      have hmn_pos : (0 : ℝ) < (m * n : ℕ) := Nat.cast_pos.mpr (by nlinarith)
      have hdenom : 0 < denom := by dsimp [denom]; linarith
      let b : ℝ := 1 / denom
      let l₁ : ℝ := (1 + w₁) / denom
      let l₂ : ℝ := (1 + w₂) / denom
      have hb0 : 0 ≤ b := by positivity
      have h2b : b ≤ l₂ := div_le_div_of_nonneg_right (by linarith) hdenom.le
      have h12 : l₂ ≤ l₁ := div_le_div_of_nonneg_right (by linarith) hdenom.le
      have hsum : l₁ + l₂ + ((m * n - 2 : ℕ) : ℝ) * b = 1 := by
        have hcast : ((m * n - 2 : ℕ) : ℝ) = (m * n : ℕ) - 2 := by
          rw [Nat.cast_sub hD]; norm_num
        dsimp [l₁, l₂, b]
        rw [hcast]
        have hnum : (1 + w₁) / denom + (1 + w₂) / denom + ((m * n : ℕ) - 2) * (1 / denom) =
            denom / denom := by
          dsimp [denom]; ring
        rw [hnum, div_self hdenom.ne']
      have happt : IsAbsPPT (twoSpikeMat m n l₁ l₂ b) := by
        rw [prop_twospike_appt_iff hm hmn h12 h2b hb0 hsum]
        have hx1 : l₁ - b = w₁ / denom := by dsimp [l₁, b]; ring
        have hx2 : l₂ - b = w₂ / denom := by dsimp [l₂, b]; ring
        rw [hx1, hx2, div_pow, div_pow, ← add_div]
        have h4b : 4 * b ^ 2 = 4 / denom ^ 2 := by dsimp [b]; rw [div_pow, one_pow, mul_one_div]
        rw [h4b]
        exact div_le_div_of_nonneg_right hwcirc (sq_nonneg _)
      have hAS := hall l₁ l₂ b h12 h2b hb0 hsum happt
      have hspec := (isAbsSeparable_iff_spectral_duality (twoSpikeMat_isHermitian m n l₁ l₂ b)).mp
        hAS W hW
      rw [twoSpike_spectral_pairing hD h12 h2b hW.1] at hspec
      have hx1 : l₁ - b = w₁ / denom := by dsimp [l₁, b]; ring
      have hx2 : l₂ - b = w₂ / denom := by dsimp [l₂, b]; ring
      rw [hx1, hx2] at hspec
      have hmul : 0 ≤ denom * (b * W.trace.re + w₁ / denom * μ₁ + w₂ / denom * μ₂) :=
        mul_nonneg hdenom.le hspec
      have hsimp : denom * (b * W.trace.re + w₁ / denom * μ₁ + w₂ / denom * μ₂) =
          W.trace.re + w₁ * μ₁ + w₂ * μ₂ := by
        dsimp [b]; field_simp [hdenom.ne']
      linarith
    by_cases hμ₁ : 0 ≤ μ₁
    · have hn1_0 : n₁ = 0 := max_eq_left (by linarith)
      have hn2_0 : n₂ = 0 := le_antisymm (hn1_0 ▸ hn12) hn₂
      rw [hn1_0, hn2_0]; simp [htr0]
    · push Not at hμ₁
      have hn1_eq : n₁ = -μ₁ := max_eq_right (by linarith)
      by_cases hμ₂ : 0 ≤ μ₂
      · have hn2_0 : n₂ = 0 := max_eq_left (by linarith)
        rw [hn2_0, zero_pow (by norm_num), add_zero, Real.sqrt_sq hn₁, hn1_eq]
        have h := htest 2 0 (by norm_num) le_rfl (by norm_num)
        linarith
      · push Not at hμ₂
        have hn2_eq : n₂ = -μ₂ := max_eq_right (by linarith)
        let r := Real.sqrt (n₁ ^ 2 + n₂ ^ 2)
        have hrpos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
        let w₁ := 2 * n₁ / r
        let w₂ := 2 * n₂ / r
        have hw12 : w₂ ≤ w₁ := div_le_div_of_nonneg_right (by linarith) hrpos.le
        have hw2 : 0 ≤ w₂ := div_nonneg (by linarith) hrpos.le
        have hwcirc : w₁ ^ 2 + w₂ ^ 2 ≤ 4 := by
          have hr2 : r ^ 2 = n₁ ^ 2 + n₂ ^ 2 := Real.sq_sqrt (by positivity)
          dsimp [w₁, w₂]
          rw [div_pow, div_pow, ← add_div]
          have : (2 * n₁) ^ 2 + (2 * n₂) ^ 2 = 4 * r ^ 2 := by rw [hr2]; ring
          rw [this, mul_div_cancel_right₀ _ (sq_pos_of_pos hrpos).ne']
        have h := htest w₁ w₂ hw12 hw2 hwcirc
        have hval : -(w₁ * μ₁ + w₂ * μ₂) = 2 * r := by
          have hr2 : r ^ 2 = n₁ ^ 2 + n₂ ^ 2 := Real.sq_sqrt (by positivity)
          have hμ1' : μ₁ = -n₁ := by linarith
          have hμ2' : μ₂ = -n₂ := by linarith
          rw [hμ1', hμ2']
          dsimp [w₁, w₂]
          field_simp [hrpos.ne']
          nlinarith [hr2]
        linarith
  · intro hdual l₁ l₂ b h12 h2b hb0 hsum happt
    rw [prop_twospike_appt_iff hm hmn h12 h2b hb0 hsum] at happt
    rw [isAbsSeparable_iff_spectral_duality (twoSpikeMat_isHermitian m n l₁ l₂ b)]
    intro W hW
    rw [twoSpike_spectral_pairing hD h12 h2b hW.1]
    have hcirc := hdual W hW
    set μ₁ := eigAsc hW.1 ⟨0, hpos0⟩
    set μ₂ := eigAsc hW.1 ⟨1, hpos1⟩
    set n₁ := eigNegPart hW.1 ⟨0, hpos0⟩
    set n₂ := eigNegPart hW.1 ⟨1, hpos1⟩
    have hx₁ : 0 ≤ l₁ - b := by linarith
    have hx₂ : 0 ≤ l₂ - b := by linarith
    have hμ1_ge : -n₁ ≤ μ₁ := by
      have : -μ₁ ≤ n₁ := le_max_right 0 (-μ₁)
      linarith
    have hμ2_ge : -n₂ ≤ μ₂ := by
      have : -μ₂ ≤ n₂ := le_max_right 0 (-μ₂)
      linarith
    have hcs : ((l₁ - b) * n₁ + (l₂ - b) * n₂) ^ 2 ≤
        ((l₁ - b) ^ 2 + (l₂ - b) ^ 2) * (n₁ ^ 2 + n₂ ^ 2) := by
      nlinarith [sq_nonneg ((l₁ - b) * n₂ - (l₂ - b) * n₁)]
    have hprod : ((l₁ - b) * n₁ + (l₂ - b) * n₂) ^ 2 ≤ (b * W.trace.re) ^ 2 := by
      have hsq_dual : 4 * (n₁ ^ 2 + n₂ ^ 2) ≤ W.trace.re ^ 2 := by
        have h1 : (2 * Real.sqrt (n₁ ^ 2 + n₂ ^ 2)) ^ 2 ≤ W.trace.re ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcirc 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
        linarith
      calc ((l₁ - b) * n₁ + (l₂ - b) * n₂) ^ 2
          ≤ ((l₁ - b) ^ 2 + (l₂ - b) ^ 2) * (n₁ ^ 2 + n₂ ^ 2) := hcs
        _ ≤ (4 * b ^ 2) * (n₁ ^ 2 + n₂ ^ 2) :=
              mul_le_mul_of_nonneg_right happt (by positivity)
        _ = b ^ 2 * (4 * (n₁ ^ 2 + n₂ ^ 2)) := by ring
        _ ≤ b ^ 2 * W.trace.re ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_dual (sq_nonneg b)
        _ = (b * W.trace.re) ^ 2 := by ring
    have hle : (l₁ - b) * n₁ + (l₂ - b) * n₂ ≤ b * W.trace.re := by
      have htr0 : 0 ≤ W.trace.re := isBlockPositive_trace_nonneg hW
      have hn1_0 : 0 ≤ n₁ := eigNegPart_nonneg hW.1 ⟨0, hpos0⟩
      have hn2_0 : 0 ≤ n₂ := eigNegPart_nonneg hW.1 ⟨1, hpos1⟩
      nlinarith [mul_nonneg hb0 htr0, mul_nonneg hx₁ hn1_0, mul_nonneg hx₂ hn2_0]
    nlinarith [mul_le_mul_of_nonneg_left hμ1_ge hx₁, mul_le_mul_of_nonneg_left hμ2_ge hx₂]

end Proposition1

end InfoTheory.PaperProofs.AbsoluteSeparabilityPovmBounds
