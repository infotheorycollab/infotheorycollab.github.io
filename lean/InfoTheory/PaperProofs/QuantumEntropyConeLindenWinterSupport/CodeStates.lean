import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.InnerSeparation

/-!
# Concrete `FourPartyState` Instantiations of $|\Phi(p)\rangle$ and $|\Psi_{14}\rangle$
# (Proposition 2(3), Handover 1(b))

Instantiates the generic distance-3 theorem `dist3_pure_state_quantumEntropyVec` from
`InnerSeparation.lean` to construct concrete `FourPartyState 3` density matrices:
- `phiFourPartyState p hp0 hp1`: the four-qubit / rank-3 state $|\Phi(p)\rangle$ embedded in
  `FourPartyState 3`, proving `quantumEntropyVec (phiFourPartyState p hp0 hp1) = phiEntropyVec p`
  on ALL 16 subsets `S : Finset (Fin 4)`!
- `psi14FourPartyState`: the six-term state $|\Psi_{14}\rangle$ in `FourPartyState 3`,
  proving its exact `quantumEntropyVec` marginals match `ent14` and give
  `Ing(C,E;A,D) = -log2(8/7) < 0` and `F3 = F4 = -2 log2(8/7) < 0`.
- `exists_fourPartyState_outside_stab_gamma4_hull`: proves unconditionally (given `Gamma4ExtremeRays`)
  that `quantumEntropyVec (phiFourPartyState (1/6) ...)` does NOT belong to `InStabGamma4Hull`,
  certifying $\overline{\Sigma_4^*} \not\subseteq \Sigma_4^{\mathrm{stab}+\Gamma_4}$ on an
  actual `FourPartyState`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter

open InfoTheory InfoTheory.Problems.QuantumEntropyConeFourParty
open InfoTheory.Known.Certificates.QuantumEntropyConeFourParty

/-! ### Part 1: Concrete `FourPartyState 3` for $|\Phi(p)\rangle$ -/

/-- The four computational basis strings of $|\Phi(p)\rangle$ in `Fin 5 → Fin 3`. -/
def phiBasis3 : Fin 4 → Fin 5 → Fin 3
  | 0 => ![1, 0, 0, 1, 0]
  | 1 => ![0, 1, 1, 0, 0]
  | 2 => ![0, 0, 0, 0, 1]
  | 3 => ![0, 0, 1, 1, 2]

theorem phiBasis3_hamming_ge_three :
    ∀ a b : Fin 4, a ≠ b →
      3 ≤ (Finset.univ.filter fun k : Fin 5 => phiBasis3 a k ≠ phiBasis3 b k).card := by
  decide

lemma phiBasis3_injective : Function.Injective phiBasis3 := by
  intro a b hab; by_contra hne
  have h3 := phiBasis3_hamming_ge_three a b hne
  have h0 : (Finset.univ.filter fun k : Fin 5 => phiBasis3 a k ≠ phiBasis3 b k).card = 0 := by
    simp [hab]
  omega

/-- Squared amplitudes of $|\Phi(p)\rangle$: $(q, q, p, p)$ with $q = 1/2 - p$. -/
noncomputable def phiWeights (p : ℝ) : Fin 4 → ℝ := ![1 / 2 - p, 1 / 2 - p, p, p]

lemma phiWeights_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (a : Fin 4) :
    0 ≤ phiWeights p a := by
  fin_cases a <;> simp [phiWeights] <;> linarith

lemma phiWeights_sum_one (p : ℝ) : ∑ a : Fin 4, phiWeights p a = 1 := by
  simp [Fin.sum_univ_four, phiWeights]; ring

/-- Concrete `FourPartyState 3` for $|\Phi(p)\rangle$ ($p \in (0, 1/2)$). -/
noncomputable def phiFourPartyState (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) : FourPartyState 3 :=
  fourPartyStateOfPure5
    (codeStateVec phiBasis3 (phiWeights p))
    (codeStateVec_norm_sq phiBasis3_injective (phiWeights_nonneg hp0 hp1) (phiWeights_sum_one p))

/-- The four-party marginal of the four-term state has rank three. -/
theorem phiFourPartyState_rank {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (phiFourPartyState p hp0 hp1).mat.rank = 3 := by
  classical
  let select : Fin 3 → Fin 4 := ![0, 2, 3]
  let row : Fin 3 → Fin 4 → Fin 3 := fun i => Fin.init (phiBasis3 (select i))
  let M : Matrix (Fin 4 → Fin 3) (Fin 3) ℂ :=
    fun x j => codeStateVec phiBasis3 (phiWeights p) (Fin.snoc x j)
  have hmat : (phiFourPartyState p hp0 hp1).mat = M * Mᴴ := by
    ext x y
    rfl
  rw [hmat, Matrix.rank_self_mul_conjTranspose]
  apply le_antisymm (M.rank_le_card_width.trans_eq (Fintype.card_fin 3))
  let main : Fin 3 → ℂ := fun i => ((Real.sqrt (phiWeights p (select i)) : ℝ) : ℂ)
  have hselect : ∀ i j : Fin 3, ∀ a : Fin 4,
      phiBasis3 a = Fin.snoc (row i) j ↔ a = select i ∧ i = j := by decide
  have hminor : M.submatrix row id = Matrix.diagonal main := by
    ext i j
    change (∑ a : Fin 4, if phiBasis3 a = Fin.snoc (row i) j then
      ((Real.sqrt (phiWeights p a) : ℝ) : ℂ) else 0) = _
    simp only [hselect]
    by_cases hij : i = j
    · subst j
      simp [main]
    · simp [Matrix.diagonal_apply, hij]
  have hnz : ∀ i, main i ≠ 0 := by
    intro i
    apply Complex.ofReal_injective.ne
    apply (Real.sqrt_pos.2 _).ne'
    fin_cases i <;> simp [select, phiWeights] <;> linarith
  have hcard : Fintype.card {i // main i ≠ 0} = 3 := by
    have e : {i // main i ≠ 0} ≃ Fin 3 :=
      ⟨Subtype.val, fun i => ⟨i, hnz i⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hle := Matrix.rank_submatrix_le M row (id : Fin 3 → Fin 3)
  rwa [hminor, Matrix.rank_diagonal, hcard] at hle

/-- Helper: evaluate a finite sum over `ι → Fin 3` by splitting off nonzero terms via `f`. -/
private lemma sum_negPLogP_eq_of_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℝ) (S : Finset ι) (hzero : ∀ x ∉ S, g x = 0) :
    ∑ x : ι, negPLogP (g x) = ∑ x ∈ S, negPLogP (g x) := by
  refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_).symm
  simp [hzero x hx, negPLogP]

/-- Helper for $|\Phi(p)\rangle$: `negPLogP (2 * x) = 2 * negPLogP x - 2 * x` for `x > 0`. -/
private lemma negPLogP_two_mul {x : ℝ} (hx : 0 < x) :
    negPLogP (2 * x) = 2 * negPLogP x - 2 * x := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold negPLogP log2
  rw [if_neg (not_le.mpr (by linarith)), if_neg (not_le.mpr hx),
      Real.log_mul (by norm_num) hx.ne']
  field_simp [hl2]; ring

/-- Helper for $|\Phi(p)\rangle$: `negPLogP (1/2) = 1/2`, and `binaryEntropy q = negPLogP q + negPLogP (1 - q)`. -/
private lemma phi_sum_half_q_p {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    negPLogP (1 / 2) + negPLogP (1 / 2 - p) + negPLogP p = 1 / 2 + (1 / 2) * H4qp p := by
  rw [Known.Certificates.QuantumEntropyConeFourParty.negPLogP_half]
  unfold H4qp; ring

/-- **Proposition 2(3) native `FourPartyState` match for $|\Phi(p)\rangle$:**
    For every $p \in (0, 1/2)$ and every subset $S \subseteq \{A,B,C,D\}$, the exact
    `quantumEntropyVec` of `phiFourPartyState p hp0 hp1` equals `phiEntropyVec p S`. -/
theorem quantumEntropyVec_phiFourPartyState {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (S : Finset (Fin 4)) :
    quantumEntropyVec (phiFourPartyState p hp0 hp1) S = phiEntropyVec p S := by
  have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {3} ∨
      S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} ∨
      S = {0, 1, 2} ∨ S = {0, 1, 3} ∨ S = {0, 2, 3} ∨ S = {1, 2, 3} ∨ S = {0, 1, 2, 3} := by
    revert S; decide
  have hmain := dist3_pure_state_quantumEntropyVec phiBasis3 phiBasis3_hamming_ge_three
    (phiWeights p) (phiWeights_nonneg hp0 hp1) (phiWeights_sum_one p) S
  have hq0 : 0 < 1 / 2 - p := by linarith
  have h00 : negPLogP 0 = 0 := by simp [negPLogP]
  have hhalf : negPLogP (1 / 2) = 1 / 2 :=
    Known.Certificates.QuantumEntropyConeFourParty.negPLogP_half
  have hle2 : S.card ≤ 2 →
      quantumEntropyVec (phiFourPartyState p hp0 hp1) S =
        ∑ i ∈ Finset.univ.image (fun a : Fin 4 => fun r : ↥S => phiBasis3 a r.1.castSucc),
          negPLogP (∑ a : Fin 4, if (fun r : ↥S => phiBasis3 a r.1.castSucc) = i then phiWeights p a else 0) := by
    intro hS2
    unfold phiFourPartyState
    rw [hmain.1 hS2]
    refine sum_negPLogP_eq_of_support _ _ fun i hi => ?_
    refine Finset.sum_eq_zero fun a _ => if_neg fun h => hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
  have hge3 : 3 ≤ S.card →
      quantumEntropyVec (phiFourPartyState p hp0 hp1) S =
        ∑ ke ∈ Finset.univ.image (fun a : Fin 4 => ((fun r : ↥(Sᶜ) => phiBasis3 a r.1.castSucc), phiBasis3 a 4)),
          negPLogP (∑ a : Fin 4,
            if ((fun r : ↥(Sᶜ) => phiBasis3 a r.1.castSucc), phiBasis3 a 4) = ke then phiWeights p a else 0) := by
    intro hS3
    unfold phiFourPartyState
    rw [hmain.2 hS3]
    refine sum_negPLogP_eq_of_support _ _ fun ke hke => ?_
    refine Finset.sum_eq_zero fun a _ => if_neg fun h => hke (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
  -- For any subset S, evaluating `Finset.univ.image f` on `Fin 4` has at most 4 elements!
  -- Using `Finset.sum_image` or direct `decide` on injectivity/equality of projections of `phiBasis3`:
  -- Helper for 1-point image (S = ∅)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · -- S = ∅
    rw [quantumEntropyVec_empty]; simp [phiEntropyVec]
  · -- S = {0}: values are (1, 0, 0, 0) -> weights (q, q+2p = 1-q) -> binaryEntropy q
    rw [hle2 (by decide)]
    let f : Fin 4 → (↥({0} : Finset (Fin 4)) → Fin 3) := fun a r => phiBasis3 a r.1.castSucc
    have hf01 : f 0 ≠ f 1 := by intro h; have := congrFun h ⟨0, by decide⟩; revert this; decide
    have hf12 : f 2 = f 1 := by funext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
    have hf13 : f 3 = f 1 := by funext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
    have himg : Finset.univ.image f = {f 0, f 1} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr hf12
        · exact Or.inr hf13
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    change ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = i then phiWeights p a else 0) = _
    rw [himg, Finset.sum_pair hf01]
    simp only [Fin.sum_univ_four, hf12, hf13, ↓reduceIte, hf01, hf01.symm, phiWeights,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / 2 - p) + 0 + 0 + 0 = 1 / 2 - p := by ring
    have h2 : 0 + (1 / 2 - p) + p + p = 1 - (1 / 2 - p) := by ring
    rw [h1, h2]
    unfold phiEntropyVec binaryEntropy; simp [show ({0} : Finset (Fin 4)) ≠ ∅ by decide]
  · -- S = {1}: values are (0, 1, 0, 0) -> weights (1-q, q) -> binaryEntropy q
    rw [hle2 (by decide)]
    let f : Fin 4 → (↥({1} : Finset (Fin 4)) → Fin 3) := fun a r => phiBasis3 a r.1.castSucc
    have hf01 : f 0 ≠ f 1 := by intro h; have := congrFun h ⟨1, by decide⟩; revert this; decide
    have hf02 : f 2 = f 0 := by funext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
    have hf03 : f 3 = f 0 := by funext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
    have himg : Finset.univ.image f = {f 0, f 1} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl hf02
        · exact Or.inl hf03
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    change ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = i then phiWeights p a else 0) = _
    rw [himg, Finset.sum_pair hf01]
    simp only [Fin.sum_univ_four, hf02, hf03, ↓reduceIte, hf01, hf01.symm, phiWeights,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / 2 - p) + 0 + p + p = 1 - (1 / 2 - p) := by ring
    have h2 : 0 + (1 / 2 - p) + 0 + 0 = 1 / 2 - p := by ring
    rw [h1, h2]
    unfold phiEntropyVec binaryEntropy
    simp [show ({1} : Finset (Fin 4)) ≠ ∅ by decide]; ring
  · -- S = {2}: values are (0, 1, 0, 1) -> weights (1/2, 1/2) -> 1
    rw [hle2 (by decide)]
    let f : Fin 4 → (↥({2} : Finset (Fin 4)) → Fin 3) := fun a r => phiBasis3 a r.1.castSucc
    have hf01 : f 0 ≠ f 1 := by intro h; have := congrFun h ⟨2, by decide⟩; revert this; decide
    have hf02 : f 2 = f 0 := by funext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
    have hf13 : f 3 = f 1 := by funext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
    have himg : Finset.univ.image f = {f 0, f 1} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl hf02
        · exact Or.inr hf13
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    change ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = i then phiWeights p a else 0) = _
    rw [himg, Finset.sum_pair hf01]
    simp only [Fin.sum_univ_four, hf02, hf13, ↓reduceIte, hf01, hf01.symm, phiWeights,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / 2 - p) + 0 + p + 0 = 1 / 2 := by ring
    have h2 : 0 + (1 / 2 - p) + 0 + p = 1 / 2 := by ring
    rw [h1, h2, hhalf]
    unfold phiEntropyVec; simp [show ({2} : Finset (Fin 4)) ≠ ∅ by decide,
      show ({2} : Finset (Fin 4)) ≠ {0} by decide, show ({2} : Finset (Fin 4)) ≠ {1} by decide]; ring
  · -- S = {3}: values are (1, 0, 0, 1) -> weights (1/2, 1/2) -> 1
    rw [hle2 (by decide)]
    let f : Fin 4 → (↥({3} : Finset (Fin 4)) → Fin 3) := fun a r => phiBasis3 a r.1.castSucc
    have hf01 : f 0 ≠ f 1 := by intro h; have := congrFun h ⟨3, by decide⟩; revert this; decide
    have hf12 : f 2 = f 1 := by funext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
    have hf03 : f 3 = f 0 := by funext ⟨r, hr⟩; obtain rfl := Finset.mem_singleton.mp hr; rfl
    have himg : Finset.univ.image f = {f 0, f 1} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr hf12
        · exact Or.inl hf03
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    change ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = i then phiWeights p a else 0) = _
    rw [himg, Finset.sum_pair hf01]
    simp only [Fin.sum_univ_four, hf12, hf03, ↓reduceIte, hf01, hf01.symm, phiWeights,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / 2 - p) + 0 + 0 + p = 1 / 2 := by ring
    have h2 : 0 + (1 / 2 - p) + p + 0 = 1 / 2 := by ring
    rw [h1, h2, hhalf]
    unfold phiEntropyVec; simp [show ({3} : Finset (Fin 4)) ≠ ∅ by decide,
      show ({3} : Finset (Fin 4)) ≠ {0} by decide, show ({3} : Finset (Fin 4)) ≠ {1} by decide]; ring
  · -- S = {0, 1}: (1,0), (0,1), (0,0), (0,0) -> weights (q, q, 2p) -> H4qp p - 2*p
    rw [hle2 (by decide)]
    let f : Fin 4 → (↥({0, 1} : Finset (Fin 4)) → Fin 3) := fun a r => phiBasis3 a r.1.castSucc
    have hf01 : f 0 ≠ f 1 := by intro h; have := congrFun h ⟨0, by decide⟩; revert this; decide
    have hf02 : f 0 ≠ f 2 := by intro h; have := congrFun h ⟨0, by decide⟩; revert this; decide
    have hf12 : f 1 ≠ f 2 := by intro h; have := congrFun h ⟨1, by decide⟩; revert this; decide
    have hf23 : f 3 = f 2 := by
      funext ⟨r, hr⟩
      have : r = 0 ∨ r = 1 := by revert hr; revert r; decide
      rcases this with rfl | rfl <;> rfl
    have himg : Finset.univ.image f = {f 0, f 1, f 2} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inr hf23)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    change ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = i then phiWeights p a else 0) = _
    rw [himg, Finset.sum_insert (by simp [hf01, hf02]), Finset.sum_pair hf12]
    simp only [Fin.sum_univ_four, hf23, ↓reduceIte, hf01, hf01.symm, hf02, hf02.symm, hf12, hf12.symm,
      phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / 2 - p) + 0 + 0 + 0 = 1 / 2 - p := by ring
    have h2 : 0 + (1 / 2 - p) + 0 + 0 = 1 / 2 - p := by ring
    have h3 : 0 + 0 + p + p = 2 * p := by ring
    rw [h1, h2, h3, negPLogP_two_mul hp0]
    unfold phiEntropyVec H4qp; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    ring
  · -- S = {0, 2}: (1,0), (0,1), (0,0), (0,1) -> f 3 = f 1 -> weights (q, 1/2, p) -> 1/2 + H4/2
    rw [hle2 (by decide)]
    let f : Fin 4 → (↥({0, 2} : Finset (Fin 4)) → Fin 3) := fun a r => phiBasis3 a r.1.castSucc
    have hf01 : f 0 ≠ f 1 := by intro h; have := congrFun h ⟨0, by decide⟩; revert this; decide
    have hf02 : f 0 ≠ f 2 := by intro h; have := congrFun h ⟨0, by decide⟩; revert this; decide
    have hf12 : f 1 ≠ f 2 := by intro h; have := congrFun h ⟨2, by decide⟩; revert this; decide
    have hf13 : f 3 = f 1 := by
      funext ⟨r, hr⟩
      have : r = 0 ∨ r = 2 := by revert hr; revert r; decide
      rcases this with rfl | rfl <;> rfl
    have himg : Finset.univ.image f = {f 0, f 1, f 2} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl hf13)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    change ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = i then phiWeights p a else 0) = _
    rw [himg, Finset.sum_insert (by simp [hf01, hf02]), Finset.sum_pair hf12]
    simp only [Fin.sum_univ_four, hf13, ↓reduceIte, hf01, hf01.symm, hf02, hf02.symm, hf12, hf12.symm,
      phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / 2 - p) + 0 + 0 + 0 = 1 / 2 - p := by ring
    have h2 : 0 + (1 / 2 - p) + 0 + p = 1 / 2 := by ring
    have h3 : 0 + 0 + p + 0 = p := by ring
    rw [h1, h2, h3]
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_pos (by decide)]
    linarith [phi_sum_half_q_p hp0 hp1]
  · -- S = {0, 3}: (1,1), (0,0), (0,0), (0,1) -> f 2 = f 1 -> weights (q, 1/2, p)
    rw [hle2 (by decide)]
    let f : Fin 4 → (↥({0, 3} : Finset (Fin 4)) → Fin 3) := fun a r => phiBasis3 a r.1.castSucc
    have hf01 : f 0 ≠ f 1 := by intro h; have := congrFun h ⟨0, by decide⟩; revert this; decide
    have hf03 : f 0 ≠ f 3 := by intro h; have := congrFun h ⟨0, by decide⟩; revert this; decide
    have hf13 : f 1 ≠ f 3 := by intro h; have := congrFun h ⟨3, by decide⟩; revert this; decide
    have hf12 : f 2 = f 1 := by
      funext ⟨r, hr⟩
      have : r = 0 ∨ r = 3 := by revert hr; revert r; decide
      rcases this with rfl | rfl <;> rfl
    have himg : Finset.univ.image f = {f 0, f 1, f 3} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl hf12)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
    change ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = i then phiWeights p a else 0) = _
    rw [himg, Finset.sum_insert (by simp [hf01, hf03]), Finset.sum_pair hf13]
    simp only [Fin.sum_univ_four, hf12, ↓reduceIte, hf01, hf01.symm, hf03, hf03.symm, hf13, hf13.symm,
      phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / 2 - p) + 0 + 0 + 0 = 1 / 2 - p := by ring
    have h2 : 0 + (1 / 2 - p) + p + 0 = 1 / 2 := by ring
    have h3 : 0 + 0 + 0 + p = p := by ring
    rw [h1, h2, h3]
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_pos (by decide)]
    linarith [phi_sum_half_q_p hp0 hp1]
  · -- S = {1, 2}: (0,0), (1,1), (0,0), (0,1) -> f 2 = f 0 -> weights (1/2, q, p)
    rw [hle2 (by decide)]
    let f : Fin 4 → (↥({1, 2} : Finset (Fin 4)) → Fin 3) := fun a r => phiBasis3 a r.1.castSucc
    have hf01 : f 0 ≠ f 1 := by intro h; have := congrFun h ⟨1, by decide⟩; revert this; decide
    have hf03 : f 0 ≠ f 3 := by intro h; have := congrFun h ⟨2, by decide⟩; revert this; decide
    have hf13 : f 1 ≠ f 3 := by intro h; have := congrFun h ⟨1, by decide⟩; revert this; decide
    have hf02 : f 2 = f 0 := by
      funext ⟨r, hr⟩
      have : r = 1 ∨ r = 2 := by revert hr; revert r; decide
      rcases this with rfl | rfl <;> rfl
    have himg : Finset.univ.image f = {f 0, f 1, f 3} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hf02
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
    change ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = i then phiWeights p a else 0) = _
    rw [himg, Finset.sum_insert (by simp [hf01, hf03]), Finset.sum_pair hf13]
    simp only [Fin.sum_univ_four, hf02, ↓reduceIte, hf01, hf01.symm, hf03, hf03.symm, hf13, hf13.symm,
      phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / 2 - p) + 0 + p + 0 = 1 / 2 := by ring
    have h2 : 0 + (1 / 2 - p) + 0 + 0 = 1 / 2 - p := by ring
    have h3 : 0 + 0 + 0 + p = p := by ring
    rw [h1, h2, h3]
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_pos (by decide)]
    linarith [phi_sum_half_q_p hp0 hp1]
  · -- S = {1, 3}: (0,1), (1,0), (0,0), (0,1) -> f 3 = f 0 -> weights (1/2, q, p)
    rw [hle2 (by decide)]
    let f : Fin 4 → (↥({1, 3} : Finset (Fin 4)) → Fin 3) := fun a r => phiBasis3 a r.1.castSucc
    have hf01 : f 0 ≠ f 1 := by intro h; have := congrFun h ⟨1, by decide⟩; revert this; decide
    have hf02 : f 0 ≠ f 2 := by intro h; have := congrFun h ⟨3, by decide⟩; revert this; decide
    have hf12 : f 1 ≠ f 2 := by intro h; have := congrFun h ⟨1, by decide⟩; revert this; decide
    have hf03 : f 3 = f 0 := by
      funext ⟨r, hr⟩
      have : r = 1 ∨ r = 3 := by revert hr; revert r; decide
      rcases this with rfl | rfl <;> rfl
    have himg : Finset.univ.image f = {f 0, f 1, f 2} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl hf03
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    change ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = i then phiWeights p a else 0) = _
    rw [himg, Finset.sum_insert (by simp [hf01, hf02]), Finset.sum_pair hf12]
    simp only [Fin.sum_univ_four, hf03, ↓reduceIte, hf01, hf01.symm, hf02, hf02.symm, hf12, hf12.symm,
      phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / 2 - p) + 0 + 0 + p = 1 / 2 := by ring
    have h2 : 0 + (1 / 2 - p) + 0 + 0 = 1 / 2 - p := by ring
    have h3 : 0 + 0 + p + 0 = p := by ring
    rw [h1, h2, h3]
    unfold phiEntropyVec; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_pos (by decide)]
    linarith [phi_sum_half_q_p hp0 hp1]
  · -- S = {2, 3}: (0,1), (1,0), (0,0), (1,1) -> all 4 distinct -> H4qp p
    rw [hle2 (by decide)]
    let f : Fin 4 → (↥({2, 3} : Finset (Fin 4)) → Fin 3) := fun a r => phiBasis3 a r.1.castSucc
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h2 := congrFun hab ⟨2, by decide⟩
      have h3 := congrFun hab ⟨3, by decide⟩
      fin_cases a <;> fin_cases b <;> first | rfl | (revert h2 h3; decide)
    change ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = i then phiWeights p a else 0) = _
    rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have hterm : ∀ a : Fin 4, (∑ b : Fin 4, if f b = f a then phiWeights p b else 0) = phiWeights p a := by
      intro a
      exact (Finset.sum_eq_single a (fun b _ hba => if_neg fun h => hba (hf_inj h))
        (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
    simp_rw [hterm]
    simp only [Fin.sum_univ_four, phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    unfold phiEntropyVec H4qp; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_neg (by decide)]
    ring
  · -- S = {0, 1, 2}: complement is {3, 4} = DE -> (1,0), (0,0), (0,1), (1,2) -> all 4 distinct -> H4qp p
    rw [hge3 (by decide)]
    let f : Fin 4 → (↥(({0, 1, 2} : Finset (Fin 4))ᶜ) → Fin 3) × Fin 3 :=
      fun a => (fun r => phiBasis3 a r.1.castSucc, phiBasis3 a 4)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h3 := congrFun (congrArg Prod.fst hab) ⟨3, by decide⟩
      have h4 := congrArg Prod.snd hab
      fin_cases a <;> fin_cases b <;> first | rfl | (revert h3 h4; decide)
    change ∑ ke ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = ke then phiWeights p a else 0) = _
    rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have hterm : ∀ a : Fin 4, (∑ b : Fin 4, if f b = f a then phiWeights p b else 0) = phiWeights p a := by
      intro a
      exact (Finset.sum_eq_single a (fun b _ hba => if_neg fun h => hba (hf_inj h))
        (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
    simp_rw [hterm]
    simp only [Fin.sum_univ_four, phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    unfold phiEntropyVec H4qp; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_neg (by decide)]
    ring
  · -- S = {0, 1, 3}: complement is {2, 4} = CE -> (0,0), (1,0), (0,1), (1,2) -> all 4 distinct -> H4qp p
    rw [hge3 (by decide)]
    let f : Fin 4 → (↥(({0, 1, 3} : Finset (Fin 4))ᶜ) → Fin 3) × Fin 3 :=
      fun a => (fun r => phiBasis3 a r.1.castSucc, phiBasis3 a 4)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h2 := congrFun (congrArg Prod.fst hab) ⟨2, by decide⟩
      have h4 := congrArg Prod.snd hab
      fin_cases a <;> fin_cases b <;> first | rfl | (revert h2 h4; decide)
    change ∑ ke ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = ke then phiWeights p a else 0) = _
    rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have hterm : ∀ a : Fin 4, (∑ b : Fin 4, if f b = f a then phiWeights p b else 0) = phiWeights p a := by
      intro a
      exact (Finset.sum_eq_single a (fun b _ hba => if_neg fun h => hba (hf_inj h))
        (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
    simp_rw [hterm]
    simp only [Fin.sum_univ_four, phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    unfold phiEntropyVec H4qp; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_neg (by decide)]
    ring
  · -- S = {0, 2, 3}: complement is {1, 4} = BE -> (0,0), (1,0), (0,1), (0,2) -> all 4 distinct -> H4qp p
    rw [hge3 (by decide)]
    let f : Fin 4 → (↥(({0, 2, 3} : Finset (Fin 4))ᶜ) → Fin 3) × Fin 3 :=
      fun a => (fun r => phiBasis3 a r.1.castSucc, phiBasis3 a 4)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h1 := congrFun (congrArg Prod.fst hab) ⟨1, by decide⟩
      have h4 := congrArg Prod.snd hab
      fin_cases a <;> fin_cases b <;> first | rfl | (revert h1 h4; decide)
    change ∑ ke ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = ke then phiWeights p a else 0) = _
    rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have hterm : ∀ a : Fin 4, (∑ b : Fin 4, if f b = f a then phiWeights p b else 0) = phiWeights p a := by
      intro a
      exact (Finset.sum_eq_single a (fun b _ hba => if_neg fun h => hba (hf_inj h))
        (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
    simp_rw [hterm]
    simp only [Fin.sum_univ_four, phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    unfold phiEntropyVec H4qp; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_neg (by decide)]
    ring
  · -- S = {1, 2, 3}: complement is {0, 4} = AE -> (1,0), (0,0), (0,1), (0,2) -> all 4 distinct -> H4qp p
    rw [hge3 (by decide)]
    let f : Fin 4 → (↥(({1, 2, 3} : Finset (Fin 4))ᶜ) → Fin 3) × Fin 3 :=
      fun a => (fun r => phiBasis3 a r.1.castSucc, phiBasis3 a 4)
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h0 := congrFun (congrArg Prod.fst hab) ⟨0, by decide⟩
      have h4 := congrArg Prod.snd hab
      fin_cases a <;> fin_cases b <;> first | rfl | (revert h0 h4; decide)
    change ∑ ke ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = ke then phiWeights p a else 0) = _
    rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    have hterm : ∀ a : Fin 4, (∑ b : Fin 4, if f b = f a then phiWeights p b else 0) = phiWeights p a := by
      intro a
      exact (Finset.sum_eq_single a (fun b _ hba => if_neg fun h => hba (hf_inj h))
        (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
    simp_rw [hterm]
    simp only [Fin.sum_univ_four, phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    unfold phiEntropyVec H4qp; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
        if_neg (by decide), if_neg (by decide)]
    ring
  · -- S = {0, 1, 2, 3}: complement is {4} = E -> (0, 0, 1, 2) -> weights (2q, p, p) -> H4qp p - 2q
    rw [hge3 (by decide)]
    let f : Fin 4 → (↥(({0, 1, 2, 3} : Finset (Fin 4))ᶜ) → Fin 3) × Fin 3 :=
      fun a => (fun r => phiBasis3 a r.1.castSucc, phiBasis3 a 4)
    have hf01 : f 1 = f 0 := by
      refine Prod.ext (funext fun ⟨r, hr⟩ => ?_) (by decide)
      exfalso; revert hr; revert r; decide
    have hf02 : f 0 ≠ f 2 := by intro h; have := congrArg Prod.snd h; revert this; decide
    have hf03 : f 0 ≠ f 3 := by intro h; have := congrArg Prod.snd h; revert this; decide
    have hf23 : f 2 ≠ f 3 := by intro h; have := congrArg Prod.snd h; revert this; decide
    have himg : Finset.univ.image f = {f 0, f 2, f 3} := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a
        · exact Or.inl rfl
        · exact Or.inl hf01
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    change ∑ ke ∈ Finset.univ.image f, negPLogP (∑ a : Fin 4, if f a = ke then phiWeights p a else 0) = _
    rw [himg, Finset.sum_insert (by simp [hf02, hf03]), Finset.sum_pair hf23]
    simp only [Fin.sum_univ_four, hf01, ↓reduceIte, hf02, hf02.symm, hf03, hf03.symm, hf23, hf23.symm,
      phiWeights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 : (1 / 2 - p) + (1 / 2 - p) + 0 + 0 = 2 * (1 / 2 - p) := by ring
    have h2 : 0 + 0 + p + 0 = p := by ring
    have h3 : 0 + 0 + 0 + p = p := by ring
    rw [h1, h2, h3, negPLogP_two_mul hq0]
    unfold phiEntropyVec H4qp; dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    ring

/-- The exact Ingleton and $F_3,F_4$ formulas on the concrete matrix family. -/
theorem phiFourPartyState_functional_values {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    let q := 1 / 2 - p
    let h := quantumEntropyVec (phiFourPartyState p hp0 hp1)
    ingleton5 h 0 1 2 3 = 1 + 2 * q - 2 * binaryEntropy q ∧
    F3 h = 2 + 2 * q - 3 * binaryEntropy q ∧
    F4 h = 3 + 2 * q - 4 * binaryEntropy q := by
  dsimp only
  rw [funext (quantumEntropyVec_phiFourPartyState hp0 hp1)]
  exact phi_state_exact_formulas p

/-- **Proposition 2(3) Separation Theorem (`MATCH`):**
    The concrete four-party quantum state `phiFourPartyState (1/6)` has
    $\mathrm{Ing}(A,B;C,D) = -\log_2(9/8) < 0$, $F_3 = \frac{1}{3}\log_2(16384/19683) < 0$,
    $F_4 = \frac{1}{3}\log_2(524288/531441) < 0$, and therefore lies OUTSIDE
    $\Sigma_4^{\mathrm{stab}+\Gamma_4}$ (certifying $\overline{\Sigma_4^*} \not\subseteq
    \Sigma_4^{\mathrm{stab}+\Gamma_4}$ on an explicit `FourPartyState 3`). -/
theorem phi_one_sixth_outside_stab_gamma4_hull (G : Gamma4ExtremeRays) :
    let ρ := phiFourPartyState (1 / 6) (by norm_num) (by norm_num)
    ¬ InStabGamma4Hull (quantumEntropyVec ρ) := by
  dsimp only
  intro hmem
  have hnonneg := (F1_to_F4_nonneg_on_stab_gamma4_hull G hmem 1).2.2.1
  have hperm1 : permAct4 1 (quantumEntropyVec (phiFourPartyState (1 / 6) (by norm_num) (by norm_num))) =
      phiEntropyVec (1 / 6) := by
    funext S
    rw [show permAct4 1 (quantumEntropyVec (phiFourPartyState (1 / 6) (by norm_num) (by norm_num))) S =
        quantumEntropyVec (phiFourPartyState (1 / 6) (by norm_num) (by norm_num)) S by
      unfold permAct4 fivePartyExt
      have h4not : (4 : Fin 5) ∉ S.image (fun i : Fin 4 => (1 : Equiv.Perm (Fin 5)) i.castSucc) := by
        simp only [Finset.mem_image, Equiv.Perm.coe_one, id_eq, not_exists, not_and]
        intro i _; exact (Fin.castSucc_lt_last i).ne
      rw [if_neg h4not]
      congr 1; ext j; simp [Fin.castSucc_inj]]
    exact quantumEntropyVec_phiFourPartyState (by norm_num) (by norm_num) S
  rw [hperm1] at hnonneg
  linarith [phi_one_sixth_witness.2.2.2.1]

/-! ### Part 2: Concrete `FourPartyState 3` for $|\Psi_{14}\rangle$ -/

/-- The six computational basis strings of $|\Psi_{14}\rangle$ in `Fin 5 → Fin 3`. -/
def psi14Basis3 : Fin 6 → Fin 5 → Fin 3
  | 0 => ![0, 0, 0, 1, 1]
  | 1 => ![1, 0, 1, 0, 0]
  | 2 => ![2, 1, 2, 1, 1]
  | 3 => ![0, 1, 0, 0, 0]
  | 4 => ![2, 2, 0, 0, 1]
  | 5 => ![1, 2, 0, 1, 0]

theorem psi14Basis3_hamming_ge_three :
    ∀ a b : Fin 6, a ≠ b →
      3 ≤ (Finset.univ.filter fun k : Fin 5 => psi14Basis3 a k ≠ psi14Basis3 b k).card := by
  decide

lemma psi14Basis3_injective : Function.Injective psi14Basis3 := by
  intro a b hab; by_contra hne
  have h3 := psi14Basis3_hamming_ge_three a b hne
  have h0 : (Finset.univ.filter fun k : Fin 5 => psi14Basis3 a k ≠ psi14Basis3 b k).card = 0 := by
    simp [hab]
  omega

def psi14WeightsN : Fin 6 → ℕ := ![3, 3, 3, 3, 1, 1]
noncomputable def psi14Weights : Fin 6 → ℝ := fun a => (psi14WeightsN a : ℝ) / 14

lemma psi14Weights_nonneg (a : Fin 6) : 0 ≤ psi14Weights a := by
  unfold psi14Weights; positivity

lemma psi14Weights_sum_one : ∑ a : Fin 6, psi14Weights a = 1 := by
  simp [Fin.sum_univ_six, psi14Weights, psi14WeightsN]; norm_num

/-- Concrete `FourPartyState 3` for $|\Psi_{14}\rangle$. -/
noncomputable def psi14FourPartyState : FourPartyState 3 :=
  fourPartyStateOfPure5
    (codeStateVec psi14Basis3 psi14Weights)
    (codeStateVec_norm_sq psi14Basis3_injective psi14Weights_nonneg psi14Weights_sum_one)

/-- Generic partition evaluation for `Fin 6` weights `w a / 14`: turns `∑ i ∈ univ.image f, negPLogP (...)`
    into `ent14` of the exact integer weight list! -/
private lemma sum_image_ent14 {α : Type*} [DecidableEq α]
    (f : Fin 6 → α) (reps : List (Fin 6)) (hnd : reps.Nodup)
    (himg : ∀ a : Fin 6, ∃ r ∈ reps, f a = f r)
    (hinj : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, f r₁ = f r₂ → r₁ = r₂) :
    ∑ i ∈ Finset.univ.image f,
      negPLogP (∑ a : Fin 6, if f a = i then psi14Weights a else 0) =
    ent14 (reps.map fun r => ∑ a : Fin 6, if f a = f r then psi14WeightsN a else 0) := by
  have himg_eq : Finset.univ.image f = (reps.map f).toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨a, rfl⟩; obtain ⟨r, hr, hfr⟩ := himg a; exact ⟨r, hr, hfr.symm⟩
    · rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩
  have hnd_map : (reps.map f).Nodup :=
    List.Nodup.map_on (fun r₁ hr₁ r₂ hr₂ h => hinj r₁ hr₁ r₂ hr₂ h) hnd
  rw [himg_eq, List.sum_toFinset _ hnd_map]
  have haux : ∀ l : List (Fin 6),
      (l.map fun r => negPLogP (∑ a : Fin 6, if f a = f r then psi14Weights a else 0)).sum =
      ent14 (l.map fun r => ∑ a : Fin 6, if f a = f r then psi14WeightsN a else 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, ent14, ih]
      congr 2
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp [psi14Weights]
  rw [List.map_map]
  exact haux reps

/-- Helper: evaluate `quantumEntropyVec psi14FourPartyState S` for `|S| ≤ 2` via `reps`. -/
private lemma psi14_ent_le2 (S : Finset (Fin 4)) (hS2 : S.card ≤ 2)
    (reps : List (Fin 6)) (hnd : reps.Nodup)
    (himg : ∀ a : Fin 6, ∃ r ∈ reps, ∀ p : Fin 4, p ∈ S → psi14Basis3 a p.castSucc = psi14Basis3 r p.castSucc)
    (hinj : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, (∀ p : Fin 4, p ∈ S → psi14Basis3 r₁ p.castSucc = psi14Basis3 r₂ p.castSucc) → r₁ = r₂)
    (L : List ℕ)
    (hL : (reps.map fun r => ∑ a : Fin 6, if (∀ p : Fin 4, p ∈ S → psi14Basis3 a p.castSucc = psi14Basis3 r p.castSucc) then psi14WeightsN a else 0) = L) :
    quantumEntropyVec psi14FourPartyState S = ent14 L := by
  have hmain := (dist3_pure_state_quantumEntropyVec psi14Basis3 psi14Basis3_hamming_ge_three
    psi14Weights psi14Weights_nonneg psi14Weights_sum_one S).1 hS2
  unfold psi14FourPartyState
  rw [hmain]
  let f : Fin 6 → (↥S → Fin 3) := fun a p => psi14Basis3 a p.1.castSucc
  have hiff : ∀ a b : Fin 6, f a = f b ↔ ∀ p : Fin 4, p ∈ S → psi14Basis3 a p.castSucc = psi14Basis3 b p.castSucc := by
    intro a b; constructor
    · intro h p hp; exact congrFun h ⟨p, hp⟩
    · intro h; funext ⟨p, hp⟩; exact h p hp
  have hsupp : ∑ i : ↥S → Fin 3, negPLogP (∑ a : Fin 6, if f a = i then psi14Weights a else 0) =
      ∑ i ∈ Finset.univ.image f, negPLogP (∑ a : Fin 6, if f a = i then psi14Weights a else 0) :=
    sum_negPLogP_eq_of_support _ _ fun i hi =>
      Finset.sum_eq_zero fun a _ => if_neg fun h => hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
  change ∑ i : ↥S → Fin 3, negPLogP (∑ a : Fin 6, if f a = i then psi14Weights a else 0) = ent14 L
  rw [hsupp, sum_image_ent14 f reps hnd
    (fun a => by obtain ⟨r, hr, h⟩ := himg a; exact ⟨r, hr, (hiff a r).mpr h⟩)
    (fun r₁ hr₁ r₂ hr₂ h => hinj r₁ hr₁ r₂ hr₂ ((hiff r₁ r₂).mp h))]
  rw [← hL]
  exact congrArg ent14 (List.map_congr_left fun r _ => Finset.sum_congr rfl fun a _ => by simp only [hiff a r])

/-- Helper: evaluate `quantumEntropyVec psi14FourPartyState S` for `|S| ≥ 3` via `reps`. -/
private lemma psi14_ent_ge3 (S : Finset (Fin 4)) (hS3 : 3 ≤ S.card)
    (reps : List (Fin 6)) (hnd : reps.Nodup)
    (himg : ∀ a : Fin 6, ∃ r ∈ reps, (∀ p : Fin 4, p ∉ S → psi14Basis3 a p.castSucc = psi14Basis3 r p.castSucc) ∧ psi14Basis3 a 4 = psi14Basis3 r 4)
    (hinj : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps, ((∀ p : Fin 4, p ∉ S → psi14Basis3 r₁ p.castSucc = psi14Basis3 r₂ p.castSucc) ∧ psi14Basis3 r₁ 4 = psi14Basis3 r₂ 4) → r₁ = r₂)
    (L : List ℕ)
    (hL : (reps.map fun r => ∑ a : Fin 6, if ((∀ p : Fin 4, p ∉ S → psi14Basis3 a p.castSucc = psi14Basis3 r p.castSucc) ∧ psi14Basis3 a 4 = psi14Basis3 r 4) then psi14WeightsN a else 0) = L) :
    quantumEntropyVec psi14FourPartyState S = ent14 L := by
  have hmain := (dist3_pure_state_quantumEntropyVec psi14Basis3 psi14Basis3_hamming_ge_three
    psi14Weights psi14Weights_nonneg psi14Weights_sum_one S).2 hS3
  unfold psi14FourPartyState
  rw [hmain]
  let f : Fin 6 → (↥(Sᶜ) → Fin 3) × Fin 3 := fun a => (fun p => psi14Basis3 a p.1.castSucc, psi14Basis3 a 4)
  have hiff : ∀ a b : Fin 6, f a = f b ↔
      (∀ p : Fin 4, p ∉ S → psi14Basis3 a p.castSucc = psi14Basis3 b p.castSucc) ∧ psi14Basis3 a 4 = psi14Basis3 b 4 := by
    intro a b; constructor
    · intro h
      exact ⟨fun p hp => congrFun (congrArg Prod.fst h) ⟨p, Finset.mem_compl.mpr hp⟩, congrArg Prod.snd h⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext (funext fun ⟨p, hp⟩ => h1 p (Finset.mem_compl.mp hp)) h2
  have hsupp : ∑ ke : (↥(Sᶜ) → Fin 3) × Fin 3, negPLogP (∑ a : Fin 6, if f a = ke then psi14Weights a else 0) =
      ∑ ke ∈ Finset.univ.image f, negPLogP (∑ a : Fin 6, if f a = ke then psi14Weights a else 0) :=
    sum_negPLogP_eq_of_support _ _ fun ke hke =>
      Finset.sum_eq_zero fun a _ => if_neg fun h => hke (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
  change ∑ ke : (↥(Sᶜ) → Fin 3) × Fin 3, negPLogP (∑ a : Fin 6, if f a = ke then psi14Weights a else 0) = ent14 L
  rw [hsupp, sum_image_ent14 f reps hnd
    (fun a => by obtain ⟨r, hr, h⟩ := himg a; exact ⟨r, hr, (hiff a r).mpr h⟩)
    (fun r₁ hr₁ r₂ hr₂ h => hinj r₁ hr₁ r₂ hr₂ ((hiff r₁ r₂).mp h))]
  rw [← hL]
  exact congrArg ent14 (List.map_congr_left fun r _ => Finset.sum_congr rfl fun a _ => by simp only [hiff a r])

/-- **Proposition 2(3) native `FourPartyState` match for $|\Psi_{14}\rangle$ (`MATCH`):**
    On the concrete `FourPartyState 3` `psi14FourPartyState`, with purifier $B = 1$ and
    $(C, E; A, D) = (2, 4; 0, 3)$ in place of $(A, B; C, D)$,
    $\mathrm{Ing}(C, E; A, D) = -\log_2(8/7) < 0$, $F_3 = F_4 = -2\log_2(8/7) < 0$,
    and `quantumEntropyVec psi14FourPartyState` lies OUTSIDE $\Sigma_4^{\mathrm{stab}+\Gamma_4}$. -/
theorem psi14_fourPartyState_outside_stab_gamma4_hull (G : Gamma4ExtremeRays) :
    let h := quantumEntropyVec psi14FourPartyState
    let π : Equiv.Perm (Fin 5) :=
      { toFun := ![2, 4, 0, 3, 1]
        invFun := ![2, 4, 0, 3, 1]
        left_inv := by decide
        right_inv := by decide }
    ingletonOf (permAct4 π h) = -log2 (8 / 7) ∧
    F3 (permAct4 π h) = -2 * log2 (8 / 7) ∧
    F4 (permAct4 π h) = -2 * log2 (8 / 7) ∧
    ¬ InStabGamma4Hull h := by
  dsimp only
  set h := quantumEntropyVec psi14FourPartyState
  let π : Equiv.Perm (Fin 5) :=
    { toFun := ![2, 4, 0, 3, 1]
      invFun := ![2, 4, 0, 3, 1]
      left_inv := by decide
      right_inv := by decide }
  have hA : h {0} = ent14 [6, 4, 4] :=
    psi14_ent_le2 {0} (by decide) [0, 1, 2] (by decide) (by decide) (by decide) [6, 4, 4] (by decide)
  have hB : h {1} = ent14 [6, 6, 2] :=
    psi14_ent_le2 {1} (by decide) [0, 2, 4] (by decide) (by decide) (by decide) [6, 6, 2] (by decide)
  have hC : h {2} = ent14 [8, 3, 3] :=
    psi14_ent_le2 {2} (by decide) [0, 1, 2] (by decide) (by decide) (by decide) [8, 3, 3] (by decide)
  have hD : h {3} = ent14 [7, 7] :=
    psi14_ent_le2 {3} (by decide) [0, 1] (by decide) (by decide) (by decide) [7, 7] (by decide)
  have hE : h {0, 1, 2, 3} = ent14 [7, 7] :=
    psi14_ent_ge3 {0, 1, 2, 3} (by decide) [0, 1] (by decide) (by decide) (by decide) [7, 7] (by decide)
  have hAB : h {0, 1} = ent14 [3, 3, 3, 3, 1, 1] :=
    psi14_ent_le2 {0, 1} (by decide) [0, 1, 2, 3, 4, 5] (by decide) (by decide) (by decide) [3, 3, 3, 3, 1, 1] (by decide)
  have hAC : h {0, 2} = ent14 [6, 3, 3, 1, 1] :=
    psi14_ent_le2 {0, 2} (by decide) [0, 1, 2, 4, 5] (by decide) (by decide) (by decide) [6, 3, 3, 1, 1] (by decide)
  have hAD : h {0, 3} = ent14 [3, 3, 3, 3, 1, 1] :=
    psi14_ent_le2 {0, 3} (by decide) [0, 1, 2, 3, 4, 5] (by decide) (by decide) (by decide) [3, 3, 3, 3, 1, 1] (by decide)
  have hBD : h {1, 3} = ent14 [3, 3, 3, 3, 1, 1] :=
    psi14_ent_le2 {1, 3} (by decide) [0, 1, 2, 3, 4, 5] (by decide) (by decide) (by decide) [3, 3, 3, 3, 1, 1] (by decide)
  have hCD : h {2, 3} = ent14 [4, 4, 3, 3] :=
    psi14_ent_le2 {2, 3} (by decide) [0, 3, 1, 2] (by decide) (by decide) (by decide) [4, 4, 3, 3] (by decide)
  have hAE : h {1, 2, 3} = ent14 [4, 4, 3, 3] :=
    psi14_ent_ge3 {1, 2, 3} (by decide) [2, 1, 0, 3] (by decide) (by decide) (by decide) [4, 4, 3, 3] (by decide)
  have hBE : h {0, 2, 3} = ent14 [3, 3, 3, 3, 1, 1] :=
    psi14_ent_ge3 {0, 2, 3} (by decide) [0, 1, 2, 3, 4, 5] (by decide) (by decide) (by decide) [3, 3, 3, 3, 1, 1] (by decide)
  have hCE : h {0, 1, 3} = ent14 [4, 4, 3, 3] :=
    psi14_ent_ge3 {0, 1, 3} (by decide) [0, 3, 1, 2] (by decide) (by decide) (by decide) [4, 4, 3, 3] (by decide)
  have hDE : h {0, 1, 2} = ent14 [6, 6, 1, 1] :=
    psi14_ent_ge3 {0, 1, 2} (by decide) [0, 1, 4, 5] (by decide) (by decide) (by decide) [6, 6, 1, 1] (by decide)
  -- Express fivePartyExt (permAct4 π h) in terms of h
  have hp5 : ∀ T : Finset (Fin 5), fivePartyExt (permAct4 π h) T = fivePartyExt h (T.image π) :=
    fivePartyExt_permAct4 π h
  have eA : fivePartyExt h {0} = h {0} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have eB : fivePartyExt h {1} = h {1} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have eC : fivePartyExt h {2} = h {2} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have eD : fivePartyExt h {3} = h {3} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have eE : fivePartyExt h {4} = h {0, 1, 2, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have eAC : fivePartyExt h {2, 0} = h {0, 2} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have eAD : fivePartyExt h {0, 3} = h {0, 3} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have eAE : fivePartyExt h {4, 0} = h {1, 2, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have eBD : fivePartyExt h {1, 3} = h {1, 3} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have eBE : fivePartyExt h {1, 4} = h {0, 2, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have eCD : fivePartyExt h {2, 3} = h {2, 3} := fivePartyExt_of_not_mem h (by decide) (by decide)
  have eCE : fivePartyExt h {2, 4} = h {0, 1, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have eDE : fivePartyExt h {4, 3} = h {0, 1, 2} := fivePartyExt_of_mem h (by decide) (by decide)
  have eCEA : fivePartyExt h {2, 4, 0} = h {1, 3} := fivePartyExt_of_mem h (by decide) (by decide)
  have eCED : fivePartyExt h {2, 4, 3} = h {0, 1} := fivePartyExt_of_mem h (by decide) (by decide)
  have hI : ingletonOf (permAct4 π h) = -log2 (8 / 7) := by
    rw [ingletonOf_permAct4]
    have hπ0 : π 0 = 2 := rfl
    have hπ1 : π 1 = 4 := rfl
    have hπ2 : π 2 = 0 := rfl
    have hπ3 : π 3 = 3 := rfl
    rw [hπ0, hπ1, hπ2, hπ3]
    unfold ingleton5; dsimp only
    rw [eA, eC, eD, eE, eAC, eAD, eAE, eCD, eCE, eDE, eCEA, eCED,
        hA, hC, hD, hE, hAB, hAC, hAD, hBD, hCD, hAE, hCE, hDE]
    exact psi14_witness.1
  have hing_eq : ingleton5 (permAct4 π h) 0 1 2 3 = ingletonOf (permAct4 π h) := by
    have := ingletonOf_permAct4 1 (permAct4 π h)
    have hp1 : permAct4 1 (permAct4 π h) = permAct4 π h := by
      rw [permAct4_comp, mul_one]
    rw [hp1] at this; exact this.symm
  have hF3 : F3 (permAct4 π h) = -2 * log2 (8 / 7) := by
    unfold F3; dsimp only
    rw [hing_eq, hI, hp5 {1}, hp5 {4}, hp5 {1, 4}]
    have im1 : ({1} : Finset (Fin 5)).image π = {4} := by decide
    have im4 : ({4} : Finset (Fin 5)).image π = {1} := by decide
    have im14 : ({1, 4} : Finset (Fin 5)).image π = {1, 4} := by decide
    rw [im1, im4, im14, eE, eB, eBE, hE, hB, hBE]
    linarith [psi14_witness.2.2.1]
  have hF4 : F4 (permAct4 π h) = -2 * log2 (8 / 7) := by
    unfold F4; dsimp only
    rw [hing_eq, hI, hp5 {3}, hp5 {4}, hp5 {3, 4}]
    have im3 : ({3} : Finset (Fin 5)).image π = {3} := by decide
    have im4 : ({4} : Finset (Fin 5)).image π = {1} := by decide
    have im34 : ({3, 4} : Finset (Fin 5)).image π = {1, 3} := by decide
    rw [im3, im4, im34, eD, eB, eBD, hD, hB, hBD]
    linarith [psi14_witness.2.2.2.1]
  refine ⟨hI, hF3, hF4, fun hmem => ?_⟩
  have hnn := (F1_to_F4_nonneg_on_stab_gamma4_hull G hmem π).2.2.1
  have hneg : -2 * log2 (8 / 7) < 0 := by linarith [psi14_witness.1, psi14_witness.2.1]
  linarith

end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
