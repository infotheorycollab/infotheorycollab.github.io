import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Bridge.ContinuityAndShearer

/-! Random variables on a finite sample space and their entropies.

A random variable is a function `f : Ω → α` on a finite sample space with law `P : ProbDist Ω`;
`ent P f` is the Shannon entropy (bits) of its law `P.map f`. All entropic quantities used for
Theorem 1 of the paper are linear combinations of such entropies. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {Ω : Type*} [Fintype Ω]

/-- Entropy (bits) of the random variable `f` under the law `P`. -/
def ent (P : ProbDist Ω) {α : Type*} [Fintype α] (f : Ω → α) : ℝ :=
  shannonEntropy (P.map f)

lemma probDist_ext_cdpd {ι : Type*} [Fintype ι] {P Q : ProbDist ι}
    (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P; cases Q; congr; funext x; exact h x

lemma ent_nonneg (P : ProbDist Ω) {α : Type*} [Fintype α] (f : Ω → α) : 0 ≤ ent P f :=
  shannonEntropy_nonneg _

/-- A function of a random variable has no more entropy. -/
lemma ent_le_of_eq_comp (P : ProbDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (A : Ω → α) (B : Ω → β) (g : β → α) (h : ∀ ω, A ω = g (B ω)) : ent P A ≤ ent P B := by
  have hA : A = g ∘ B := funext h
  unfold ent
  rw [hA, ← map_comp_eq]
  exact shannonEntropy_map_le g _

/-- Mutually determined random variables have equal entropy. -/
lemma ent_congr (P : ProbDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (A : Ω → α) (B : Ω → β) (g : β → α) (g' : α → β) (h : ∀ ω, A ω = g (B ω))
    (h' : ∀ ω, B ω = g' (A ω)) : ent P A = ent P B :=
  le_antisymm (ent_le_of_eq_comp P A B g h) (ent_le_of_eq_comp P B A g' h')

/-- Injective relabelling preserves entropy. -/
lemma ent_comp_injective (P : ProbDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (A : Ω → α) (g : α → β) (hg : Function.Injective g) :
    ent P (fun ω => g (A ω)) = ent P A := by
  unfold ent
  have : (fun ω => g (A ω)) = g ∘ A := rfl
  rw [this, ← map_comp_eq]
  exact shannonEntropy_map_injective _ hg

/-- Pushforwards agree when the maps agree on the support. -/
lemma map_congr_supp (P : ProbDist Ω) {α : Type*} [Fintype α] (f f' : Ω → α)
    (h : ∀ ω, P.pmf ω ≠ 0 → f ω = f' ω) : P.map f = P.map f' := by
  classical
  apply probDist_ext_cdpd
  intro a
  unfold ProbDist.map
  dsimp only
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : P.pmf ω = 0
  · simp [hω]
  · rw [h ω hω]

lemma ent_congr_supp (P : ProbDist Ω) {α : Type*} [Fintype α] (f f' : Ω → α)
    (h : ∀ ω, P.pmf ω ≠ 0 → f ω = f' ω) : ent P f = ent P f' := by
  unfold ent; rw [map_congr_supp P f f' h]

/-- A random variable that is a.s. a function of `B` adds no entropy to `B`. -/
lemma ent_pair_eq_of_det_supp (P : ProbDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (A : Ω → α) (B : Ω → β) (g : β → α) (h : ∀ ω, P.pmf ω ≠ 0 → A ω = g (B ω)) :
    ent P (fun ω => (A ω, B ω)) = ent P B := by
  rw [ent_congr_supp P (fun ω => (A ω, B ω)) (fun ω => (g (B ω), B ω))
    (fun ω hω => by rw [h ω hω])]
  exact ent_congr P _ B (fun b => (g b, b)) (fun p => p.2) (fun _ => rfl) (fun _ => rfl)

/-- Core `condMutualInfo` of a pushforward, in entropies. -/
lemma condMutualInfo_map (P : ProbDist Ω) {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    condMutualInfo (P.map fun ω => (A ω, B ω, C ω)) =
      ent P (fun ω => (A ω, C ω)) + ent P (fun ω => (B ω, C ω))
        - ent P (fun ω => (A ω, B ω, C ω)) - ent P C := by
  unfold condMutualInfo ent
  simp only [map_comp_eq]
  rfl

/-- Core `condEntropy` of a pushforward, in entropies. -/
lemma condEntropy_map (P : ProbDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (A : Ω → α) (B : Ω → β) :
    condEntropy (P.map fun ω => (A ω, B ω)) = ent P (fun ω => (A ω, B ω)) - ent P B := by
  unfold condEntropy ent
  congr 2
  apply probDist_ext_cdpd
  intro b
  classical
  unfold ProbDist.snd ProbDist.map
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (A ω)]
  · by_cases hb : B ω = b <;> simp [hb]
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Submodularity: `H(A,B,C) + H(C) ≤ H(A,C) + H(B,C)`. -/
lemma ent_submod (P : ProbDist Ω) {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    ent P (fun ω => (A ω, B ω, C ω)) + ent P C ≤
      ent P (fun ω => (A ω, C ω)) + ent P (fun ω => (B ω, C ω)) := by
  have h := condMutualInfo_nonneg (P.map fun ω => (A ω, B ω, C ω))
  rw [condMutualInfo_map] at h
  linarith

/-- `H(B) ≤ H(A, B)`. -/
lemma ent_le_pair (P : ProbDist Ω) {α β : Type*} [Fintype α] [Fintype β]
    (A : Ω → α) (B : Ω → β) : ent P B ≤ ent P (fun ω => (A ω, B ω)) :=
  ent_le_of_eq_comp P B _ Prod.snd (fun _ => rfl)

/-- Conditioning reduces entropy: `H(A | B, C) ≤ H(A | C)`. -/
lemma ent_cond_mono (P : ProbDist Ω) {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    ent P (fun ω => (A ω, B ω, C ω)) - ent P (fun ω => (B ω, C ω)) ≤
      ent P (fun ω => (A ω, C ω)) - ent P C := by
  linarith [ent_submod P A B C]

/-- A constant random variable has zero entropy. -/
lemma ent_const (P : ProbDist Ω) {α : Type*} [Fintype α] (a : α) :
    ent P (fun _ => a) = 0 := by
  have h1 : ent P (fun _ => a) ≤ ent P (fun _ => ()) :=
    ent_le_of_eq_comp P _ (fun _ => ()) (fun _ => a) (fun _ => rfl)
  have h2 : ent P (fun _ : Ω => ()) = 0 := by
    unfold ent
    exact le_antisymm
      (by
        have := shannonEntropy_le_log2_card (P.map fun _ : Ω => ())
        simpa [log2] using this)
      (shannonEntropy_nonneg _)
  linarith [ent_nonneg P (fun _ => a)]

/-! ### Products of independent coordinates -/

lemma piProdDist_map {n : ℕ} {γ δ : Type*} [Fintype γ] [Fintype δ] (Q : Fin n → ProbDist γ)
    (g : Fin n → γ → δ) :
    (piProdDist Q).map (fun z j => g j (z j)) = piProdDist (fun j => (Q j).map (g j)) := by
  classical
  apply probDist_ext_cdpd
  intro w
  unfold ProbDist.map piProdDist
  dsimp only
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_ite_zero]
  by_cases hz : (fun j => g j (z j)) = w
  · subst hz; simp
  · have : ¬ ∀ i ∈ (Finset.univ : Finset (Fin n)), g i (z i) = w i := by
      intro hall; exact hz (funext fun i => hall i (Finset.mem_univ i))
    rw [if_neg hz, if_neg this]

/-- Mutual independence of a family of random variables (joint law = product of marginals). -/
def IndepFamily (P : ProbDist Ω) {n : ℕ} {γ : Type*} [Fintype γ] (Z : Fin n → Ω → γ) : Prop :=
  P.map (fun ω j => Z j ω) = piProdDist (fun j => P.map (Z j))

/-- Entropy of coordinatewise functions of independent coordinates is additive. -/
lemma ent_indep_sum (P : ProbDist Ω) {n : ℕ} {γ δ : Type*} [Fintype γ] [Fintype δ]
    (Z : Fin n → Ω → γ) (hZ : IndepFamily P Z) (g : Fin n → γ → δ) :
    ent P (fun ω j => g j (Z j ω)) = ∑ j, ent P (fun ω => g j (Z j ω)) := by
  have h1 : P.map (fun ω j => g j (Z j ω)) =
      (P.map (fun ω j => Z j ω)).map (fun z j => g j (z j)) := by
    rw [map_comp_eq]; rfl
  unfold ent
  rw [h1, hZ, piProdDist_map, shannonEntropy_piProdDist]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_comp_eq]; rfl

/-! ### Mixtures with a visible label -/

lemma negPLogP_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negPLogP (x * y) = y * negPLogP x + x * negPLogP y := by
  rcases hx.eq_or_lt with hx0 | hxp
  · subst hx0; simp [negPLogP]
  rcases hy.eq_or_lt with hy0 | hyp
  · subst hy0; simp [negPLogP]
  have hxy : 0 < x * y := mul_pos hxp hyp
  simp only [negPLogP, if_neg (not_le.mpr hxy), if_neg (not_le.mpr hxp), if_neg (not_le.mpr hyp)]
  rw [log2_mul_pos hxp hyp]
  ring

/-- Entropy of `(J, R_J)` for a label `J ~ w` independent of `ω ~ P`:
`H(J, R_J) = H(w) + ∑_j w_j H(R_j)`. -/
lemma ent_label_mixture {ι : Type*} [Fintype ι] (w : ProbDist ι) (P : ProbDist Ω)
    {ρ : Type*} [Fintype ρ] (R : ι → Ω → ρ) :
    ent (w.prod P) (fun x => (x.1, R x.1 x.2)) =
      shannonEntropy w + ∑ j, w.pmf j * ent P (R j) := by
  classical
  have hpmf : ∀ j r, ((w.prod P).map (fun x => (x.1, R x.1 x.2))).pmf (j, r) =
      w.pmf j * (P.map (R j)).pmf r := by
    intro j r
    unfold ProbDist.map ProbDist.prod
    dsimp only
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : R j ω = r <;> simp [h]
    · intro j' _ hj
      refine Finset.sum_eq_zero fun ω _ => ?_
      simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold ent shannonEntropy
  rw [Fintype.sum_prod_type]
  simp_rw [hpmf]
  simp_rw [negPLogP_mul (w.nonneg _) ((P.map _).nonneg _), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, (P.map _).sum_one, one_mul]

/-- If every component has the same law `ν`, the mixture without label has law `ν`. -/
lemma map_mixture_of_const {ι : Type*} [Fintype ι] (w : ProbDist ι) (P : ProbDist Ω)
    {ρ : Type*} [Fintype ρ] (R : ι → Ω → ρ) (ν : ProbDist ρ) (h : ∀ j, P.map (R j) = ν) :
    (w.prod P).map (fun x => R x.1 x.2) = ν := by
  classical
  apply probDist_ext_cdpd
  intro r
  have hj : ∀ j, ∑ ω, (if R j ω = r then P.pmf ω else 0) = ν.pmf r := by
    intro j; rw [← h j]; rfl
  unfold ProbDist.map ProbDist.prod
  dsimp only
  rw [Fintype.sum_prod_type]
  calc ∑ j, ∑ ω, (if R j ω = r then w.pmf j * P.pmf ω else 0)
      = ∑ j, w.pmf j * ∑ ω, (if R j ω = r then P.pmf ω else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hr : R j ω = r <;> simp [hr]
    _ = ν.pmf r := by simp_rw [hj, ← Finset.sum_mul, w.sum_one, one_mul]

/-! ### A bit that is silent off an event -/

lemma negPLogP_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP a + negPLogP b - negPLogP (a + b) ≤ a + b := by
  rcases (add_nonneg ha hb).eq_or_lt with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0; simp [negPLogP]
  set s := a + b with hsdef
  have hx : 0 ≤ a / s := div_nonneg ha hs.le
  have hy : 0 ≤ b / s := div_nonneg hb hs.le
  have hab : b / s = 1 - a / s := by field_simp; linarith
  have e1 : negPLogP a = (a / s) * negPLogP s + s * negPLogP (a / s) := by
    rw [← negPLogP_mul hs.le hx]; congr 1; field_simp
  have e2 : negPLogP b = (b / s) * negPLogP s + s * negPLogP (b / s) := by
    rw [← negPLogP_mul hs.le hy]; congr 1; field_simp
  have hbin : negPLogP (a / s) + negPLogP (b / s) ≤ 1 := by
    rw [hab]
    have := InfoTheory.Known.binaryEntropy_le_one hx (by rw [div_le_one hs]; linarith)
    simpa [binaryEntropy] using this
  have hsum : (a / s) * negPLogP s + (b / s) * negPLogP s = negPLogP s := by
    rw [← add_mul, ← add_div]; rw [div_self hs.ne']; ring
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left hbin hs.le]

/-- If `M = false` whenever `A = false`, then `H(M | A) ≤ P(A = true)`. -/
lemma ent_bit_cond_le (P : ProbDist Ω) (M A : Ω → Bool) (h : ∀ ω, A ω = false → M ω = false) :
    ent P (fun ω => (M ω, A ω)) - ent P A ≤ (P.map A).pmf true := by
  classical
  set Q := P.map (fun ω => (M ω, A ω)) with hQ
  have hsnd : P.map A = Q.map Prod.snd := by rw [hQ, map_comp_eq]; rfl
  have hpmfA : ∀ b, (P.map A).pmf b = Q.pmf (false, b) + Q.pmf (true, b) := by
    intro b
    rw [hsnd]
    unfold ProbDist.map
    dsimp only
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    cases b <;> simp <;> ring
  have h10 : Q.pmf (true, false) = 0 := by
    rw [hQ]; unfold ProbDist.map; dsimp only
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hA : A ω = false
    · simp [h ω hA]
    · simp [hA]
  have hentQ : ent P (fun ω => (M ω, A ω)) =
      negPLogP (Q.pmf (false, false)) + negPLogP (Q.pmf (false, true)) +
        (negPLogP (Q.pmf (true, false)) + negPLogP (Q.pmf (true, true))) := by
    unfold ent shannonEntropy
    rw [← hQ, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    ring
  have hentA : ent P A = negPLogP ((P.map A).pmf false) + negPLogP ((P.map A).pmf true) := by
    unfold ent shannonEntropy
    rw [Fintype.sum_bool]; ring
  rw [hentQ, hentA, hpmfA, hpmfA, h10]
  simp only [negPLogP_zero, add_zero, zero_add]
  have := negPLogP_add_le (Q.nonneg (false, true)) (Q.nonneg (true, true))
  linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
