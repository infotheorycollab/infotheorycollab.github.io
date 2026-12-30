import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.RV

/-! Entropies under a mixture with a visible label, used for the slot-split convexity of
Theorem 2, Part 1. The sample space is `ι × Ω'` with law `w ⊗ P'`; when the label `ι` can be
read off a random variable, its entropy splits as `H(w) + ∑_j w_j H(· | branch j)`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

/-- The Bernoulli law on `Bool` with `P(true) = θ`. -/
def bern (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ProbDist Bool where
  pmf := fun q => if q then θ else 1 - θ
  nonneg := fun q => by cases q <;> simp [h0, h1]
  sum_one := by simp [Fintype.sum_bool]

/-- A probability law forces a nonempty sample space. -/
lemma nonempty_of_probDist {Ω : Type} [Fintype Ω] (P : ProbDist Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := P.sum_one
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

variable {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂]

lemma map_prod_fst (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂) {α : Type} [Fintype α] (g : Ω₁ → α) :
    (P₁.prod P₂).map (fun ω => g ω.1) = P₁.map g := by
  classical
  apply probDist_ext_cdpd
  intro a
  unfold ProbDist.map ProbDist.prod
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  by_cases h : g ω₁ = a
  · simp [h, ← Finset.mul_sum, P₂.sum_one]
  · simp [h]

lemma map_prod_snd (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂) {α : Type} [Fintype α] (g : Ω₂ → α) :
    (P₁.prod P₂).map (fun ω => g ω.2) = P₂.map g := by
  classical
  apply probDist_ext_cdpd
  intro a
  unfold ProbDist.map ProbDist.prod
  dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  by_cases h : g ω₂ = a
  · simp [h, ← Finset.sum_mul, P₁.sum_one]
  · simp [h]

lemma ent_prod_fst (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂) {α : Type} [Fintype α] (g : Ω₁ → α) :
    ent (P₁.prod P₂) (fun ω => g ω.1) = ent P₁ g := by
  unfold ent; rw [map_prod_fst]

lemma ent_prod_snd (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂) {α : Type} [Fintype α] (g : Ω₂ → α) :
    ent (P₁.prod P₂) (fun ω => g ω.2) = ent P₂ g := by
  unfold ent; rw [map_prod_snd]

variable {ι Ω' : Type} [Fintype ι] [Fintype Ω'] (w : ProbDist ι) (P' : ProbDist Ω')

/-- Entropy of a random variable that reveals the label. -/
lemma ent_label {γ : Type} [Fintype γ] (G : ι × Ω' → γ) (d : γ → ι) (hd : ∀ x, d (G x) = x.1) :
    ent (w.prod P') G = shannonEntropy w + ∑ j, w.pmf j * ent P' (fun ω => G (j, ω)) := by
  rw [ent_congr (w.prod P') G (fun x => (x.1, G (x.1, x.2))) (fun z => z.2) (fun z => (d z, z))
    (fun _ => rfl) (fun x => by rw [hd])]
  exact ent_label_mixture w P' (fun j ω => G (j, ω))

/-- Entropy of a random variable whose law does not depend on the label. -/
lemma ent_label_const {γ : Type} [Fintype γ] (G : ι × Ω' → γ) (ν : ProbDist γ)
    (hν : ∀ j, P'.map (fun ω => G (j, ω)) = ν) :
    ent (w.prod P') G = ∑ j, w.pmf j * ent P' (fun ω => G (j, ω)) := by
  have h1 : ent (w.prod P') G = shannonEntropy ν := by
    unfold ent
    exact congrArg shannonEntropy (map_mixture_of_const w P' (fun j ω => G (j, ω)) ν hν)
  have h2 : ∀ j, ent P' (fun ω => G (j, ω)) = shannonEntropy ν := fun j => by
    unfold ent; rw [hν j]
  rw [h1]; simp_rw [h2, ← Finset.sum_mul, w.sum_one, one_mul]

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- `I(A; B | C)` splits over the label when `C` reveals it. -/
lemma cmi_label (A : ι × Ω' → α) (B : ι × Ω' → β) (C : ι × Ω' → γ) (d : γ → ι)
    (hd : ∀ x, d (C x) = x.1) :
    condMutualInfo ((w.prod P').map fun x => (A x, B x, C x)) =
      ∑ j, w.pmf j * condMutualInfo (P'.map fun ω => (A (j, ω), B (j, ω), C (j, ω))) := by
  rw [condMutualInfo_map]
  simp_rw [condMutualInfo_map]
  rw [ent_label w P' (fun x => (A x, C x)) (fun z => d z.2) (fun x => hd x),
    ent_label w P' (fun x => (B x, C x)) (fun z => d z.2) (fun x => hd x),
    ent_label w P' (fun x => (A x, B x, C x)) (fun z => d z.2.2) (fun x => hd x),
    ent_label w P' C d hd]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- `I(A; B | C)` splits over the label when `B` reveals it and the laws of `(A, C)` and `C`
do not depend on the label. -/
lemma cmi_label_B (A : ι × Ω' → α) (B : ι × Ω' → β) (C : ι × Ω' → γ) (d : β → ι)
    (hd : ∀ x, d (B x) = x.1) (νAC : ProbDist (α × γ)) (νC : ProbDist γ)
    (hAC : ∀ j, P'.map (fun ω => (A (j, ω), C (j, ω))) = νAC)
    (hC : ∀ j, P'.map (fun ω => C (j, ω)) = νC) :
    condMutualInfo ((w.prod P').map fun x => (A x, B x, C x)) =
      ∑ j, w.pmf j * condMutualInfo (P'.map fun ω => (A (j, ω), B (j, ω), C (j, ω))) := by
  rw [condMutualInfo_map]
  simp_rw [condMutualInfo_map]
  rw [ent_label_const w P' (fun x => (A x, C x)) νAC hAC,
    ent_label w P' (fun x => (B x, C x)) (fun z => d z.1) (fun x => hd x),
    ent_label w P' (fun x => (A x, B x, C x)) (fun z => d z.2.1) (fun x => hd x),
    ent_label_const w P' C νC hC]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- `H(A | C)` splits over the label when `C` reveals it. -/
lemma condEntropy_label (A : ι × Ω' → α) (C : ι × Ω' → γ) (d : γ → ι)
    (hd : ∀ x, d (C x) = x.1) :
    condEntropy ((w.prod P').map fun x => (A x, C x)) =
      ∑ j, w.pmf j * condEntropy (P'.map fun ω => (A (j, ω), C (j, ω))) := by
  rw [condEntropy_map]
  simp_rw [condEntropy_map]
  rw [ent_label w P' (fun x => (A x, C x)) (fun z => d z.2) (fun x => hd x), ent_label w P' C d hd]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

variable {Ω : Type} [Fintype Ω]

/-- `I(A; B | C)` is invariant under injective relabelling of each variable. -/
lemma cmi_relabel (P : ProbDist Ω) {α' β' γ' : Type} [Fintype α'] [Fintype β'] [Fintype γ']
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) (eA : α → α') (eB : β → β') (eC : γ → γ')
    (hA : Function.Injective eA) (hB : Function.Injective eB) (hC : Function.Injective eC) :
    condMutualInfo (P.map fun ω => (eA (A ω), eB (B ω), eC (C ω))) =
      condMutualInfo (P.map fun ω => (A ω, B ω, C ω)) := by
  rw [condMutualInfo_map, condMutualInfo_map]
  rw [← ent_comp_injective P (fun ω => (A ω, C ω)) (Prod.map eA eC) (hA.prodMap hC),
    ← ent_comp_injective P (fun ω => (B ω, C ω)) (Prod.map eB eC) (hB.prodMap hC),
    ← ent_comp_injective P (fun ω => (A ω, B ω, C ω)) (Prod.map eA (Prod.map eB eC))
      (hA.prodMap (hB.prodMap hC)),
    ← ent_comp_injective P C eC hC]
  rfl

/-- `H(A | C)` is invariant under injective relabelling of each variable. -/
lemma condEntropy_relabel (P : ProbDist Ω) {α' γ' : Type} [Fintype α'] [Fintype γ']
    (A : Ω → α) (C : Ω → γ) (eA : α → α') (eC : γ → γ')
    (hA : Function.Injective eA) (hC : Function.Injective eC) :
    condEntropy (P.map fun ω => (eA (A ω), eC (C ω))) = condEntropy (P.map fun ω => (A ω, C ω)) := by
  rw [condEntropy_map, condEntropy_map]
  rw [← ent_comp_injective P (fun ω => (A ω, C ω)) (Prod.map eA eC) (hA.prodMap hC),
    ← ent_comp_injective P C eC hC]
  rfl

/-- `I(A; b | C) = 0` for a constant `b`. -/
lemma cmi_const (P : ProbDist Ω) (A : Ω → α) (b : β) (C : Ω → γ) :
    condMutualInfo (P.map fun ω => (A ω, b, C ω)) = 0 := by
  rw [condMutualInfo_map]
  rw [ent_congr P (fun ω => (b, C ω)) C (fun c => (b, c)) Prod.snd (fun _ => rfl) (fun _ => rfl),
    ent_congr P (fun ω => (A ω, b, C ω)) (fun ω => (A ω, C ω)) (fun z => (z.1, b, z.2))
      (fun z => (z.1, z.2.2)) (fun _ => rfl) (fun _ => rfl)]
  ring

/-- `I(A; B | C)` computed on a product space through the first factor. -/
lemma cmi_prod_fst (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂) (A : Ω₁ → α) (B : Ω₁ → β) (C : Ω₁ → γ) :
    condMutualInfo ((P₁.prod P₂).map fun ω => (A ω.1, B ω.1, C ω.1)) =
      condMutualInfo (P₁.map fun ω => (A ω, B ω, C ω)) := by
  rw [map_prod_fst P₁ P₂ (fun ω => (A ω, B ω, C ω))]

lemma cmi_prod_snd (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂) (A : Ω₂ → α) (B : Ω₂ → β) (C : Ω₂ → γ) :
    condMutualInfo ((P₁.prod P₂).map fun ω => (A ω.2, B ω.2, C ω.2)) =
      condMutualInfo (P₂.map fun ω => (A ω, B ω, C ω)) := by
  rw [map_prod_snd P₁ P₂ (fun ω => (A ω, B ω, C ω))]

lemma condEntropy_prod_fst (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂) (A : Ω₁ → α) (C : Ω₁ → γ) :
    condEntropy ((P₁.prod P₂).map fun ω => (A ω.1, C ω.1)) = condEntropy (P₁.map fun ω => (A ω, C ω)) := by
  rw [map_prod_fst P₁ P₂ (fun ω => (A ω, C ω))]

lemma condEntropy_prod_snd (P₁ : ProbDist Ω₁) (P₂ : ProbDist Ω₂) (A : Ω₂ → α) (C : Ω₂ → γ) :
    condEntropy ((P₁.prod P₂).map fun ω => (A ω.2, C ω.2)) = condEntropy (P₂.map fun ω => (A ω, C ω)) := by
  rw [map_prod_snd P₁ P₂ (fun ω => (A ω, C ω))]

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
