import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.ContinuityAndShearer
import Mathlib.Topology.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Model and Entropy Calculus for Secure Aggregation with Groupwise Keys

Formalizes Definition 1 (`def:model`) of `main.tex`:
- Base-`q` Shannon entropy calculus on a finite probability space `(Ω, P)`
- Product distributions (`piDist`) and disjoint-coordinate (conditional) independence
- Conditional polymatroids and complement-conditioning polymatroids (for Drop-`i` / Keep-`i`)
- Hypergraphs, two-round secure aggregation schemes (`SecAggScheme`), achievable rate tuples,
  and capacity regions (`JointCapacityRegion`, `JointCommonCapacityRegion`, `CommCapacityRegion`)
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

/-! ### 1. Entropy Calculus on an Ambient Finite Probability Space -/

section AmbientEntropy

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Shannon entropy (in bits) of a random variable `f : Ω → α` under `P : ProbDist Ω`. -/
noncomputable def H2 (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  shannonEntropy (P.map f)

/-- Conditional Shannon entropy (in bits) `H(f | g) = H(f, g) - H(g)`. -/
noncomputable def H2Cond (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  H2 P (fun ω => (f ω, g ω)) - H2 P g

/-- Mutual information (in bits) `I(f; g) = H(f) + H(g) - H(f, g)`. -/
noncomputable def I2 (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  H2 P f + H2 P g - H2 P (fun ω => (f ω, g ω))

/-- Conditional mutual information (in bits) `I(f; g | h)`. -/
noncomputable def I2Cond (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) : ℝ :=
  H2 P (fun ω => (f ω, h ω)) + H2 P (fun ω => (g ω, h ω)) -
    H2 P (fun ω => (f ω, g ω, h ω)) - H2 P h

/-- Base-`q` entropy `H_q(f) = H_2(f) / log_2(q)`. -/
noncomputable def Hq (q : ℕ) (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  H2 P f / log2 q

/-- Base-`q` conditional entropy `H_q(f | g)`. -/
noncomputable def HqCond (q : ℕ) (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  H2Cond P f g / log2 q

/-- Base-`q` mutual information `I_q(f; g)`. -/
noncomputable def Iq (q : ℕ) (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  I2 P f g / log2 q

/-- Base-`q` conditional mutual information `I_q(f; g | h)`. -/
noncomputable def IqCond (q : ℕ) (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) : ℝ :=
  I2Cond P f g h / log2 q

lemma log2_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) : 0 < log2 q := by
  unfold log2
  have h1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  exact div_pos (Real.log_pos h1) (Real.log_pos (by norm_num))

lemma H2_nonneg (P : ProbDist Ω) (f : Ω → α) : 0 ≤ H2 P f :=
  shannonEntropy_nonneg (P.map f)

lemma H2_le_log2_card [Nonempty α] (P : ProbDist Ω) (f : Ω → α) :
    H2 P f ≤ log2 (Fintype.card α) :=
  shannonEntropy_le_log2_card (P.map f)

lemma H2_comp_le (P : ProbDist Ω) (f : Ω → α) (g : α → β) :
    H2 P (g ∘ f) ≤ H2 P f := by
  unfold H2
  rw [← map_comp_eq]
  exact shannonEntropy_map_le g (P.map f)

lemma H2_comp_equiv (P : ProbDist Ω) (f : Ω → α) (e : α ≃ β) :
    H2 P (e ∘ f) = H2 P f := by
  unfold H2
  rw [← map_comp_eq]
  exact shannonEntropy_map_equiv e (P.map f)

lemma H2_eq_of_bij (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (e : α ≃ β) (h : ∀ ω, e (f ω) = g ω) : H2 P f = H2 P g := by
  have hg : g = e ∘ f := funext fun ω => (h ω).symm
  rw [hg, H2_comp_equiv]

lemma H2_pair_comm (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    H2 P (fun ω => (f ω, g ω)) = H2 P (fun ω => (g ω, f ω)) :=
  H2_eq_of_bij P _ _ (Equiv.prodComm α β) (fun _ => rfl)

lemma H2_pair_assoc (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    H2 P (fun ω => ((f ω, g ω), h ω)) = H2 P (fun ω => (f ω, (g ω, h ω))) :=
  H2_eq_of_bij P _ _ (Equiv.prodAssoc α β γ) (fun _ => rfl)

lemma H2_pair_of_func (P : ProbDist Ω) (f : Ω → α) (φ : α → β) :
    H2 P (fun ω => (φ (f ω), f ω)) = H2 P f := by
  apply le_antisymm
  · exact H2_comp_le P f (fun a => (φ a, a))
  · exact H2_comp_le P (fun ω => (φ (f ω), f ω)) Prod.snd

lemma H2Cond_eq_condEntropy (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    H2Cond P f g = condEntropy (P.map (fun ω => (f ω, g ω))) := by
  unfold H2Cond H2 condEntropy
  congr 1
  have h1 : (P.map (fun ω => (f ω, g ω))).snd = P.map g := by
    classical
    unfold ProbDist.snd ProbDist.map
    congr; funext b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hgb : g ω = b
    · rw [Finset.sum_eq_single (f ω)]
      · simp [hgb]
      · intro a _ hne
        have : (f ω, g ω) ≠ (a, b) := fun h => hne (congrArg Prod.fst h).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hgb, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : (f ω, g ω) ≠ (a, b) := fun h => hgb (congrArg Prod.snd h)
      simp [this]
  rw [h1]

lemma H2Cond_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    0 ≤ H2Cond P f g := by
  rw [H2Cond_eq_condEntropy]
  exact condEntropy_nonneg _

lemma H2Cond_zero_of_func (P : ProbDist Ω) (f : Ω → α) (φ : α → β) :
    H2Cond P (φ ∘ f) f = 0 := by
  unfold H2Cond
  rw [show (fun ω => ((φ ∘ f) ω, f ω)) = (fun ω => (φ (f ω), f ω)) from rfl]
  rw [H2_pair_of_func, sub_self]

lemma H2Cond_chain (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    H2 P (fun ω => (f ω, g ω)) = H2 P g + H2Cond P f g := by
  unfold H2Cond; ring

lemma H2Cond_pair_left (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    H2Cond P (fun ω => (f ω, g ω)) h =
      H2Cond P g h + H2Cond P f (fun ω => (g ω, h ω)) := by
  unfold H2Cond
  rw [H2_pair_assoc]
  ring

lemma I2Cond_eq_condMutualInfo (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    I2Cond P f g h = condMutualInfo (P.map (fun ω => (f ω, g ω, h ω))) := by
  unfold I2Cond H2 condMutualInfo
  simp only [map_comp_eq]
  rfl

lemma I2Cond_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    0 ≤ I2Cond P f g h := by
  rw [I2Cond_eq_condMutualInfo]
  exact condMutualInfo_nonneg _

lemma I2Cond_eq_sub (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    I2Cond P f g h = H2Cond P f h - H2Cond P f (fun ω => (g ω, h ω)) := by
  unfold I2Cond H2Cond
  dsimp only
  ring

lemma I2Cond_comm (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    I2Cond P f g h = I2Cond P g f h := by
  unfold I2Cond
  have h1 : H2 P (fun ω => (f ω, g ω, h ω)) = H2 P (fun ω => (g ω, f ω, h ω)) :=
    H2_eq_of_bij P _ _
      { toFun := fun t => (t.2.1, t.1, t.2.2)
        invFun := fun t => (t.2.1, t.1, t.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      (fun _ => rfl)
  rw [h1]; ring

lemma H2Cond_le_of_pair_right (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    H2Cond P f (fun ω => (g ω, h ω)) ≤ H2Cond P f h := by
  have hi := I2Cond_nonneg P f g h
  rw [I2Cond_eq_sub] at hi
  linarith

lemma H2Cond_le (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    H2Cond P f g ≤ H2 P f := by
  have h1 := H2Cond_le_of_pair_right P f g (fun _ => ())
  have h2 : H2Cond P f (fun _ => ()) = H2 P f := by
    unfold H2Cond
    have hunit : H2 P (fun _ : Ω => ()) = 0 := by
      have hle := H2_le_log2_card P (fun _ : Ω => ())
      have hge := H2_nonneg P (fun _ : Ω => ())
      simp [log2] at hle
      linarith
    have hpair : H2 P (fun ω => (f ω, ())) = H2 P f :=
      H2_eq_of_bij P _ _ (Equiv.prodPUnit α) (fun _ => rfl)
    rw [hunit, hpair, sub_zero]
  have h3 : H2Cond P f (fun ω => (g ω, ())) = H2Cond P f g := by
    unfold H2Cond
    have ha : H2 P (fun ω => (f ω, (g ω, ()))) = H2 P (fun ω => (f ω, g ω)) :=
      H2_eq_of_bij P _ _
        { toFun := fun t => (t.1, t.2.1)
          invFun := fun t => (t.1, (t.2, ()))
          left_inv := fun ⟨_, _, ()⟩ => rfl
          right_inv := fun _ => rfl }
        (fun _ => rfl)
    have hb : H2 P (fun ω => (g ω, ())) = H2 P g :=
      H2_eq_of_bij P _ _ (Equiv.prodPUnit β) (fun _ => rfl)
    rw [ha, hb]
  linarith

lemma H2Cond_comp_left_le (P : ProbDist Ω) (f : Ω → α) (φ : α → δ) (g : Ω → β) :
    H2Cond P (φ ∘ f) g ≤ H2Cond P f g := by
  unfold H2Cond
  have h1 : H2 P (fun ω => (φ (f ω), g ω)) ≤ H2 P (fun ω => (f ω, g ω)) :=
    H2_comp_le P (fun ω => (f ω, g ω)) (fun p => (φ p.1, p.2))
  dsimp only [Function.comp_apply]
  linarith

lemma H2Cond_comp_right_le (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (φ : β → δ) :
    H2Cond P f g ≤ H2Cond P f (φ ∘ g) := by
  have h1 := H2Cond_le_of_pair_right P f g (φ ∘ g)
  have h2 : H2Cond P f (fun ω => (g ω, (φ ∘ g) ω)) = H2Cond P f g := by
    unfold H2Cond
    dsimp only [Function.comp_apply]
    have ha : H2 P (fun ω => (f ω, (g ω, φ (g ω)))) = H2 P (fun ω => (f ω, g ω)) := by
      apply le_antisymm
      · exact H2_comp_le P (fun ω => (f ω, g ω)) (fun p => (p.1, (p.2, φ p.2)))
      · exact H2_comp_le P (fun ω => (f ω, (g ω, φ (g ω)))) (fun p => (p.1, p.2.1))
    have hb : H2 P (fun ω => (g ω, φ (g ω))) = H2 P g := by
      rw [H2_pair_comm]; exact H2_pair_of_func P g φ
    rw [ha, hb]
  linarith

lemma H2Cond_subadd_pair (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    H2Cond P (fun ω => (f ω, g ω)) h ≤ H2Cond P f h + H2Cond P g h := by
  rw [H2Cond_pair_left]
  have := H2Cond_le_of_pair_right P f g h
  linarith

lemma H2Cond_eq_of_zero_cond (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (h0 : H2Cond P f h = 0) :
    H2Cond P (fun ω => (f ω, g ω)) h = H2Cond P g h := by
  have hle := H2Cond_le_of_pair_right P f g h
  have hge := H2Cond_nonneg P f (fun ω => (g ω, h ω))
  rw [H2Cond_pair_left]
  linarith

lemma H2Cond_drop_of_zero_cond (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (h0 : H2Cond P g h = 0) :
    H2Cond P f (fun ω => (g ω, h ω)) = H2Cond P f h := by
  have hchain := H2Cond_pair_left P f g h
  have hcomm : H2Cond P (fun ω => (f ω, g ω)) h = H2Cond P (fun ω => (g ω, f ω)) h := by
    unfold H2Cond
    have h1 : H2 P (fun ω => ((f ω, g ω), h ω)) = H2 P (fun ω => ((g ω, f ω), h ω)) :=
      H2_eq_of_bij P _ _
        { toFun := fun t => ((t.1.2, t.1.1), t.2)
          invFun := fun t => ((t.1.2, t.1.1), t.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        (fun _ => rfl)
    rw [h1]
  have h2 := H2Cond_eq_of_zero_cond P g f h h0
  linarith

lemma H2Cond_zero_of_trans (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (h1 : H2Cond P f (fun ω => (g ω, h ω)) = 0) (h2 : H2Cond P g h = 0) :
    H2Cond P f h = 0 := by
  have := H2Cond_drop_of_zero_cond P f g h h2
  linarith

lemma H2Cond_le_of_zero_pair (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (h0 : H2Cond P f (fun ω => (g ω, h ω)) = 0) :
    H2Cond P f h ≤ H2Cond P g h := by
  have hchain := H2Cond_pair_left P f g h
  have hge := H2Cond_nonneg P g (fun ω => (f ω, h ω))
  have hchain2 := H2Cond_pair_left P g f h
  have hcomm : H2Cond P (fun ω => (f ω, g ω)) h = H2Cond P (fun ω => (g ω, f ω)) h := by
    unfold H2Cond
    have : H2 P (fun ω => ((f ω, g ω), h ω)) = H2 P (fun ω => ((g ω, f ω), h ω)) :=
      H2_eq_of_bij P _ _
        { toFun := fun t => ((t.1.2, t.1.1), t.2)
          invFun := fun t => ((t.1.2, t.1.1), t.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        (fun _ => rfl)
    rw [this]
  linarith

/-- Uniform distribution entropy: `H_2(Unif(α)) = log_2 |α|`. -/
lemma shannonEntropy_uniform [Nonempty α] :
    shannonEntropy (ProbDist.uniform (α := α)) = log2 (Fintype.card α) := by
  unfold shannonEntropy ProbDist.uniform negPLogP
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_pos : 0 < (1 : ℝ) / (Fintype.card α : ℝ) := div_pos one_pos hcard_pos
  have hnotle : ¬ ((1 : ℝ) / (Fintype.card α : ℝ) ≤ 0) := not_le.mpr hinv_pos
  simp only [hnotle, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [log2_div_pos one_pos hcard_pos]
  simp only [log2, Real.log_one, zero_div, zero_sub]
  field_simp [ne_of_gt hcard_pos]

/-- Base-`q` entropy of a uniform `L`-vector over `F` (`|F| = q ≥ 2`) equals `L`. -/
lemma Hq_uniform_vec {F : Type*} [Fintype F] [Nonempty F] (hq : 2 ≤ Fintype.card F) (L : ℕ) :
    shannonEntropy (ProbDist.uniform (α := Fin L → F)) / log2 (Fintype.card F) = (L : ℝ) := by
  rw [shannonEntropy_uniform]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hpos : 0 < log2 (Fintype.card F) := log2_pos_of_two_le hq
  unfold log2 at hpos ⊢
  rw [Nat.cast_pow, Real.log_pow]
  field_simp [ne_of_gt (Real.log_pos (show (1 : ℝ) < Fintype.card F by exact_mod_cast (show 1 < Fintype.card F by omega)))]

/-- Base-`q` entropy of any `m`-vector over `F` (`|F| = q ≥ 2`) is at most `m`. -/
lemma Hq_vec_le {F : Type*} [Fintype F] [Nonempty F] (hq : 2 ≤ Fintype.card F) (m : ℕ)
    (P : ProbDist Ω) (f : Ω → Fin m → F) :
    Hq (Fintype.card F) P f ≤ (m : ℝ) := by
  unfold Hq
  have hpos : 0 < log2 (Fintype.card F) := log2_pos_of_two_le hq
  rw [div_le_iff₀ hpos]
  have hle := H2_le_log2_card P f
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hle
  have hlog : log2 ((Fintype.card F : ℝ) ^ m) = (m : ℝ) * log2 (Fintype.card F) := by
    unfold log2
    rw [Real.log_pow, mul_div_assoc]
  linarith

end AmbientEntropy

/-! ### 2. Conditional Polymatroids & Subadditivity over Finsets -/

section Polymatroids

variable {Ω γ : Type*} [Fintype Ω] [Fintype γ]

/-- Restriction of a dependent tuple `f : ∀ i : ι, Ω → α i` to a finset `S : Finset ι`. -/
def restrictTuple {ι : Type*} {α : ι → Type*} (f : ∀ i, Ω → α i) (S : Finset ι) (ω : Ω) :
    ∀ i : S, α i.1 :=
  fun i => f i.1 ω

lemma H2Cond_restrict_empty {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (f : ∀ i, Ω → α i) (g : Ω → γ) :
    H2Cond P (restrictTuple f ∅) g = 0 := by
  let u : ∀ i : (∅ : Finset ι), α i.1 := fun i => absurd i.2 (Finset.notMem_empty _)
  have hconst : restrictTuple f ∅ = (fun _ : γ => u) ∘ g := by
    funext ω i; exact absurd i.2 (Finset.notMem_empty _)
  rw [hconst]
  exact H2Cond_zero_of_func P g (fun _ => u)

lemma H2Cond_restrict_mono {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (f : ∀ i, Ω → α i) (g : Ω → γ) {S T : Finset ι} (hST : S ⊆ T) :
    H2Cond P (restrictTuple f S) g ≤ H2Cond P (restrictTuple f T) g := by
  let proj : (∀ i : T, α i.1) → (∀ i : S, α i.1) := fun x i => x ⟨i.1, hST i.2⟩
  have hcomp : restrictTuple f S = proj ∘ restrictTuple f T := rfl
  rw [hcomp]
  exact H2Cond_comp_left_le P (restrictTuple f T) proj g

lemma H2Cond_restrict_submod {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (f : ∀ i, Ω → α i) (g : Ω → γ) (S T : Finset ι) :
    H2Cond P (restrictTuple f (S ∪ T)) g + H2Cond P (restrictTuple f (S ∩ T)) g ≤
      H2Cond P (restrictTuple f S) g + H2Cond P (restrictTuple f T) g := by
  have hi := I2Cond_nonneg P (restrictTuple f S) (restrictTuple f T)
    (fun ω => (restrictTuple f (S ∩ T) ω, g ω))
  let φS : ((∀ i : ↥S, α i.1) × γ) →
      ((∀ i : ↥S, α i.1) × ((∀ i : ↥(S ∩ T), α i.1) × γ)) :=
    fun p => (p.1, (fun i => p.1 ⟨i.1, Finset.inter_subset_left i.2⟩, p.2))
  have hS : H2 P (fun ω => (restrictTuple f S ω, (restrictTuple f (S ∩ T) ω, g ω))) =
      H2 P (fun ω => (restrictTuple f S ω, g ω)) := by
    apply le_antisymm
    · exact H2_comp_le P (fun ω => (restrictTuple f S ω, g ω)) φS
    · exact H2_comp_le P (fun ω => (restrictTuple f S ω, (restrictTuple f (S ∩ T) ω, g ω)))
        (fun p => (p.1, p.2.2))
  let φT : ((∀ i : ↥T, α i.1) × γ) →
      ((∀ i : ↥T, α i.1) × ((∀ i : ↥(S ∩ T), α i.1) × γ)) :=
    fun p => (p.1, (fun i => p.1 ⟨i.1, Finset.inter_subset_right i.2⟩, p.2))
  have hT : H2 P (fun ω => (restrictTuple f T ω, (restrictTuple f (S ∩ T) ω, g ω))) =
      H2 P (fun ω => (restrictTuple f T ω, g ω)) := by
    apply le_antisymm
    · exact H2_comp_le P (fun ω => (restrictTuple f T ω, g ω)) φT
    · exact H2_comp_le P (fun ω => (restrictTuple f T ω, (restrictTuple f (S ∩ T) ω, g ω)))
        (fun p => (p.1, p.2.2))
  let φST₁ : ((∀ i : ↥(S ∪ T), α i.1) × γ) →
      ((∀ i : ↥S, α i.1) × (∀ i : ↥T, α i.1) × ((∀ i : ↥(S ∩ T), α i.1) × γ)) :=
    fun p => (fun i => p.1 ⟨i.1, Finset.subset_union_left i.2⟩,
              fun i => p.1 ⟨i.1, Finset.subset_union_right i.2⟩,
              (fun i => p.1 ⟨i.1, Finset.subset_union_left (Finset.inter_subset_left i.2)⟩, p.2))
  let φST₂ : ((∀ i : ↥S, α i.1) × (∀ i : ↥T, α i.1) × ((∀ i : ↥(S ∩ T), α i.1) × γ)) →
      ((∀ i : ↥(S ∪ T), α i.1) × γ) :=
    fun p => (fun i => if h : i.1 ∈ S then p.1 ⟨i.1, h⟩
                       else p.2.1 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩, p.2.2.2)
  have hST : H2 P (fun ω => (restrictTuple f S ω, restrictTuple f T ω,
      (restrictTuple f (S ∩ T) ω, g ω))) =
      H2 P (fun ω => (restrictTuple f (S ∪ T) ω, g ω)) := by
    apply le_antisymm
    · exact H2_comp_le P (fun ω => (restrictTuple f (S ∪ T) ω, g ω)) φST₁
    · have hcomp : (fun ω => (restrictTuple f (S ∪ T) ω, g ω)) =
          φST₂ ∘ (fun ω => (restrictTuple f S ω, restrictTuple f T ω,
            (restrictTuple f (S ∩ T) ω, g ω))) := by
        funext ω; ext i
        · dsimp [φST₂, restrictTuple]; split_ifs <;> rfl
        · rfl
      rw [hcomp]
      exact H2_comp_le P _ φST₂
  unfold I2Cond at hi
  unfold H2Cond
  rw [hS, hT, hST] at hi
  linarith

/-- Conditional subset entropy `S ↦ H_2(f_S | g)` is a polymatroid on `Fin n`. -/
theorem H2Cond_isPolymatroid {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (f : ∀ i, Ω → α i) (g : Ω → γ) :
    IsPolymatroid n (fun S => H2Cond P (restrictTuple f S) g) :=
  ⟨H2Cond_restrict_empty P f g,
   fun _ _ h => H2Cond_restrict_mono P f g h,
   fun S T => H2Cond_restrict_submod P f g S T⟩

/-- Subadditivity of conditional entropy over a finset. -/
lemma H2Cond_restrict_le_sum {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (f : ∀ i, Ω → α i) (g : Ω → γ) (S : Finset ι) :
    H2Cond P (restrictTuple f S) g ≤ ∑ i ∈ S, H2Cond P (f i) g := by
  induction S using Finset.induction_on with
  | empty =>
    simp [H2Cond_restrict_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : H2Cond P (restrictTuple f (insert a s)) g ≤
        H2Cond P (fun ω => (f a ω, restrictTuple f s ω)) g := by
      let φ : α a × (∀ i : ↥s, α i.1) → (∀ i : ↥(insert a s), α i.1) :=
        fun p i => if h : i.1 = a then h.symm ▸ p.1
                   else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
      have hcomp : restrictTuple f (insert a s) = φ ∘ (fun ω => (f a ω, restrictTuple f s ω)) := by
        funext ω i
        cases i with | mk v hv =>
        dsimp [restrictTuple, φ]
        split_ifs with h
        · subst h; rfl
        · rfl
      rw [hcomp]
      exact H2Cond_comp_left_le P _ φ g
    have h2 := H2Cond_subadd_pair P (f a) (restrictTuple f s) g
    linarith

end Polymatroids

/-! ### 3. Finite Product Distributions and Disjoint-Coordinate Independence -/

section ProductDist

/-- Independent product of finite probability distributions over a finite index type `ι`. -/
def piDist {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i, ProbDist (α i)) : ProbDist (∀ i, α i) where
  pmf x := ∏ i : ι, (D i).pmf (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (D i).nonneg (x i)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (D i).sum_one

/-- Entropy of a product distribution equals the sum of marginal entropies. -/
lemma shannonEntropy_piDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i, ProbDist (α i)) :
    shannonEntropy (piDist D) = ∑ i : ι, shannonEntropy (D i) := by
  classical
  suffices ∀ (S : Finset ι),
      shannonEntropy (piDist (fun i : ↥S => D i.1)) = ∑ i ∈ S, shannonEntropy (D i) by
    let e : (∀ i : ι, α i) ≃ (∀ i : ↥(Finset.univ : Finset ι), α i.1) :=
      { toFun := fun x i => x i.1
        invFun := fun x i => x ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hmap : (piDist D).map e = piDist (fun i : ↥(Finset.univ : Finset ι) => D i.1) := by
      unfold ProbDist.map piDist
      congr; funext y
      rw [Finset.sum_eq_single (e.symm y)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        have h1 : (∏ i : ι, (D i).pmf (e.symm y i)) =
            ∏ i ∈ (Finset.univ : Finset ι), (D i).pmf (y ⟨i, Finset.mem_univ i⟩) := rfl
        rw [h1, ← Finset.prod_coe_sort Finset.univ]
      · intro x _ hne
        have : e x ≠ y := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← shannonEntropy_map_equiv e (piDist D), hmap, this Finset.univ]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hle := shannonEntropy_le_log2_card (piDist (fun i : ↥(∅ : Finset ι) => D i.1))
    have hge := shannonEntropy_nonneg (piDist (fun i : ↥(∅ : Finset ι) => D i.1))
    have hcard : Fintype.card (∀ i : ↥(∅ : Finset ι), α i.1) = 1 := Fintype.card_unique
    rw [hcard] at hle
    simp only [Nat.cast_one, log2, Real.log_one, zero_div] at hle
    simp; linarith
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    let e : (∀ i : ↥(insert a s), α i.1) ≃ α a × (∀ i : ↥s, α i.1) :=
      { toFun := fun x => (x ⟨a, Finset.mem_insert_self a s⟩,
                           fun i => x ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if h : i.1 = a then h.symm ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun x => by
          funext i
          cases i with | mk v hv =>
          dsimp
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨xa, xs⟩ => by
          ext i
          · simp
          · dsimp
            have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp [hne] }
    have hmap : (piDist (fun i : ↥(insert a s) => D i.1)).map e =
        (D a).prod (piDist (fun i : ↥s => D i.1)) := by
      unfold ProbDist.map ProbDist.prod piDist
      congr; funext ⟨xa, xs⟩
      rw [Finset.sum_eq_single (e.symm (xa, xs))]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        have hprod : (∏ i : ↥(insert a s), (D i.1).pmf (e.symm (xa, xs) i)) =
            (D a).pmf xa * ∏ i : ↥s, (D i.1).pmf (xs i) := by
          let g : ι → ℝ := fun i =>
            if h : i = a then (D i).pmf (h.symm ▸ xa)
            else if h2 : i ∈ s then (D i).pmf (xs ⟨i, h2⟩) else 1
          have h1 : (∏ i : ↥(insert a s), (D i.1).pmf (e.symm (xa, xs) i)) =
              ∏ i ∈ insert a s, g i := by
            rw [← Finset.prod_coe_sort (insert a s) g]
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp [e, g]
            split_ifs with h1 h2
            · rfl
            · rfl
            · exact absurd ((Finset.mem_insert.mp i.2).resolve_left h1) h2
          rw [h1, Finset.prod_insert ha]
          have hga : g a = (D a).pmf xa := by simp [g]
          rw [hga]
          congr 1
          rw [← Finset.prod_coe_sort s g]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
          simp [g, hne, i.2]
        exact hprod
      · intro x _ hne
        have : e x ≠ (xa, xs) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← shannonEntropy_map_equiv e, hmap, shannonEntropy_prod]

/-- Marginal of `piDist D` on a subset `S` equals `piDist` restricted to `S`. -/
lemma piDist_map_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i, ProbDist (α i)) (S : Finset ι) :
    (piDist D).map (fun x (i : ↥S) => x i.1) = piDist (fun i : ↥S => D i.1) := by
  classical
  let e : (∀ i : ι, α i) ≃ (∀ i : ↥S, α i.1) × (∀ i : ↥(Sᶜ : Finset ι), α i.1) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i =>
        if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun x => by funext i; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨xS, xSc⟩ => by
        ext i
        · simp [i.2]
        · have hni : i.1 ∉ S := Finset.mem_compl.mp i.2
          simp [hni] }
  have hprod : ∀ x, (piDist D).pmf x =
      (piDist (fun i : ↥S => D i.1)).pmf (e x).1 *
      (piDist (fun i : ↥(Sᶜ : Finset ι) => D i.1)).pmf (e x).2 := by
    intro x
    unfold piDist
    dsimp [e]
    rw [Finset.prod_attach S (fun i => (D i).pmf (x i)),
        Finset.prod_attach Sᶜ (fun i => (D i).pmf (x i))]
    exact (Finset.prod_mul_prod_compl S (fun i => (D i).pmf (x i))).symm
  unfold ProbDist.map
  congr; funext y
  rw [Fintype.sum_equiv e _ (fun p => if p.1 = y then
        (piDist (fun i : ↥S => D i.1)).pmf p.1 *
        (piDist (fun i : ↥(Sᶜ : Finset ι) => D i.1)).pmf p.2 else 0)]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, ← Finset.mul_sum, (piDist (fun i : ↥(Sᶜ : Finset ι) => D i.1)).sum_one,
        mul_one]
      rfl
    · intro y' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x
    simp only [hprod x]; rfl

/-- Disjoint subsets of coordinates under `piDist` are independent. -/
lemma piDist_restrict_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (D : ∀ i, ProbDist (α i)) {S T : Finset ι} (hdisj : Disjoint S T) :
    (piDist D).map (fun (x : ∀ i, α i) =>
        (restrictTuple (fun i (x : ∀ j, α j) => x i) S x,
         restrictTuple (fun i (x : ∀ j, α j) => x i) T x)) =
      (piDist (fun i : ↥S => D i.1)).prod (piDist (fun i : ↥T => D i.1)) := by
  classical
  let e : (∀ i : ↥(S ∪ T), α i.1) ≃ (∀ i : ↥S, α i.1) × (∀ i : ↥T, α i.1) :=
    { toFun := fun x => (fun i => x ⟨i.1, Finset.subset_union_left i.2⟩,
                         fun i => x ⟨i.1, Finset.subset_union_right i.2⟩)
      invFun := fun p i =>
        if h : i.1 ∈ S then p.1 ⟨i.1, h⟩
        else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
      left_inv := fun x => by funext i; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨xS, xT⟩ => by
        ext i
        · simp [i.2]
        · have hni : i.1 ∉ S := Finset.disjoint_right.mp hdisj i.2
          simp [hni] }
  have hcomp : (fun (x : ∀ i, α i) =>
        (restrictTuple (fun i (x : ∀ j, α j) => x i) S x,
         restrictTuple (fun i (x : ∀ j, α j) => x i) T x)) =
      e ∘ (fun (x : ∀ i, α i) (i : ↥(S ∪ T)) => x i.1) := rfl
  rw [hcomp, ← map_comp_eq, piDist_map_restrict]
  unfold ProbDist.map ProbDist.prod piDist
  congr; funext ⟨xS, xT⟩
  rw [Finset.sum_eq_single (e.symm (xS, xT))]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    let g : ι → ℝ := fun i =>
      if h : i ∈ S then (D i).pmf (xS ⟨i, h⟩)
      else if h2 : i ∈ T then (D i).pmf (xT ⟨i, h2⟩) else 1
    have h1 : (∏ i : ↥(S ∪ T), (D i.1).pmf (e.symm (xS, xT) i)) =
        ∏ i ∈ S ∪ T, g i := by
      rw [← Finset.prod_coe_sort (S ∪ T) g]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp [e, g]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd ((Finset.mem_union.mp i.2).resolve_left h1) h2
    rw [h1, Finset.prod_union hdisj]
    congr 1
    · rw [← Finset.prod_coe_sort S g]
      exact Finset.prod_congr rfl fun i _ => by simp [g, i.2]
    · rw [← Finset.prod_coe_sort T g]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hni : i.1 ∉ S := Finset.disjoint_right.mp hdisj i.2
      simp [g, hni, i.2]
  · intro x _ hne
    have : e x ≠ (xS, xT) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Under `piDist`, two functions depending on coordinate sets `S₁, S₂` with `S₁ ∩ S₂ ⊆ S₃`
    are conditionally independent given the coordinates in `S₃`. -/
lemma I2Cond_piDist_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    (D : ∀ i, ProbDist (α i)) (S₁ S₂ S₃ : Finset ι)
    (hsep : S₁ ∩ S₂ ⊆ S₃)
    (f : (∀ i : ↥S₁, α i.1) → β₁) (g : (∀ i : ↥S₂, α i.1) → β₂) :
    I2Cond (piDist D)
      (fun (x : ∀ i, α i) => f (restrictTuple (fun i (x : ∀ j, α j) => x i) S₁ x))
      (fun (x : ∀ i, α i) => g (restrictTuple (fun i (x : ∀ j, α j) => x i) S₂ x))
      (restrictTuple (fun i (x : ∀ j, α j) => x i) S₃) = 0 := by
  let proj : ∀ i : ι, (∀ j, α j) → α i := fun i x => x i
  have hraw : I2Cond (piDist D)
      (restrictTuple proj (S₁ \ S₃))
      (restrictTuple proj (S₂ \ S₃))
      (restrictTuple proj S₃) = 0 := by
    have hd1 : Disjoint (S₁ \ S₃) S₃ := disjoint_sdiff_self_left
    have hd2 : Disjoint (S₂ \ S₃) S₃ := disjoint_sdiff_self_left
    have hd12 : Disjoint (S₁ \ S₃) (S₂ \ S₃) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := Finset.mem_sdiff.mp hi1
      have h2 := Finset.mem_sdiff.mp hi2
      exact h1.2 (hsep (Finset.mem_inter.mpr ⟨h1.1, h2.1⟩))
    have hd12_3 : Disjoint ((S₁ \ S₃) ∪ (S₂ \ S₃)) S₃ :=
      Finset.disjoint_union_left.mpr ⟨hd1, hd2⟩
    unfold I2Cond H2
    have ha : shannonEntropy ((piDist D).map (fun x =>
        (restrictTuple proj (S₁ \ S₃) x, restrictTuple proj S₃ x))) =
        shannonEntropy (piDist (fun i : ↥(S₁ \ S₃) => D i.1)) +
        shannonEntropy (piDist (fun i : ↥S₃ => D i.1)) := by
      rw [piDist_restrict_indep D hd1, shannonEntropy_prod]
    have hb : shannonEntropy ((piDist D).map (fun x =>
        (restrictTuple proj (S₂ \ S₃) x, restrictTuple proj S₃ x))) =
        shannonEntropy (piDist (fun i : ↥(S₂ \ S₃) => D i.1)) +
        shannonEntropy (piDist (fun i : ↥S₃ => D i.1)) := by
      rw [piDist_restrict_indep D hd2, shannonEntropy_prod]
    have hc : shannonEntropy ((piDist D).map (restrictTuple proj S₃)) =
        shannonEntropy (piDist (fun i : ↥S₃ => D i.1)) := by
      exact congrArg shannonEntropy (piDist_map_restrict D S₃)
    have hab : shannonEntropy ((piDist D).map (fun x =>
        (restrictTuple proj (S₁ \ S₃) x,
         restrictTuple proj (S₂ \ S₃) x,
         restrictTuple proj S₃ x))) =
        shannonEntropy (piDist (fun i : ↥(S₁ \ S₃) => D i.1)) +
        shannonEntropy (piDist (fun i : ↥(S₂ \ S₃) => D i.1)) +
        shannonEntropy (piDist (fun i : ↥S₃ => D i.1)) := by
      have h1 : H2 (piDist D) (fun x =>
          (restrictTuple proj (S₁ \ S₃) x,
           restrictTuple proj (S₂ \ S₃) x,
           restrictTuple proj S₃ x)) =
          H2 (piDist D) (fun x =>
          (restrictTuple proj ((S₁ \ S₃) ∪ (S₂ \ S₃)) x,
           restrictTuple proj S₃ x)) := by
        let e : ((∀ i : ↥(S₁ \ S₃), α i.1) × (∀ i : ↥(S₂ \ S₃), α i.1) × (∀ i : ↥S₃, α i.1)) ≃
            ((∀ i : ↥((S₁ \ S₃) ∪ (S₂ \ S₃)), α i.1) × (∀ i : ↥S₃, α i.1)) :=
          { toFun := fun t => (fun i =>
              if h : i.1 ∈ S₁ \ S₃ then t.1 ⟨i.1, h⟩
              else t.2.1 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩, t.2.2)
            invFun := fun p => (fun i => p.1 ⟨i.1, Finset.subset_union_left i.2⟩,
                                fun i => p.1 ⟨i.1, Finset.subset_union_right i.2⟩, p.2)
            left_inv := fun ⟨a, b, c⟩ => by
              ext i
              · simp [i.2]
              · have hni : i.1 ∉ S₁ \ S₃ := Finset.disjoint_right.mp hd12 i.2
                simp [hni]
              · rfl
            right_inv := fun ⟨ab, c⟩ => by
              ext i
              · dsimp; split_ifs <;> rfl
              · rfl }
        exact H2_eq_of_bij (piDist D) _ _ e (fun x => by
          ext i
          · dsimp [e, restrictTuple, proj]; split_ifs <;> rfl
          · rfl)
      unfold H2 at h1
      rw [h1, piDist_restrict_indep D hd12_3, shannonEntropy_prod]
      have h2 : shannonEntropy (piDist (fun i : ↥((S₁ \ S₃) ∪ (S₂ \ S₃)) => D i.1)) =
          shannonEntropy (piDist (fun i : ↥(S₁ \ S₃) => D i.1)) +
          shannonEntropy (piDist (fun i : ↥(S₂ \ S₃) => D i.1)) := by
        rw [← piDist_map_restrict D ((S₁ \ S₃) ∪ (S₂ \ S₃))]
        have h3 : H2 (piDist D) (restrictTuple proj ((S₁ \ S₃) ∪ (S₂ \ S₃))) =
            H2 (piDist D) (fun x =>
              (restrictTuple proj (S₁ \ S₃) x,
               restrictTuple proj (S₂ \ S₃) x)) := by
          let e2 : (∀ i : ↥((S₁ \ S₃) ∪ (S₂ \ S₃)), α i.1) ≃
              (∀ i : ↥(S₁ \ S₃), α i.1) × (∀ i : ↥(S₂ \ S₃), α i.1) :=
            { toFun := fun x => (fun i => x ⟨i.1, Finset.subset_union_left i.2⟩,
                                 fun i => x ⟨i.1, Finset.subset_union_right i.2⟩)
              invFun := fun p i =>
                if h : i.1 ∈ S₁ \ S₃ then p.1 ⟨i.1, h⟩
                else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
              left_inv := fun x => by funext i; dsimp; split_ifs <;> rfl
              right_inv := fun ⟨a, b⟩ => by
                ext i
                · simp [i.2]
                · have hni : i.1 ∉ S₁ \ S₃ := Finset.disjoint_right.mp hd12 i.2
                  simp [hni] }
          exact H2_eq_of_bij (piDist D) _ _ e2 (fun _ => rfl)
        unfold H2 at h3
        rw [show (piDist D).map (fun x (i : ↥((S₁ \ S₃) ∪ (S₂ \ S₃))) => x i.1) =
            (piDist D).map (restrictTuple proj ((S₁ \ S₃) ∪ (S₂ \ S₃))) from rfl]
        rw [h3, piDist_restrict_indep D hd12, shannonEntropy_prod]
      rw [h2]
    rw [ha, hb, hc, hab]; ring
  have hge := I2Cond_nonneg (piDist D)
    (fun x => f (restrictTuple proj S₁ x))
    (fun x => g (restrictTuple proj S₂ x))
    (restrictTuple proj S₃)
  let φ₁ : (∀ i : ↥(S₁ \ S₃), α i.1) × (∀ i : ↥S₃, α i.1) → β₁ :=
    fun p => f fun i => if h : i.1 ∈ S₃ then p.2 ⟨i.1, h⟩
                        else p.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩
  let φ₂ : (∀ i : ↥(S₂ \ S₃), α i.1) × (∀ i : ↥S₃, α i.1) → β₂ :=
    fun p => g fun i => if h : i.1 ∈ S₃ then p.2 ⟨i.1, h⟩
                        else p.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩
  have hf : (fun x => f (restrictTuple proj S₁ x)) =
      fun x => φ₁ (restrictTuple proj (S₁ \ S₃) x, restrictTuple proj S₃ x) := by
    funext x; dsimp [φ₁, restrictTuple, proj]; congr; funext i; split_ifs <;> rfl
  have hg : (fun x => g (restrictTuple proj S₂ x)) =
      fun x => φ₂ (restrictTuple proj (S₂ \ S₃) x, restrictTuple proj S₃ x) := by
    funext x; dsimp [φ₂, restrictTuple, proj]; congr; funext i; split_ifs <;> rfl
  have hdp : I2Cond (piDist D)
      (fun x => φ₁ (restrictTuple proj (S₁ \ S₃) x, restrictTuple proj S₃ x))
      (fun x => φ₂ (restrictTuple proj (S₂ \ S₃) x, restrictTuple proj S₃ x))
      (restrictTuple proj S₃) ≤
      I2Cond (piDist D)
      (restrictTuple proj (S₁ \ S₃))
      (restrictTuple proj (S₂ \ S₃))
      (restrictTuple proj S₃) := by
    set A := restrictTuple proj (S₁ \ S₃)
    set B := restrictTuple proj (S₂ \ S₃)
    set C := restrictTuple proj S₃
    set F1 := fun x => φ₁ (A x, C x)
    set G1 := fun x => φ₂ (B x, C x)
    have h1 : I2Cond (piDist D) F1 G1 C ≤ I2Cond (piDist D) F1 B C := by
      rw [I2Cond_eq_sub, I2Cond_eq_sub]
      have hsub : H2Cond (piDist D) F1 (fun x => (B x, C x)) ≤
          H2Cond (piDist D) F1 (fun x => (G1 x, C x)) :=
        H2Cond_comp_right_le (piDist D) F1 (fun x => (B x, C x)) (fun p => (φ₂ p, p.2))
      linarith
    have h2 : I2Cond (piDist D) F1 B C ≤ I2Cond (piDist D) A B C := by
      rw [I2Cond_comm, I2Cond_comm (piDist D) A B C, I2Cond_eq_sub, I2Cond_eq_sub]
      have hsub : H2Cond (piDist D) B (fun x => (A x, C x)) ≤
          H2Cond (piDist D) B (fun x => (F1 x, C x)) :=
        H2Cond_comp_right_le (piDist D) B (fun x => (A x, C x)) (fun p => (φ₁ p, p.2))
      linarith
    linarith
  change I2Cond (piDist D) (fun x => f (restrictTuple proj S₁ x))
    (fun x => g (restrictTuple proj S₂ x)) (restrictTuple proj S₃) = 0
  rw [hf, hg] at hge ⊢
  linarith

end ProductDist

/-! ### 4. Hypergraphs and Two-Round Secure Aggregation Schemes (Definition 1) -/

/-- A key-sharing hypergraph `H = ([K], E)` with nonempty hyperedges. -/
structure Hypergraph (K : ℕ) where
  edges : Finset (Finset (Fin K))
  nonempty : ∀ e ∈ edges, e.Nonempty

namespace Hypergraph

/-- Complete `S`-uniform hypergraph `K_K^{(S)}`. -/
def completeUniform (K S : ℕ) (hS : 1 ≤ S) : Hypergraph K where
  edges := Finset.univ.powersetCard S
  nonempty e he := by
    rw [Finset.mem_powersetCard] at he
    exact Finset.card_pos.mp (by omega)

/-- Honest users `H_C = [K] \ C`. -/
def honestUsers {K : ℕ} (C : Finset (Fin K)) : Finset (Fin K) :=
  Finset.univ \ C

/-- Honest hyperedges `E_C = {e ∈ E : e ∩ C = ∅}`. -/
def honestEdges {K : ℕ} (H : Hypergraph K) (C : Finset (Fin K)) : Finset (Finset (Fin K)) :=
  H.edges.filter (fun e => Disjoint e C)

/-- Incident hyperedges of user `k`: `E_k = {e ∈ E : k ∈ e}`. -/
def incidentEdges {K : ℕ} (H : Hypergraph K) (k : Fin K) : Finset (Finset (Fin K)) :=
  H.edges.filter (fun e => k ∈ e)

/-- Honest incident hyperedges `E_{k, C} = {e ∈ E_C : k ∈ e}`. -/
def honestIncidentEdges {K : ℕ} (H : Hypergraph K) (C : Finset (Fin K)) (k : Fin K) :
    Finset (Finset (Fin K)) :=
  (H.honestEdges C).filter (fun e => k ∈ e)

/-- Edges touching coalition `C`: `{e ∈ E : e ∩ C ≠ ∅}`. -/
def colludingEdges {K : ℕ} (H : Hypergraph K) (C : Finset (Fin K)) : Finset (Finset (Fin K)) :=
  H.edges.filter (fun e => ¬ Disjoint e C)

end Hypergraph

/-- Primitive index type for a hypergraph: either a user input `inl k` or a hyperedge key `inr e`. -/
abbrev PrimIdx {K : ℕ} (H : Hypergraph K) := Fin K ⊕ {e // e ∈ H.edges}

/-- A valid two-round secure aggregation scheme for `(H, U, T)` (Definition 1, `def:model`). -/
structure SecAggScheme {K : ℕ} (H : Hypergraph K) (U T : ℕ) where
  F : Type
  [fieldF : Field F]
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  L : ℕ
  hL : 0 < L
  KeyType : {e // e ∈ H.edges} → Type
  [fintypeKey : ∀ e, Fintype (KeyType e)]
  [nonemptyKey : ∀ e, Nonempty (KeyType e)]
  keyDist : ∀ e, ProbDist (KeyType e)
  XType : Fin K → Type
  [fintypeX : ∀ k, Fintype (XType k)]
  YType : (U1 : Finset (Fin K)) → U ≤ U1.card → Fin K → Type
  [fintypeY : ∀ U1 hU1 k, Fintype (YType U1 hU1 k)]
  /-- Deterministic Round-1 encoder `X_k(W_k, Z_k)`. -/
  enc1 : (k : Fin K) → (Fin L → F) →
    (∀ e : {e : {e // e ∈ H.edges} // k ∈ e.1}, KeyType e.1) → XType k
  /-- Deterministic Round-2 encoder `Y_k^{U_1}(W_k, Z_k)`. -/
  enc2 : (U1 : Finset (Fin K)) → (hU1 : U ≤ U1.card) → (k : Fin K) → k ∈ U1 →
    (Fin L → F) → (∀ e : {e : {e // e ∈ H.edges} // k ∈ e.1}, KeyType e.1) → YType U1 hU1 k

attribute [instance] SecAggScheme.fieldF SecAggScheme.fintypeF SecAggScheme.decEqF
  SecAggScheme.fintypeKey SecAggScheme.nonemptyKey SecAggScheme.fintypeX SecAggScheme.fintypeY

namespace SecAggScheme

variable {K U T : ℕ} {H : Hypergraph K} (S : SecAggScheme H U T)

/-- Primitive coordinate type: user `k` has `Fin L → F`, edge `e` has `KeyType e`. -/
def PrimCoord : PrimIdx H → Type
  | Sum.inl _ => Fin S.L → S.F
  | Sum.inr e => S.KeyType e

instance : ∀ i, Fintype (S.PrimCoord i)
  | Sum.inl _ => inferInstanceAs (Fintype (Fin S.L → S.F))
  | Sum.inr e => S.fintypeKey e

/-- The ambient probability space `Ω = (W_{[K]}, Z_E)`. -/
abbrev Omega := ∀ i : PrimIdx H, S.PrimCoord i

/-- The independent product distribution on `Ω` (Eq. (3)). -/
noncomputable def dist : ProbDist S.Omega :=
  piDist (α := S.PrimCoord) fun i => match i with
    | Sum.inl _ => ProbDist.uniform (α := Fin S.L → S.F)
    | Sum.inr e => S.keyDist e

/-- Field size `q = |F| ≥ 2`. -/
def q : ℕ := Fintype.card S.F

lemma two_le_q : 2 ≤ S.q := Fintype.one_lt_card

/-- User `k`'s input `W_k`. -/
def W (k : Fin K) (ω : S.Omega) : Fin S.L → S.F := ω (Sum.inl k)

/-- Edge `e`'s secret key `Z_e`. -/
def Z (e : {e // e ∈ H.edges}) (ω : S.Omega) : S.KeyType e := ω (Sum.inr e)

/-- Subset input vector `W_A`. -/
def WSet (A : Finset (Fin K)) (ω : S.Omega) : ∀ _ : A, Fin S.L → S.F :=
  fun k => S.W k.1 ω

/-- Subset sum `Σ_A = ∑_{k ∈ A} W_k` (componentwise in `F^L`). -/
def Sigma (A : Finset (Fin K)) (ω : S.Omega) : Fin S.L → S.F :=
  fun l => ∑ k ∈ A, S.W k ω l

/-- User `k`'s incident keys `Z_k`. -/
def ZUser (k : Fin K) (ω : S.Omega) :
    ∀ e : {e : {e // e ∈ H.edges} // k ∈ e.1}, S.KeyType e.1 :=
  fun e => S.Z e.1 ω

/-- Keys on a subset of edges `F ⊆ H.edges`. -/
def ZEdges (F : Finset (Finset (Fin K))) (ω : S.Omega) :
    ∀ e : {e : {e // e ∈ H.edges} // e.1 ∈ F}, S.KeyType e.1 :=
  fun e => S.Z e.1 ω

/-- Round-1 upload `X_k`. -/
def X (k : Fin K) (ω : S.Omega) : S.XType k :=
  S.enc1 k (S.W k ω) (S.ZUser k ω)

/-- Round-1 uploads for a subset `A`. -/
def XSet (A : Finset (Fin K)) (ω : S.Omega) : ∀ k : A, S.XType k.1 :=
  fun k => S.X k.1 ω

/-- All Round-1 uploads `X_{[K]}`. -/
def XAll (ω : S.Omega) : ∀ k : Fin K, S.XType k :=
  fun k => S.X k ω

/-- Round-2 recovery message `Y_k^{U_1}`. -/
def Y (U1 : Finset (Fin K)) (hU1 : U ≤ U1.card) (k : Fin K) (hk : k ∈ U1) (ω : S.Omega) :
    S.YType U1 hU1 k :=
  S.enc2 U1 hU1 k hk (S.W k ω) (S.ZUser k ω)

/-- Round-2 messages for a subset `U2 ⊆ U1`. -/
def YSet (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1) (ω : S.Omega) :
    ∀ k : U2, S.YType U1 hU1 k.1 :=
  fun k => S.Y U1 hU1 k.1 (hsub k.2) ω

/-- Coalition knowledge `D_C = (W_C, {Z_e : e ∩ C ≠ ∅})`. -/
def D (C : Finset (Fin K)) (ω : S.Omega) :=
  (S.WSet C ω, S.ZEdges (H.colludingEdges C) ω)

/-- Zero-error decodability (Eq. (4)). -/
def IsDecodable : Prop :=
  ∀ (U1 U2 : Finset (Fin K)) (hU1 : U ≤ U1.card) (hsub : U2 ⊆ U1),
    U ≤ U2.card →
    HqCond S.q S.dist (S.Sigma U1) (fun ω => (S.XSet U1 ω, S.YSet U1 U2 hU1 hsub ω)) = 0

/-- Information-theoretic security against `T`-collusion with delayed dropouts (Eq. (5)). -/
def IsSecure : Prop :=
  ∀ (U1 C : Finset (Fin K)) (hU1 : U ≤ U1.card),
    C.card ≤ T →
    IqCond S.q S.dist
      (S.WSet (Hypergraph.honestUsers C))
      (fun ω => (S.XAll ω, S.YSet U1 U1 hU1 Finset.Subset.rfl ω))
      (fun ω => (S.Sigma (U1 \ C) ω, S.D C ω)) = 0

/-- A valid scheme satisfies both decodability and security. -/
def IsValid : Prop := S.IsDecodable ∧ S.IsSecure

/-- Rate bounds (Eq. (6)) for per-edge key budgets `Re`. -/
def AchievesRates (R1 R2 : ℝ) (Re : {e // e ∈ H.edges} → ℝ) : Prop :=
  S.IsValid ∧
  (∀ k : Fin K, Hq S.q S.dist (S.X k) / (S.L : ℝ) ≤ R1) ∧
  (∀ (U1 : Finset (Fin K)) (hU1 : U ≤ U1.card) (k : Fin K) (hk : k ∈ U1),
    Hq S.q S.dist (S.Y U1 hU1 k hk) / (S.L : ℝ) ≤ R2) ∧
  (∀ e : {e // e ∈ H.edges}, Hq S.q S.dist (S.Z e) / (S.L : ℝ) ≤ Re e)

/-- Common per-edge key budget `R_Z`. -/
def AchievesCommonRates (R1 R2 RZ : ℝ) : Prop :=
  S.AchievesRates R1 R2 (fun _ => RZ)

/-- Total source key rate `L⁻¹ ∑_{e ∈ E} H(Z_e)`. -/
noncomputable def totalKeyRate : ℝ :=
  (∑ e : {e // e ∈ H.edges}, Hq S.q S.dist (S.Z e)) / (S.L : ℝ)

end SecAggScheme

/-- Achievable set of `(R1, R2, {R_e})` tuples. -/
def AchievableJoint {K : ℕ} (H : Hypergraph K) (U T : ℕ) :
    Set (ℝ × ℝ × ({e // e ∈ H.edges} → ℝ)) :=
  {p | ∃ S : SecAggScheme H U T, S.AchievesRates p.1 p.2.1 p.2.2}

/-- Closure `R*_joint(H, U, T)` with per-edge budgets. -/
def JointCapacityRegion {K : ℕ} (H : Hypergraph K) (U T : ℕ) :
    Set (ℝ × ℝ × ({e // e ∈ H.edges} → ℝ)) :=
  closure (AchievableJoint H U T)

/-- Achievable set of `(R1, R2, R_Z)` tuples with common key budget. -/
def AchievableCommon {K : ℕ} (H : Hypergraph K) (U T : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ S : SecAggScheme H U T, S.AchievesCommonRates p.1 p.2.1 p.2.2}

/-- Closure `R*_joint(H, U, T)` with common key budget `R_Z`. -/
def JointCommonCapacityRegion {K : ℕ} (H : Hypergraph K) (U T : ℕ) : Set (ℝ × ℝ × ℝ) :=
  closure (AchievableCommon H U T)

/-- Achievable communication pairs `(R1, R2)` under unconstrained finite key sizes. -/
def AchievableComm {K : ℕ} (H : Hypergraph K) (U T : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ (S : SecAggScheme H U T) (Re : {e // e ∈ H.edges} → ℝ), S.AchievesRates p.1 p.2 Re}

/-- Closure `R*(H, U, T)` of achievable communication pairs. -/
def CommCapacityRegion {K : ℕ} (H : Hypergraph K) (U T : ℕ) : Set (ℝ × ℝ) :=
  closure (AchievableComm H U T)

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
