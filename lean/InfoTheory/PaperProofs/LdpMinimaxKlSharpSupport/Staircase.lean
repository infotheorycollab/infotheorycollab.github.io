import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GeneralizedKL
import InfoTheory.Known.Certificates.LdpMinimaxKlSharp
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.Powerset

/-!
# Staircase Polytope and Bernoulli Staircase Refinement (Lemma 2)

Formalizes Section II-C and Lemma 2 (`lem:staircase`) of `ldp-minimax-kl-sharp`, together with
compactness of `𝒰` and `𝒰_s` and the rational-polytope parametrization `𝒫_s` from Theorem 1(2):
* `staircasePattern`, `InStaircasePolytope`, `InSingleLayerFace`, `staircaseChannel`
* `layerWeight`, `nonSingletonWeight`, `sum_layerWeight_eq_one`
* `bernoulliRefinement`: construction of `μ ∈ 𝒰` and garbling kernel `K` for any `ε`-LDP channel
* `bernoulliRefinement_mem`, `bernoulliRefinement_garbling`
* `bernoulliRefinement_klNat_risk_le`, `bernoulliRefinement_klBits_risk_le` (Lemma 2(1a))
* `bernoulliRefinement_fisher_dpi` (Lemma 2(1b))
* `bernoulliRefinement_equivariant` (Lemma 2(2))
* `bernoulliRefinement_t_zero_iff` (Lemma 2(3))
* `staircasePolytope_isCompact`, `singleLayerFace_isCompact` (Theorem 1(2))
* `singleLayerFace_iff_rationalPolytope` (Theorem 1(2))
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-- Staircase pattern vector `w_S(i) = E^{1_{i ∈ S}} = 1 + (E - 1) 1_{i ∈ S}`. -/
def staircasePattern {k : ℕ} (E : ℝ) (S : Finset (Fin k)) (i : Fin k) : ℝ :=
  if i ∈ S then E else 1

lemma staircasePattern_eq_one_add {k : ℕ} (E : ℝ) (S : Finset (Fin k)) (i : Fin k) :
    staircasePattern E S i = 1 + (E - 1) * (if i ∈ S then 1 else 0) := by
  unfold staircasePattern
  split_ifs <;> ring

lemma staircasePattern_pos {k : ℕ} {E : ℝ} (hE : 1 < E) (S : Finset (Fin k)) (i : Fin k) :
    0 < staircasePattern E S i := by
  unfold staircasePattern
  split_ifs <;> linarith

/-- The compact staircase polytope `𝒰` (Eq. (8)). -/
def InStaircasePolytope (k : ℕ) (E : ℝ) (μ : Finset (Fin k) → ℝ) : Prop :=
  (∀ S, 0 ≤ μ S) ∧ (∀ i : Fin k, ∑ S : Finset (Fin k), μ S * staircasePattern E S i = 1)

/-- Single-layer face `𝒰_s` (Eq. (9)). -/
def InSingleLayerFace (k s : ℕ) (E : ℝ) (μ : Finset (Fin k) → ℝ) : Prop :=
  InStaircasePolytope k E μ ∧ ∀ S : Finset (Fin k), S.card ≠ s → μ S = 0

/-- The staircase channel `Q_μ(S | i) = μ_S w_S(i)`. -/
def staircaseChannel {k : ℕ} {E : ℝ} (hE : 1 < E) (μ : Finset (Fin k) → ℝ)
    (hμ : InStaircasePolytope k E μ) : DMC (Fin k) (Finset (Fin k)) where
  trans i S := μ S * staircasePattern E S i
  nonneg i S := mul_nonneg (hμ.1 S) (staircasePattern_pos hE S i).le
  sum_one i := hμ.2 i

/-- Every staircase channel `Q_μ` with `E = exp ε` (`ε > 0`) is `ε`-LDP. -/
theorem staircaseChannel_isEpsLDP {k : ℕ} {ε : ℝ} (hε : 0 < ε) (μ : Finset (Fin k) → ℝ)
    (hμ : InStaircasePolytope k (Real.exp ε) μ) :
    IsEpsLDP ε (staircaseChannel (Real.one_lt_exp_iff.mpr hε) μ hμ) := by
  intro x x' S
  simp only [staircaseChannel, staircasePattern]
  have hE : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hμS := hμ.1 S
  have h1 : μ S * Real.exp ε ≤ Real.exp ε * (μ S * Real.exp ε) := by
    have := mul_le_mul_of_nonneg_left hE.le (mul_nonneg hμS (by linarith : 0 ≤ Real.exp ε))
    linarith
  have h2 : μ S * 1 ≤ Real.exp ε * (μ S * Real.exp ε) := by
    have : μ S * 1 ≤ μ S * Real.exp ε := by nlinarith
    linarith
  have h3 : μ S * 1 ≤ Real.exp ε * (μ S * 1) := by nlinarith
  split_ifs <;> linarith

/-- Uniform-input output probability of layer `s`: `w_s(μ) = ∑_{|S|=s} μ_S (1 + δ s / k)`. -/
noncomputable def layerWeight (k s : ℕ) (E : ℝ) (μ : Finset (Fin k) → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = s),
    μ S * (1 + (E - 1) * (s : ℝ) / (k : ℝ))

/-- Uniform-input probability of non-singleton outputs: `t(μ) = 1 - w_1(μ)`. -/
noncomputable def nonSingletonWeight (k : ℕ) (E : ℝ) (μ : Finset (Fin k) → ℝ) : ℝ :=
  1 - layerWeight k 1 E μ

lemma sum_staircasePattern_eq {k : ℕ} (E : ℝ) (S : Finset (Fin k)) :
    ∑ i : Fin k, staircasePattern E S i = (k : ℝ) + (E - 1) * (S.card : ℝ) := by
  simp_rw [staircasePattern_eq_one_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- `∑_{s=0}^k w_s(μ) = 1` for every `μ ∈ 𝒰` (with `k ≥ 1`). -/
theorem sum_layerWeight_eq_one {k : ℕ} (hk : 1 ≤ k) {E : ℝ} {μ : Finset (Fin k) → ℝ}
    (hμ : InStaircasePolytope k E μ) :
    ∑ s ∈ Finset.range (k + 1), layerWeight k s E μ = 1 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : ∑ S : Finset (Fin k), μ S * (1 + (E - 1) * (S.card : ℝ) / (k : ℝ)) = 1 := by
    have hsum : ∑ i : Fin k, ∑ S : Finset (Fin k), μ S * staircasePattern E S i = (k : ℝ) := by
      simp_rw [hμ.2]
      simp
    rw [Finset.sum_comm] at hsum
    have hinner : ∀ S : Finset (Fin k),
        ∑ i : Fin k, μ S * staircasePattern E S i =
          μ S * ((k : ℝ) + (E - 1) * (S.card : ℝ)) := by
      intro S; rw [← Finset.mul_sum, sum_staircasePattern_eq]
    simp_rw [hinner] at hsum
    have hdiv : ∑ S : Finset (Fin k), μ S * (1 + (E - 1) * (S.card : ℝ) / (k : ℝ)) =
        (∑ S : Finset (Fin k), μ S * ((k : ℝ) + (E - 1) * (S.card : ℝ))) / (k : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      field_simp
    rw [hdiv, hsum, div_self hkpos.ne']
  rw [← h1]
  unfold layerWeight
  have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.range (k + 1)) (g := fun S : Finset (Fin k) => S.card)
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))
    (f := fun S : Finset (Fin k) => μ S * (1 + (E - 1) * (S.card : ℝ) / (k : ℝ)))
  rw [← hpart]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  refine Finset.sum_congr rfl (fun S hS => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rw [hS]

/-- Non-singleton weight equals the sum of all layers `s ≠ 1`. -/
lemma nonSingletonWeight_eq_sum {k : ℕ} (hk : 1 ≤ k) {E : ℝ} {μ : Finset (Fin k) → ℝ}
    (hμ : InStaircasePolytope k E μ) :
    nonSingletonWeight k E μ =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card ≠ 1),
        μ S * (1 + (E - 1) * (S.card : ℝ) / (k : ℝ)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold nonSingletonWeight layerWeight
  have htot : ∑ S : Finset (Fin k), μ S * (1 + (E - 1) * (S.card : ℝ) / (k : ℝ)) = 1 := by
    have hsum : ∑ i : Fin k, ∑ S : Finset (Fin k), μ S * staircasePattern E S i = (k : ℝ) := by
      simp_rw [hμ.2]; simp
    rw [Finset.sum_comm] at hsum
    have hinner : ∀ S : Finset (Fin k),
        ∑ i : Fin k, μ S * staircasePattern E S i =
          μ S * ((k : ℝ) + (E - 1) * (S.card : ℝ)) := by
      intro S; rw [← Finset.mul_sum, sum_staircasePattern_eq]
    simp_rw [hinner] at hsum
    have hdiv : ∑ S : Finset (Fin k), μ S * (1 + (E - 1) * (S.card : ℝ) / (k : ℝ)) =
        (∑ S : Finset (Fin k), μ S * ((k : ℝ) + (E - 1) * (S.card : ℝ))) / (k : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      field_simp
    rw [hdiv, hsum, div_self hkpos.ne']
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Finset (Fin k) => S.card = 1)
    (fun S : Finset (Fin k) => μ S * (1 + (E - 1) * (S.card : ℝ) / (k : ℝ)))
  rw [htot] at hsplit
  have h1eq : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = 1),
      μ S * (1 + (E - 1) * ((1 : ℕ) : ℝ) / (k : ℝ)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = 1),
      μ S * (1 + (E - 1) * (S.card : ℝ) / (k : ℝ)) := by
    refine Finset.sum_congr rfl (fun S hS => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [hS]
  rw [h1eq]
  linarith

/-! ### Independent Bernoulli Subset Measure Helper Lemmas -/

/-- Product-Bernoulli probability of subset `S ⊆ Fin k` with inclusion probabilities `r`. -/
def bernoulliSubsetProb {k : ℕ} (r : Fin k → ℝ) (S : Finset (Fin k)) : ℝ :=
  (∏ j ∈ S, r j) * (∏ j ∈ Sᶜ, (1 - r j))

lemma bernoulliSubsetProb_nonneg {k : ℕ} {r : Fin k → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (S : Finset (Fin k)) :
    0 ≤ bernoulliSubsetProb r S := by
  unfold bernoulliSubsetProb
  refine mul_nonneg (Finset.prod_nonneg (fun j _ => hr0 j))
    (Finset.prod_nonneg (fun j _ => sub_nonneg.mpr (hr1 j)))

/-- `∑_{S ⊆ Fin k} ∏_{j ∈ S} a_j ∏_{j ∉ S} b_j = ∏_j (a_j + b_j)`. -/
lemma sum_prod_compl_eq_prod_add {k : ℕ} (a b : Fin k → ℝ) :
    ∑ S : Finset (Fin k), (∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j) = ∏ j : Fin k, (a j + b j) := by
  rw [Fintype.prod_add]

lemma sum_bernoulliSubsetProb {k : ℕ} (r : Fin k → ℝ) :
    ∑ S : Finset (Fin k), bernoulliSubsetProb r S = 1 := by
  unfold bernoulliSubsetProb
  rw [sum_prod_compl_eq_prod_add]
  simp

/-- Marginal inclusion probability: `∑_{S ∋ i} λ_S = r_i`. -/
lemma sum_bernoulliSubsetProb_mem {k : ℕ} (r : Fin k → ℝ) (i : Fin k) :
    ∑ S : Finset (Fin k), bernoulliSubsetProb r S * (if i ∈ S then 1 else 0) = r i := by
  have h_eq : ∑ S : Finset (Fin k), bernoulliSubsetProb r S * (if i ∈ S then 1 else 0) =
      ∑ S : Finset (Fin k), (∏ j ∈ S, r j) * (∏ j ∈ Sᶜ, if j = i then 0 else 1 - r j) := by
    refine Finset.sum_congr rfl (fun S _ => ?_)
    unfold bernoulliSubsetProb
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, mul_one]
      congr 1
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hji : j ≠ i := fun h => by subst h; exact Finset.mem_compl.mp hj hi
      simp [hji]
    · simp only [hi, ↓reduceIte, mul_zero]
      have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
      have h0 : ∏ j ∈ Sᶜ, (if j = i then (0 : ℝ) else 1 - r j) = 0 :=
        Finset.prod_eq_zero hi' (by simp)
      rw [h0, mul_zero]
  rw [h_eq, sum_prod_compl_eq_prod_add]
  have hprod : ∀ j : Fin k, r j + (if j = i then (0 : ℝ) else 1 - r j) = if j = i then r i else 1 := by
    intro j; split_ifs with h <;> [subst h; skip] <;> ring
  simp_rw [hprod, Finset.prod_ite_eq', Finset.mem_univ]
  simp

/-- Expectation of staircase pattern under independent Bernoulli subset:
    `∑_S λ_S w_S(i) = 1 + (E - 1) r_i`. -/
lemma sum_bernoulliSubsetProb_pattern {k : ℕ} (E : ℝ) (r : Fin k → ℝ) (i : Fin k) :
    ∑ S : Finset (Fin k), bernoulliSubsetProb r S * staircasePattern E S i =
      1 + (E - 1) * r i := by
  simp_rw [staircasePattern_eq_one_add, mul_add, Finset.sum_add_distrib, mul_one,
    sum_bernoulliSubsetProb]
  have h2 : ∑ S : Finset (Fin k), bernoulliSubsetProb r S * ((E - 1) * if i ∈ S then 1 else 0) =
      (E - 1) * ∑ S : Finset (Fin k), bernoulliSubsetProb r S * (if i ∈ S then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => by ring)
  rw [h2, sum_bernoulliSubsetProb_mem]

/-- Second-moment identity for independent Bernoulli subset size:
    `∑_S λ_S (|S| - 1)^2 = ∑_i r_i(1 - r_i) + (∑_i r_i - 1)^2`. -/
lemma sum_bernoulliSubsetProb_card_sub_one_sq {k : ℕ} (r : Fin k → ℝ) :
    ∑ S : Finset (Fin k), bernoulliSubsetProb r S * ((S.card : ℝ) - 1) ^ 2 =
      (∑ i : Fin k, r i * (1 - r i)) + ((∑ i : Fin k, r i) - 1) ^ 2 := by
  -- First compute ∑_S λ_S |S| = ∑_i r_i and ∑_S λ_S |S|(|S|-1) = ∑_{i ≠ j} r_i r_j
  have h1 : ∑ S : Finset (Fin k), bernoulliSubsetProb r S * (S.card : ℝ) = ∑ i : Fin k, r i := by
    have hc : ∀ S : Finset (Fin k), (S.card : ℝ) = ∑ i : Fin k, if i ∈ S then (1 : ℝ) else 0 := by
      intro S; simp
    simp_rw [hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [sum_bernoulliSubsetProb_mem]
  have h2_pair : ∀ i j : Fin k, i ≠ j →
      ∑ S : Finset (Fin k), bernoulliSubsetProb r S *
        ((if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then 1 else 0)) = r i * r j := by
    intro i j hij
    have h_eq : ∑ S : Finset (Fin k), bernoulliSubsetProb r S *
          ((if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then 1 else 0)) =
        ∑ S : Finset (Fin k), (∏ l ∈ S, r l) *
          (∏ l ∈ Sᶜ, if l = i ∨ l = j then 0 else 1 - r l) := by
      refine Finset.sum_congr rfl (fun S _ => ?_)
      unfold bernoulliSubsetProb
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp only [hi, hj, ↓reduceIte, mul_one]
        congr 1
        refine Finset.prod_congr rfl (fun l hl => ?_)
        have hli : l ≠ i := fun h => by subst h; exact Finset.mem_compl.mp hl hi
        have hlj : l ≠ j := fun h => by subst h; exact Finset.mem_compl.mp hl hj
        simp [hli, hlj]
      · simp only [hi, hj, ↓reduceIte, mul_zero]
        have hj' : j ∈ Sᶜ := Finset.mem_compl.mpr hj
        rw [Finset.prod_eq_zero hj' (by simp), mul_zero]
      · simp only [hi, hj, ↓reduceIte, zero_mul, mul_zero]
        have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        rw [Finset.prod_eq_zero hi' (by simp), mul_zero]
      · simp only [hi, hj, ↓reduceIte, zero_mul, mul_zero]
        have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        rw [Finset.prod_eq_zero hi' (by simp), mul_zero]
    rw [h_eq, sum_prod_compl_eq_prod_add]
    have hprod : ∀ l : Fin k, r l + (if l = i ∨ l = j then (0 : ℝ) else 1 - r l) =
        if l = i ∨ l = j then r l else 1 := by
      intro l; split_ifs <;> ring
    simp_rw [hprod]
    rw [← Finset.prod_filter]
    have hfilt : Finset.univ.filter (fun l : Fin k => l = i ∨ l = j) = {i, j} := by
      ext l; simp
    rw [hfilt, Finset.prod_pair hij]
  have h2 : ∑ S : Finset (Fin k), bernoulliSubsetProb r S * ((S.card : ℝ) ^ 2) =
      (∑ i : Fin k, r i) + (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, r i * r j) := by
    have hc2 : ∀ S : Finset (Fin k), (S.card : ℝ) ^ 2 =
        (∑ i : Fin k, if i ∈ S then (1 : ℝ) else 0) +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
          (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then 1 else 0) := by
      intro S
      have hc : (S.card : ℝ) = ∑ i : Fin k, if i ∈ S then (1 : ℝ) else 0 := by simp
      rw [hc, sq, Finset.sum_mul]
      have hsplit : ∀ i : Fin k,
          (if i ∈ S then (1 : ℝ) else 0) * (∑ j : Fin k, if j ∈ S then 1 else 0) =
          (if i ∈ S then (1 : ℝ) else 0) +
          ∑ j ∈ Finset.univ.erase i, (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then 1 else 0) := by
        intro i
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1; split_ifs <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]
    simp_rw [hc2, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [sum_bernoulliSubsetProb_mem]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      exact h2_pair i j (Finset.ne_of_mem_erase hj).symm
  have h_offdiag : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, r i * r j) =
      (∑ i : Fin k, r i) ^ 2 - ∑ i : Fin k, r i ^ 2 := by
    have hsq : (∑ i : Fin k, r i) ^ 2 =
        (∑ i : Fin k, r i ^ 2) + ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, r i * r j := by
      rw [sq, Finset.sum_mul]
      have hsp : ∀ i : Fin k, r i * (∑ j : Fin k, r j) =
          r i ^ 2 + ∑ j ∈ Finset.univ.erase i, r i * r j := by
        intro i
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      simp_rw [hsp, Finset.sum_add_distrib]
    linarith
  have hexp : ∑ S : Finset (Fin k), bernoulliSubsetProb r S * ((S.card : ℝ) - 1) ^ 2 =
      (∑ S : Finset (Fin k), bernoulliSubsetProb r S * (S.card : ℝ) ^ 2) -
      2 * (∑ S : Finset (Fin k), bernoulliSubsetProb r S * (S.card : ℝ)) +
      (∑ S : Finset (Fin k), bernoulliSubsetProb r S) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun S _ => by ring)
  rw [hexp, h2, h1, sum_bernoulliSubsetProb, h_offdiag]
  have hvar : ∑ i : Fin k, r i * (1 - r i) = (∑ i : Fin k, r i) - ∑ i : Fin k, r i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hvar]
  ring

/-! ### Bernoulli Staircase Refinement Construction (Lemma 2) -/

/-- Minimum column entry `m_y = min_{i} Q(y | i)` for a channel `Q : DMC (Fin k) (Fin m)`. -/
noncomputable def minOutProb {k m : ℕ} (hk : 1 ≤ k) (Q : DMC (Fin k) (Fin m)) (y : Fin m) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i : Fin k => Q.trans i y)

lemma minOutProb_le {k m : ℕ} (hk : 1 ≤ k) (Q : DMC (Fin k) (Fin m)) (y : Fin m) (i : Fin k) :
    minOutProb hk Q y ≤ Q.trans i y :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma minOutProb_nonneg {k m : ℕ} (hk : 1 ≤ k) (Q : DMC (Fin k) (Fin m)) (y : Fin m) :
    0 ≤ minOutProb hk Q y :=
  (Finset.le_inf'_iff _ _).mpr (fun i _ => Q.nonneg i y)

lemma minOutProb_eq_zero_imp {k m : ℕ} (hk : 1 ≤ k) {ε : ℝ} {Q : DMC (Fin k) (Fin m)}
    (hLDP : IsEpsLDP ε Q) (y : Fin m) (hm : minOutProb hk Q y = 0) (i : Fin k) :
    Q.trans i y = 0 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    (fun j : Fin k => Q.trans j y)
  have hle : Q.trans i y ≤ Real.exp ε * Q.trans i₀ y := hLDP i i₀ y
  have h0 : Q.trans i₀ y = 0 := by rw [← hi₀]; exact hm
  rw [h0, mul_zero] at hle
  linarith [Q.nonneg i y]

/-- Bernoulli inclusion probability `r_{y,i} = (Q(y|i)/m_y - 1) / (e^ε - 1)` for used `y`. -/
noncomputable def bernoulliIncl {k m : ℕ} (hk : 1 ≤ k) (ε : ℝ) (Q : DMC (Fin k) (Fin m))
    (y : Fin m) (i : Fin k) : ℝ :=
  if minOutProb hk Q y = 0 then 0
  else (Q.trans i y / minOutProb hk Q y - 1) / (Real.exp ε - 1)

lemma bernoulliIncl_nonneg {k m : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (Q : DMC (Fin k) (Fin m)) (y : Fin m) (i : Fin k) :
    0 ≤ bernoulliIncl hk ε Q y i := by
  unfold bernoulliIncl
  split_ifs with hm
  · exact le_refl 0
  · have hmpos : 0 < minOutProb hk Q y := lt_of_le_of_ne (minOutProb_nonneg hk Q y) (Ne.symm hm)
    have hδ : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    apply div_nonneg _ hδ.le
    rw [sub_nonneg, one_le_div hmpos]
    exact minOutProb_le hk Q y i

lemma bernoulliIncl_le_one {k m : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {Q : DMC (Fin k) (Fin m)} (hLDP : IsEpsLDP ε Q) (y : Fin m) (i : Fin k) :
    bernoulliIncl hk ε Q y i ≤ 1 := by
  unfold bernoulliIncl
  split_ifs with hm
  · exact zero_le_one
  · have hmpos : 0 < minOutProb hk Q y := lt_of_le_of_ne (minOutProb_nonneg hk Q y) (Ne.symm hm)
    have hδ : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    rw [div_le_one hδ]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun j : Fin k => Q.trans j y)
    have hle : Q.trans i y ≤ Real.exp ε * Q.trans i₀ y := hLDP i i₀ y
    have hle' : Q.trans i y ≤ Real.exp ε * minOutProb hk Q y := by rwa [← hi₀] at hle
    have hdiv : Q.trans i y / minOutProb hk Q y ≤ Real.exp ε := (div_le_iff₀ hmpos).mpr hle'
    linarith

/-- Staircase weights `μ_S = ∑_y m_y λ_{y,S}` of the Bernoulli staircase refinement. -/
noncomputable def bernoulliRefinement {k m : ℕ} (hk : 1 ≤ k) (ε : ℝ)
    (Q : DMC (Fin k) (Fin m)) (S : Finset (Fin k)) : ℝ :=
  ∑ y : Fin m, minOutProb hk Q y * bernoulliSubsetProb (bernoulliIncl hk ε Q y) S

/-- Lemma 2 (membership): `μ ∈ 𝒰`. -/
theorem bernoulliRefinement_mem {k m : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {Q : DMC (Fin k) (Fin m)} (hLDP : IsEpsLDP ε Q) :
    InStaircasePolytope k (Real.exp ε) (bernoulliRefinement hk ε Q) := by
  constructor
  · intro S
    refine Finset.sum_nonneg (fun y _ => mul_nonneg (minOutProb_nonneg hk Q y) ?_)
    exact bernoulliSubsetProb_nonneg (bernoulliIncl_nonneg hk hε Q y)
      (bernoulliIncl_le_one hk hε hLDP y) S
  · intro i
    unfold bernoulliRefinement
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin m,
        ∑ S : Finset (Fin k), minOutProb hk Q y *
          bernoulliSubsetProb (bernoulliIncl hk ε Q y) S *
          staircasePattern (Real.exp ε) S i = Q.trans i y := by
      intro y
      have hfact : ∑ S : Finset (Fin k), minOutProb hk Q y *
            bernoulliSubsetProb (bernoulliIncl hk ε Q y) S *
            staircasePattern (Real.exp ε) S i =
          minOutProb hk Q y * ∑ S : Finset (Fin k),
            bernoulliSubsetProb (bernoulliIncl hk ε Q y) S *
            staircasePattern (Real.exp ε) S i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => by ring)
      rw [hfact, sum_bernoulliSubsetProb_pattern]
      by_cases hm : minOutProb hk Q y = 0
      · rw [hm, zero_mul, minOutProb_eq_zero_imp hk hLDP y hm i]
      · unfold bernoulliIncl
        simp only [hm, ↓reduceIte]
        have hδ : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
        field_simp
        ring
    simp_rw [hinner]
    exact Q.sum_one i

/-- Garbling kernel `K(y | S) = m_y λ_{y,S} / μ_S` (arbitrary valid prob. dist. when `μ_S = 0`). -/
noncomputable def bernoulliGarbling {k m : ℕ} (hk : 1 ≤ k) (hm_pos : 1 ≤ m) (ε : ℝ)
    (Q : DMC (Fin k) (Fin m)) : Finset (Fin k) → Fin m → ℝ :=
  fun S y =>
    if bernoulliRefinement hk ε Q S = 0 then
      if y = ⟨0, hm_pos⟩ then 1 else 0
    else
      minOutProb hk Q y * bernoulliSubsetProb (bernoulliIncl hk ε Q y) S /
        bernoulliRefinement hk ε Q S

lemma bernoulliGarbling_nonneg {k m : ℕ} (hk : 1 ≤ k) (hm_pos : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {Q : DMC (Fin k) (Fin m)} (hLDP : IsEpsLDP ε Q) (S : Finset (Fin k)) (y : Fin m) :
    0 ≤ bernoulliGarbling hk hm_pos ε Q S y := by
  unfold bernoulliGarbling
  split_ifs
  · exact zero_le_one
  · exact le_refl 0
  · refine div_nonneg (mul_nonneg (minOutProb_nonneg hk Q y) ?_)
      ((bernoulliRefinement_mem hk hε hLDP).1 S)
    exact bernoulliSubsetProb_nonneg (bernoulliIncl_nonneg hk hε Q y)
      (bernoulliIncl_le_one hk hε hLDP y) S

lemma bernoulliGarbling_sum_one {k m : ℕ} (hk : 1 ≤ k) (hm_pos : 1 ≤ m) (ε : ℝ)
    (Q : DMC (Fin k) (Fin m)) (S : Finset (Fin k)) :
    ∑ y : Fin m, bernoulliGarbling hk hm_pos ε Q S y = 1 := by
  unfold bernoulliGarbling
  split_ifs with h0
  · simp
  · rw [← Finset.sum_div]
    exact div_self h0

/-- Lemma 2 (garbling identity): `Q(y | i) = ∑_S K(y | S) Q_μ(S | i)`. -/
theorem bernoulliRefinement_garbling {k m : ℕ} (hk : 1 ≤ k) (hm_pos : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) {Q : DMC (Fin k) (Fin m)} (hLDP : IsEpsLDP ε Q)
    (i : Fin k) (y : Fin m) :
    ∑ S : Finset (Fin k),
      bernoulliGarbling hk hm_pos ε Q S y *
      (staircaseChannel (Real.one_lt_exp_iff.mpr hε) (bernoulliRefinement hk ε Q)
        (bernoulliRefinement_mem hk hε hLDP)).trans i S = Q.trans i y := by
  have hterm : ∀ S : Finset (Fin k),
      bernoulliGarbling hk hm_pos ε Q S y *
        (bernoulliRefinement hk ε Q S * staircasePattern (Real.exp ε) S i) =
      minOutProb hk Q y * bernoulliSubsetProb (bernoulliIncl hk ε Q y) S *
        staircasePattern (Real.exp ε) S i := by
    intro S
    unfold bernoulliGarbling
    by_cases h0 : bernoulliRefinement hk ε Q S = 0
    · simp only [h0, ↓reduceIte, zero_mul, mul_zero]
      -- Since μ_S = ∑_y' (nonneg) = 0, each summand is 0
      have hsum0 : ∑ y' : Fin m, minOutProb hk Q y' *
          bernoulliSubsetProb (bernoulliIncl hk ε Q y') S = 0 := h0
      have hnn : ∀ y' ∈ Finset.univ, 0 ≤ minOutProb hk Q y' *
          bernoulliSubsetProb (bernoulliIncl hk ε Q y') S := fun y' _ =>
        mul_nonneg (minOutProb_nonneg hk Q y')
          (bernoulliSubsetProb_nonneg (bernoulliIncl_nonneg hk hε Q y')
            (bernoulliIncl_le_one hk hε hLDP y') S)
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 y (Finset.mem_univ y)
      rw [hy0, zero_mul]
    · simp only [h0, ↓reduceIte]
      field_simp
  simp only [staircaseChannel]
  simp_rw [hterm]
  have hfact : ∑ S : Finset (Fin k), minOutProb hk Q y *
        bernoulliSubsetProb (bernoulliIncl hk ε Q y) S *
        staircasePattern (Real.exp ε) S i =
      minOutProb hk Q y * ∑ S : Finset (Fin k),
        bernoulliSubsetProb (bernoulliIncl hk ε Q y) S *
        staircasePattern (Real.exp ε) S i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => by ring)
  rw [hfact, sum_bernoulliSubsetProb_pattern]
  by_cases hm : minOutProb hk Q y = 0
  · rw [hm, zero_mul, minOutProb_eq_zero_imp hk hLDP y hm i]
  · unfold bernoulliIncl
    simp only [hm, ↓reduceIte]
    have hδ : Real.exp ε - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)).ne'
    field_simp
    ring

/-! ### Lemma 2(1a): Finite-Sample KL Risk Data-Processing Inequality -/

/-- Output marginal `(Qp)(y) = ∑_i p_i Q(y | i)`. -/
def outputMarginal {k : ℕ} {α : Type*} [Fintype α] (Q : DMC (Fin k) α) (p : Fin k → ℝ) (y : α) : ℝ :=
  ∑ i : Fin k, p i * Q.trans i y

/-- Convexity of `q ↦ klNat p q` on positive vectors `q` under finite convex combinations. -/
lemma klNat_convex_sum {k : ℕ} {ι : Type*} (t : Finset ι) (p : Fin k → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (w : ι → ℝ) (hw_nn : ∀ r ∈ t, 0 ≤ w r) (hw_sum : ∑ r ∈ t, w r = 1)
    (q : ι → Fin k → ℝ) (hq_pos : ∀ r ∈ t, ∀ i, 0 < q r i) :
    klNat p (fun i => ∑ r ∈ t, w r * q r i) ≤ ∑ r ∈ t, w r * klNat p (q r) := by
  have hqbar_pos : ∀ i, 0 < ∑ r ∈ t, w r * q r i := by
    intro i
    by_contra hle
    push Not at hle
    have h0 : ∑ r ∈ t, w r * q r i = 0 :=
      le_antisymm hle (Finset.sum_nonneg (fun r hr => mul_nonneg (hw_nn r hr) (hq_pos r hr i).le))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r hr => mul_nonneg (hw_nn r hr) (hq_pos r hr i).le)).mp h0
    have hsum0 : ∑ r ∈ t, w r = 0 := Finset.sum_eq_zero (fun r hr => by
      rcases mul_eq_zero.mp (hall r hr) with h | h
      · exact h
      · exact absurd h (hq_pos r hr i).ne')
    linarith
  unfold klNat
  have hterm : ∀ i : Fin k,
      (if p i = 0 then 0 else p i * Real.log (p i / ∑ r ∈ t, w r * q r i)) ≤
      ∑ r ∈ t, w r * (if p i = 0 then 0 else p i * Real.log (p i / q r i)) := by
    intro i
    by_cases hpi : p i = 0
    · simp [hpi]
    · simp only [hpi, ↓reduceIte]
      have hpipos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hpi)
      have hconv := (phi_convex_v (hp_nn i)).map_sum_le (t := t)
        (w := w) (p := fun r => q r i) hw_nn hw_sum
        (fun r hr => Set.mem_Ioi.mpr (hq_pos r hr i))
      simp only [smul_eq_mul, phi_of_pos hpipos] at hconv
      have hrhs : ∑ r ∈ t, w r * (p i * Real.log (p i / q r i) - p i + q r i) =
          (∑ r ∈ t, w r * (p i * Real.log (p i / q r i))) - p i + ∑ r ∈ t, w r * q r i := by
        have h1 : ∀ r ∈ t, w r * (p i * Real.log (p i / q r i) - p i + q r i) =
            w r * (p i * Real.log (p i / q r i)) - w r * p i + w r * q r i := fun r _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hw_sum, one_mul]
      linarith
  calc ∑ i : Fin k, (if p i = 0 then 0 else p i * Real.log (p i / ∑ r ∈ t, w r * q r i))
      ≤ ∑ i : Fin k, ∑ r ∈ t, w r * (if p i = 0 then 0 else p i * Real.log (p i / q r i)) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = ∑ r ∈ t, ∑ i : Fin k, w r * (if p i = 0 then 0 else p i * Real.log (p i / q r i)) :=
        Finset.sum_comm
    _ = ∑ r ∈ t, w r * ∑ i : Fin k, (if p i = 0 then 0 else p i * Real.log (p i / q r i)) := by
        refine Finset.sum_congr rfl (fun r _ => by rw [Finset.mul_sum])

/-- Generic finite-sample KL risk data-processing inequality for any garbling `Q₂ = K ∘ Q₁`. -/
lemma klNat_risk_dpi_of_garbling {k n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (Q₁ : DMC (Fin k) α) (Q₂ : DMC (Fin k) β) (K : α → β → ℝ)
    (hK_nn : ∀ a b, 0 ≤ K a b) (hK_sum : ∀ a, ∑ b : β, K a b = 1)
    (hgarb : ∀ i b, ∑ a : α, K a b * Q₁.trans i a = Q₂.trans i b)
    (est : (Fin n → β) → ProbDist (Fin k))
    (hest : ∀ y a, 0 < (est y).pmf a) :
    ∃ est' : (Fin n → α) → ProbDist (Fin k),
      (∀ s a, 0 < (est' s).pmf a) ∧
      ∀ P : ProbDist (Fin k),
        (∑ s : Fin n → α,
          (∏ r : Fin n, outputMarginal Q₁ P.pmf (s r)) * klNat P.pmf (est' s).pmf) ≤
        (∑ y : Fin n → β,
          (∏ r : Fin n, outputMarginal Q₂ P.pmf (y r)) * klNat P.pmf (est y).pmf) := by
  have hK_prod_nn : ∀ (s : Fin n → α) (y : Fin n → β),
      0 ≤ ∏ r : Fin n, K (s r) (y r) := fun s y =>
    Finset.prod_nonneg (fun r _ => hK_nn (s r) (y r))
  have hK_prod_sum : ∀ (s : Fin n → α),
      ∑ y : Fin n → β, ∏ r : Fin n, K (s r) (y r) = 1 := by
    intro s
    rw [← Fintype.prod_sum (fun r y => K (s r) y)]
    simp [hK_sum]
  let est' : (Fin n → α) → ProbDist (Fin k) := fun s =>
    { pmf := fun a => ∑ y : Fin n → β, (∏ r : Fin n, K (s r) (y r)) * (est y).pmf a
      nonneg := fun a => Finset.sum_nonneg (fun y _ => mul_nonneg (hK_prod_nn s y) ((est y).nonneg a))
      sum_one := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, (est _).sum_one, mul_one]
        exact hK_prod_sum s }
  refine ⟨est', ?_, ?_⟩
  · intro s a
    by_contra hle
    push Not at hle
    have h0 : ∑ y : Fin n → β, (∏ r : Fin n, K (s r) (y r)) * (est y).pmf a = 0 :=
      le_antisymm hle (Finset.sum_nonneg (fun y _ => mul_nonneg (hK_prod_nn s y) (hest y a).le))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => mul_nonneg (hK_prod_nn s y) (hest y a).le)).mp h0
    have hsum0 : ∑ y : Fin n → β, ∏ r : Fin n, K (s r) (y r) = 0 :=
      Finset.sum_eq_zero (fun y hy => by
        rcases mul_eq_zero.mp (hall y hy) with h | h
        · exact h
        · exact absurd h (hest y a).ne')
    linarith [hK_prod_sum s]
  · intro P
    have hmarg : ∀ y : β,
        ∑ a : α, K a y * outputMarginal Q₁ P.pmf a = outputMarginal Q₂ P.pmf y := by
      intro y
      unfold outputMarginal
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hre : ∑ a : α, K a y * (P.pmf i * Q₁.trans i a) =
          P.pmf i * ∑ a : α, K a y * Q₁.trans i a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by ring)
      rw [hre, hgarb i y]
    have hconv_step : ∀ s : Fin n → α,
        klNat P.pmf (est' s).pmf ≤
          ∑ y : Fin n → β, (∏ r : Fin n, K (s r) (y r)) * klNat P.pmf (est y).pmf := by
      intro s
      exact klNat_convex_sum (Finset.univ : Finset (Fin n → β)) P.pmf P.nonneg
        (fun y => ∏ r : Fin n, K (s r) (y r))
        (fun y _ => hK_prod_nn s y) (hK_prod_sum s) (fun y => (est y).pmf) (fun y _ a => hest y a)
    have hpm_nn : ∀ s : Fin n → α,
        0 ≤ ∏ r : Fin n, outputMarginal Q₁ P.pmf (s r) := fun s =>
      Finset.prod_nonneg (fun r _ =>
        Finset.sum_nonneg (fun i _ => mul_nonneg (P.nonneg i) (Q₁.nonneg i _)))
    have hstep1 :
        ∑ s : Fin n → α,
          (∏ r : Fin n, outputMarginal Q₁ P.pmf (s r)) * klNat P.pmf (est' s).pmf ≤
        ∑ s : Fin n → α,
          (∏ r : Fin n, outputMarginal Q₁ P.pmf (s r)) *
            ∑ y : Fin n → β, (∏ r : Fin n, K (s r) (y r)) * klNat P.pmf (est y).pmf :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hconv_step s) (hpm_nn s))
    have hstep2 :
        ∑ s : Fin n → α,
          (∏ r : Fin n, outputMarginal Q₁ P.pmf (s r)) *
            ∑ y : Fin n → β, (∏ r : Fin n, K (s r) (y r)) * klNat P.pmf (est y).pmf =
        ∑ y : Fin n → β,
          (∑ s : Fin n → α,
            ∏ r : Fin n, K (s r) (y r) * outputMarginal Q₁ P.pmf (s r)) *
          klNat P.pmf (est y).pmf := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun r _ => mul_comm _ _)
    have hstep3 :
        ∑ y : Fin n → β,
          (∑ s : Fin n → α,
            ∏ r : Fin n, K (s r) (y r) * outputMarginal Q₁ P.pmf (s r)) *
          klNat P.pmf (est y).pmf =
        ∑ y : Fin n → β,
          (∏ r : Fin n, outputMarginal Q₂ P.pmf (y r)) * klNat P.pmf (est y).pmf := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      congr 1
      rw [← Fintype.prod_sum (fun r a => K a (y r) * outputMarginal Q₁ P.pmf a)]
      refine Finset.prod_congr rfl (fun r _ => hmarg (y r))
    linarith

/-- Lemma 2(1a): For every `n ≥ 1`, any full-support estimator `est` for `Q` induces a
    full-support estimator `est'` for `Q_μ` with `≤` expected KL risk at every `p ∈ Δ_k`. -/
theorem bernoulliRefinement_klNat_risk_le {k m n : ℕ} (hk : 1 ≤ k) (hm_pos : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) {Q : DMC (Fin k) (Fin m)} (hLDP : IsEpsLDP ε Q)
    (est : (Fin n → Fin m) → ProbDist (Fin k))
    (hest : ∀ y a, 0 < (est y).pmf a) :
    let Qμ := staircaseChannel (Real.one_lt_exp_iff.mpr hε) (bernoulliRefinement hk ε Q)
                (bernoulliRefinement_mem hk hε hLDP)
    ∃ est' : (Fin n → Finset (Fin k)) → ProbDist (Fin k),
      (∀ s a, 0 < (est' s).pmf a) ∧
      ∀ P : ProbDist (Fin k),
        (∑ s : Fin n → Finset (Fin k),
          (∏ r : Fin n, outputMarginal Qμ P.pmf (s r)) * klNat P.pmf (est' s).pmf) ≤
        (∑ y : Fin n → Fin m,
          (∏ r : Fin n, outputMarginal Q P.pmf (y r)) * klNat P.pmf (est y).pmf) :=
  klNat_risk_dpi_of_garbling _ Q (bernoulliGarbling hk hm_pos ε Q)
    (bernoulliGarbling_nonneg hk hm_pos hε hLDP)
    (bernoulliGarbling_sum_one hk hm_pos ε Q)
    (bernoulliRefinement_garbling hk hm_pos hε hLDP)
    est hest

/-! ### Lemma 2(1b): Fisher Information Data-Processing Inequality -/

/-- Unreduced Fisher quadratic form `hᵀ M(p, Q) h = ∑_{(Qp)(y) > 0} (Qh)_y^2 / (Qp)_y`. -/
noncomputable def fisherQuadForm {k : ℕ} {α : Type*} [Fintype α]
    (Q : DMC (Fin k) α) (p h : Fin k → ℝ) : ℝ :=
  ∑ y : α, if outputMarginal Q p y = 0 then 0
           else (outputMarginal Q h y) ^ 2 / outputMarginal Q p y

/-- Lemma 2(1b): `hᵀ M(p, Q) h ≤ hᵀ M(p, Q_μ) h` for all `p ∈ Δ_k` and `h ∈ ℝ^k`. -/
theorem bernoulliRefinement_fisher_dpi {k m : ℕ} (hk : 1 ≤ k) (hm_pos : 1 ≤ m)
    {ε : ℝ} (hε : 0 < ε) {Q : DMC (Fin k) (Fin m)} (hLDP : IsEpsLDP ε Q)
    (p : Fin k → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (h : Fin k → ℝ) :
    let Qμ := staircaseChannel (Real.one_lt_exp_iff.mpr hε) (bernoulliRefinement hk ε Q)
                (bernoulliRefinement_mem hk hε hLDP)
    fisherQuadForm Q p h ≤ fisherQuadForm Qμ p h := by
  intro Qμ
  let K := bernoulliGarbling hk hm_pos ε Q
  have hK_nn : ∀ S y, 0 ≤ K S y := bernoulliGarbling_nonneg hk hm_pos hε hLDP
  have hK_sum : ∀ S, ∑ y : Fin m, K S y = 1 := bernoulliGarbling_sum_one hk hm_pos ε Q
  have hQp_nn : ∀ S, 0 ≤ outputMarginal Qμ p S := fun S =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp_nn i) (Qμ.nonneg i S))
  have hmarg : ∀ (v : Fin k → ℝ) (y : Fin m),
      ∑ S : Finset (Fin k), K S y * outputMarginal Qμ v S = outputMarginal Q v y := by
    intro v y
    unfold outputMarginal
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hre : ∑ S : Finset (Fin k), K S y * (v i * Qμ.trans i S) =
        v i * ∑ S : Finset (Fin k), K S y * Qμ.trans i S := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => by ring)
    rw [hre, bernoulliRefinement_garbling hk hm_pos hε hLDP i y]
  -- If (Qμ p)(S) = 0, then μ_S = 0 (since w_S(i) > 0 and p is nonnegative... wait: what if p_i = 0 for all i? Then Qμ h could be nonzero unless Qμ(S|i) = 0!)
  -- Actually for Qμ, Qμ(S|i) = μ_S w_S(i) with w_S(i) > 0, so (Qμ p)(S) = μ_S * ∑ p_i w_S(i).
  -- For general p with ∑ p_i > 0, ∑ p_i w_S(i) ≥ ∑ p_i > 0, so (Qμ p)(S) = 0 ↔ μ_S = 0 → (Qμ h)(S) = 0!
  -- Wait: if p = 0 identically, both sides are 0!
  by_cases hp0 : ∀ i, p i = 0
  · have h1 : ∀ y, outputMarginal Q p y = 0 := fun y => by simp [outputMarginal, hp0]
    have h2 : ∀ S, outputMarginal Qμ p S = 0 := fun S => by simp [outputMarginal, hp0]
    simp [fisherQuadForm, h1, h2]
  · push_neg at hp0
    obtain ⟨i₀, hi₀⟩ := hp0
    have hi₀_pos : 0 < p i₀ := lt_of_le_of_ne (hp_nn i₀) (Ne.symm hi₀)
    have hE : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
    have hQμ_zero : ∀ S, outputMarginal Qμ p S = 0 → outputMarginal Qμ h S = 0 := by
      intro S hS
      have hfactor : outputMarginal Qμ p S =
          bernoulliRefinement hk ε Q S * ∑ i : Fin k, p i * staircasePattern (Real.exp ε) S i := by
        unfold outputMarginal
        simp only [Qμ, staircaseChannel]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have hsum_pos : 0 < ∑ i : Fin k, p i * staircasePattern (Real.exp ε) S i :=
        Finset.sum_pos' (fun i _ => mul_nonneg (hp_nn i) (staircasePattern_pos hE S i).le)
          ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀_pos (staircasePattern_pos hE S i₀)⟩
      rw [hfactor] at hS
      have hμ0 : bernoulliRefinement hk ε Q S = 0 :=
        (mul_eq_zero.mp hS).resolve_right hsum_pos.ne'
      unfold outputMarginal
      simp [Qμ, staircaseChannel, hμ0]
    -- Per-output Cauchy-Schwarz
    have hy_le : ∀ y : Fin m,
        (if outputMarginal Q p y = 0 then 0
         else (outputMarginal Q h y) ^ 2 / outputMarginal Q p y) ≤
        ∑ S : Finset (Fin k), K S y *
          (if outputMarginal Qμ p S = 0 then 0
           else (outputMarginal Qμ h S) ^ 2 / outputMarginal Qμ p S) := by
      intro y
      split_ifs with hQpy
      · refine Finset.sum_nonneg (fun S _ => mul_nonneg (hK_nn S y) ?_)
        split_ifs
        · exact le_refl 0
        · exact div_nonneg (sq_nonneg _) (hQp_nn S)
      · have hQpy_pos : 0 < outputMarginal Q p y :=
          lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_nonneg (hp_nn i) (Q.nonneg i y)))
            (Ne.symm hQpy)
        rw [div_le_iff₀ hQpy_pos]
        -- Cauchy-Schwarz: (∑_S a_S b_S)^2 ≤ (∑_S a_S^2)(∑_S b_S^2)
        let a : Finset (Fin k) → ℝ := fun S => Real.sqrt (K S y * outputMarginal Qμ p S)
        let b : Finset (Fin k) → ℝ := fun S =>
          if outputMarginal Qμ p S = 0 then 0
          else Real.sqrt (K S y) * outputMarginal Qμ h S / Real.sqrt (outputMarginal Qμ p S)
        have hab : ∑ S : Finset (Fin k), a S * b S = outputMarginal Q h y := by
          rw [← hmarg h y]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          dsimp only [a, b]
          by_cases hS : outputMarginal Qμ p S = 0
          · simp [hS, hQμ_zero S hS]
          · simp only [hS, ↓reduceIte]
            have hSpos : 0 < outputMarginal Qμ p S := lt_of_le_of_ne (hQp_nn S) (Ne.symm hS)
            rw [Real.sqrt_mul (hK_nn S y)]
            have hsq : Real.sqrt (K S y) * Real.sqrt (K S y) = K S y :=
              Real.mul_self_sqrt (hK_nn S y)
            have hsqp : Real.sqrt (outputMarginal Qμ p S) ≠ 0 :=
              (Real.sqrt_pos.mpr hSpos).ne'
            field_simp
            rw [Real.sq_sqrt (hK_nn S y)]
            ring
        have ha2 : ∑ S : Finset (Fin k), (a S) ^ 2 = outputMarginal Q p y := by
          rw [← hmarg p y]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          dsimp only [a]
          exact Real.sq_sqrt (mul_nonneg (hK_nn S y) (hQp_nn S))
        have hb2 : ∑ S : Finset (Fin k), (b S) ^ 2 =
            ∑ S : Finset (Fin k), K S y *
              (if outputMarginal Qμ p S = 0 then 0
               else (outputMarginal Qμ h S) ^ 2 / outputMarginal Qμ p S) := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          dsimp only [b]
          by_cases hS : outputMarginal Qμ p S = 0
          · simp [hS]
          · simp only [hS, ↓reduceIte]
            have hSpos : 0 < outputMarginal Qμ p S := lt_of_le_of_ne (hQp_nn S) (Ne.symm hS)
            rw [div_pow, mul_pow, Real.sq_sqrt (hK_nn S y), Real.sq_sqrt hSpos.le]
            ring
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
        rw [hab, ha2, hb2] at hcs
        linarith
    calc fisherQuadForm Q p h
        ≤ ∑ y : Fin m, ∑ S : Finset (Fin k), K S y *
            (if outputMarginal Qμ p S = 0 then 0
             else (outputMarginal Qμ h S) ^ 2 / outputMarginal Qμ p S) :=
          Finset.sum_le_sum (fun y _ => hy_le y)
      _ = ∑ S : Finset (Fin k), (∑ y : Fin m, K S y) *
            (if outputMarginal Qμ p S = 0 then 0
             else (outputMarginal Qμ h S) ^ 2 / outputMarginal Qμ p S) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun S _ => by rw [Finset.sum_mul])
      _ = fisherQuadForm Qμ p h := by
          simp_rw [hK_sum, one_mul]; rfl

/-! ### Lemma 2(2): `S_k`-Equivariance of Bernoulli Refinement -/

/-- A channel `Q` is permutation-equivariant if for every input permutation `π`, there exists
    an output permutation `π̃` such that `Q(π̃(y) | π(x)) = Q(y | x)`. -/
def IsSymmetricChannel {k m : ℕ} (Q : DMC (Fin k) (Fin m)) : Prop :=
  ∀ π : Equiv.Perm (Fin k), ∃ π' : Equiv.Perm (Fin m),
    ∀ x y, Q.trans (π x) (π' y) = Q.trans x y

/-- Lemma 2(2): If `Q` is permutation-equivariant, then its Bernoulli refinement `μ` is
    permutation-invariant (`μ(π(S)) = μ(S)` for all `π ∈ S_k`). -/
theorem bernoulliRefinement_equivariant {k m : ℕ} (hk : 1 ≤ k) (ε : ℝ)
    {Q : DMC (Fin k) (Fin m)} (hsym : IsSymmetricChannel Q)
    (π : Equiv.Perm (Fin k)) (S : Finset (Fin k)) :
    bernoulliRefinement hk ε Q (S.map π.toEmbedding) = bernoulliRefinement hk ε Q S := by
  obtain ⟨π', hπ'⟩ := hsym π
  unfold bernoulliRefinement
  refine (Fintype.sum_equiv π' _ _ (fun y => ?_)).symm
  have hmin : minOutProb hk Q (π' y) = minOutProb hk Q y := by
    unfold minOutProb
    apply le_antisymm
    · refine (Finset.le_inf'_iff _ _).mpr (fun i _ => ?_)
      have := Finset.inf'_le (fun j : Fin k => Q.trans j (π' y)) (Finset.mem_univ (π i))
      rwa [hπ' i y] at this
    · refine (Finset.le_inf'_iff _ _).mpr (fun i _ => ?_)
      have := Finset.inf'_le (fun j : Fin k => Q.trans j y) (Finset.mem_univ (π.symm i))
      have h' := hπ' (π.symm i) y
      simp only [Equiv.apply_symm_apply] at h'
      rwa [← h'] at this
  have hincl : ∀ i : Fin k, bernoulliIncl hk ε Q (π' y) (π i) = bernoulliIncl hk ε Q y i := by
    intro i
    unfold bernoulliIncl
    rw [hmin, hπ' i y]
  have hsub : bernoulliSubsetProb (bernoulliIncl hk ε Q (π' y)) (S.map π.toEmbedding) =
      bernoulliSubsetProb (bernoulliIncl hk ε Q y) S := by
    unfold bernoulliSubsetProb
    congr 1
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => by simp only [Equiv.coe_toEmbedding]; exact hincl i)
    · have hcompl : (S.map π.toEmbedding)ᶜ = Sᶜ.map π.toEmbedding := by
        ext j; simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro hj
          refine ⟨π.symm j, ?_, Equiv.apply_symm_apply π j⟩
          intro hmem; exact hj ⟨π.symm j, hmem, Equiv.apply_symm_apply π j⟩
        · rintro ⟨i, hi, rfl⟩ ⟨i', hi', heq⟩
          exact hi (π.injective heq ▸ hi')
      rw [hcompl, Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => by simp only [Equiv.coe_toEmbedding, hincl i])
  rw [hmin, hsub]

/-! ### Lemma 2(3): Characterization of `t(μ) = 0` -/

/-- A channel `Q` is obtained from `Q_1` by input-independent splitting of outputs and possible
    addition of unused (zero-probability) labels. -/
def IsSplitKRR {k m : ℕ} (ε : ℝ) (Q : DMC (Fin k) (Fin m)) : Prop :=
  (∀ y : Fin m, (∀ x, Q.trans x y = 0) ∨
    ∃ (i₀ : Fin k) (c : ℝ), 0 < c ∧ ∀ x, Q.trans x y = c * staircasePattern (Real.exp ε) {i₀} x)

/-- Lemma 2(3): For `k ≥ 2` and `ε > 0`, `t(μ) = 0` iff `Q` is obtained from `Q_1` by
    input-independent splitting of outputs and possible addition of unused labels. -/
theorem bernoulliRefinement_t_zero_iff {k m : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {Q : DMC (Fin k) (Fin m)} (hLDP : IsEpsLDP ε Q) :
    nonSingletonWeight k (Real.exp ε) (bernoulliRefinement (by omega : 1 ≤ k) ε Q) = 0 ↔
      IsSplitKRR ε Q := by
  have hk1 : 1 ≤ k := by omega
  have hE : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hδ : 0 < Real.exp ε - 1 := sub_pos.mpr hE
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hμ := bernoulliRefinement_mem hk1 hε hLDP
  rw [nonSingletonWeight_eq_sum hk1 hμ]
  have hterm_nn : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card ≠ 1),
      0 ≤ bernoulliRefinement hk1 ε Q S *
        (1 + (Real.exp ε - 1) * (S.card : ℝ) / (k : ℝ)) := by
    intro S _
    refine mul_nonneg (hμ.1 S) ?_
    have : 0 ≤ (Real.exp ε - 1) * (S.card : ℝ) / (k : ℝ) := by positivity
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg hterm_nn]
  constructor
  · intro hall y
    by_cases hm : minOutProb hk1 Q y = 0
    · left; exact minOutProb_eq_zero_imp hk1 hLDP y hm
    · right
      have hmpos : 0 < minOutProb hk1 Q y :=
        lt_of_le_of_ne (minOutProb_nonneg hk1 Q y) (Ne.symm hm)
      have hlam0 : ∀ S : Finset (Fin k), S.card ≠ 1 →
          bernoulliSubsetProb (bernoulliIncl hk1 ε Q y) S = 0 := by
        intro S hS
        have hS0 := hall S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)
        have hfac_pos : 0 < 1 + (Real.exp ε - 1) * (S.card : ℝ) / (k : ℝ) := by
          have : 0 ≤ (Real.exp ε - 1) * (S.card : ℝ) / (k : ℝ) := by positivity
          linarith
        have hμ0 : bernoulliRefinement hk1 ε Q S = 0 :=
          (mul_eq_zero.mp hS0).resolve_right hfac_pos.ne'
        have hnn_y : ∀ y' ∈ Finset.univ, 0 ≤ minOutProb hk1 Q y' *
            bernoulliSubsetProb (bernoulliIncl hk1 ε Q y') S := fun y' _ =>
          mul_nonneg (minOutProb_nonneg hk1 Q y')
            (bernoulliSubsetProb_nonneg (bernoulliIncl_nonneg hk1 hε Q y')
              (bernoulliIncl_le_one hk1 hε hLDP y') S)
        have hy0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_y).mp hμ0 y (Finset.mem_univ y)
        exact (mul_eq_zero.mp hy0).resolve_left hmpos.ne'
      -- Use the variance + squared bias identity
      have hsq0 : ∑ S : Finset (Fin k),
          bernoulliSubsetProb (bernoulliIncl hk1 ε Q y) S * ((S.card : ℝ) - 1) ^ 2 = 0 := by
        refine Finset.sum_eq_zero (fun S _ => ?_)
        by_cases hS : S.card = 1
        · simp [hS]
        · rw [hlam0 S hS, zero_mul]
      rw [sum_bernoulliSubsetProb_card_sub_one_sq] at hsq0
      have hvar_nn : 0 ≤ ∑ i : Fin k, bernoulliIncl hk1 ε Q y i *
          (1 - bernoulliIncl hk1 ε Q y i) :=
        Finset.sum_nonneg (fun i _ => mul_nonneg (bernoulliIncl_nonneg hk1 hε Q y i)
          (sub_nonneg.mpr (bernoulliIncl_le_one hk1 hε hLDP y i)))
      have hvar0 : ∑ i : Fin k, bernoulliIncl hk1 ε Q y i *
          (1 - bernoulliIncl hk1 ε Q y i) = 0 := by nlinarith [sq_nonneg ((∑ i : Fin k, bernoulliIncl hk1 ε Q y i) - 1)]
      have hsum1 : ∑ i : Fin k, bernoulliIncl hk1 ε Q y i = 1 := by
        have : ((∑ i : Fin k, bernoulliIncl hk1 ε Q y i) - 1) ^ 2 = 0 := by linarith
        nlinarith
      have h01 : ∀ i : Fin k, bernoulliIncl hk1 ε Q y i = 0 ∨ bernoulliIncl hk1 ε Q y i = 1 := by
        intro i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
          mul_nonneg (bernoulliIncl_nonneg hk1 hε Q y j)
            (sub_nonneg.mpr (bernoulliIncl_le_one hk1 hε hLDP y j)))).mp hvar0 i (Finset.mem_univ i)
        rcases mul_eq_zero.mp hi with h | h
        · left; exact h
        · right; linarith
      -- Since ∑ r_{y,i} = 1 and each r_{y,i} ∈ {0, 1}, there exists a unique i₀ with r_{y,i₀} = 1
      have hex : ∃ i₀ : Fin k, bernoulliIncl hk1 ε Q y i₀ = 1 := by
        by_contra hnone
        push_neg at hnone
        have hall0 : ∀ i : Fin k, bernoulliIncl hk1 ε Q y i = 0 := fun i =>
          (h01 i).resolve_right (hnone i)
        simp [hall0] at hsum1
      obtain ⟨i₀, hi₀⟩ := hex
      have huniq : ∀ x : Fin k, x ≠ i₀ → bernoulliIncl hk1 ε Q y x = 0 := by
        intro x hxi₀
        rcases h01 x with h | h
        · exact h
        · exfalso
          have hge : bernoulliIncl hk1 ε Q y i₀ + bernoulliIncl hk1 ε Q y x ≤
              ∑ i : Fin k, bernoulliIncl hk1 ε Q y i := by
            have hsub : ({i₀, x} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun i _ _ => bernoulliIncl_nonneg hk1 hε Q y i)
            rwa [Finset.sum_pair hxi₀.symm] at this
          linarith
      refine ⟨i₀, minOutProb hk1 Q y, hmpos, fun x => ?_⟩
      have hrec : Q.trans x y = minOutProb hk1 Q y * (1 + (Real.exp ε - 1) * bernoulliIncl hk1 ε Q y x) := by
        unfold bernoulliIncl
        simp only [hm, ↓reduceIte]
        have hδne : Real.exp ε - 1 ≠ 0 := hδ.ne'
        field_simp; ring
      rw [hrec]
      by_cases hx : x = i₀
      · subst hx; rw [hi₀]; simp [staircasePattern]
      · rw [huniq x hx]; simp [staircasePattern, hx]
  · intro hsplit S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    suffices hμ0 : bernoulliRefinement hk1 ε Q S = 0 by rw [hμ0, zero_mul]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    rcases hsplit y with hzero | ⟨i₀, c, hc, hval⟩
    · have hm0 : minOutProb hk1 Q y = 0 :=
        le_antisymm (le_trans (minOutProb_le hk1 Q y ⟨0, hk1⟩) (by rw [hzero]))
          (minOutProb_nonneg hk1 Q y)
      rw [hm0, zero_mul]
    · -- Compute minOutProb = c (since k ≥ 2, there is j ≠ i₀ with Q(y|j) = c)
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, j₀ ≠ i₀ := by
        by_cases h0 : (⟨0, by omega⟩ : Fin k) = i₀
        · exact ⟨⟨1, by omega⟩, fun h => by
            have := congrArg Fin.val (h.trans h0.symm)
            simp at this⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      have hmin_eq : minOutProb hk1 Q y = c := by
        apply le_antisymm
        · calc minOutProb hk1 Q y ≤ Q.trans j₀ y := minOutProb_le hk1 Q y j₀
            _ = c * staircasePattern (Real.exp ε) {i₀} j₀ := hval j₀
            _ = c := by simp [staircasePattern, hj₀]
        · refine (Finset.le_inf'_iff _ _).mpr (fun i _ => ?_)
          rw [hval i]; unfold staircasePattern
          split_ifs <;> nlinarith
      have hincl : ∀ i : Fin k, bernoulliIncl hk1 ε Q y i = if i = i₀ then 1 else 0 := by
        intro i
        unfold bernoulliIncl
        rw [hmin_eq, if_neg hc.ne', hval i]
        unfold staircasePattern
        by_cases hi : i = i₀
        · subst hi; simp only [Finset.mem_singleton, ↓reduceIte]
          have hδne : Real.exp ε - 1 ≠ 0 := hδ.ne'
          field_simp
        · simp only [Finset.mem_singleton, hi, ↓reduceIte]
          field_simp; ring
      have hlam0 : bernoulliSubsetProb (bernoulliIncl hk1 ε Q y) S = 0 := by
        unfold bernoulliSubsetProb
        by_cases hi₀ : i₀ ∈ S
        · -- Since S.card ≠ 1 and i₀ ∈ S, there exists j ∈ S with j ≠ i₀
          have hgt : 1 < S.card := by
            have hge : 1 ≤ S.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
            omega
          obtain ⟨j, hjS, hji⟩ := Finset.exists_mem_ne hgt i₀
          have hprod0 : ∏ l ∈ S, bernoulliIncl hk1 ε Q y l = 0 :=
            Finset.prod_eq_zero hjS (by rw [hincl j, if_neg hji])
          rw [hprod0, zero_mul]
        · have hi₀' : i₀ ∈ Sᶜ := Finset.mem_compl.mpr hi₀
          have hprod0 : ∏ l ∈ Sᶜ, (1 - bernoulliIncl hk1 ε Q y l) = 0 :=
            Finset.prod_eq_zero hi₀' (by rw [hincl i₀, if_pos rfl, sub_self])
          rw [hprod0, mul_zero]
      rw [hlam0, mul_zero]

/-! ### Compactness of `𝒰` and `𝒰_s`, and Rational Polytope `𝒫_s` (Theorem 1(2)) -/

/-- The staircase polytope `𝒰` is compact in `ℝ^{2^{[k]}}` (for `k ≥ 1`, `E > 1`). -/
theorem staircasePolytope_isCompact {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : 1 < E) :
    IsCompact { μ : Finset (Fin k) → ℝ | InStaircasePolytope k E μ } := by
  have hclosed : IsClosed { μ : Finset (Fin k) → ℝ | InStaircasePolytope k E μ } := by
    have heq : { μ : Finset (Fin k) → ℝ | InStaircasePolytope k E μ } =
        (⋂ S : Finset (Fin k), { μ | 0 ≤ μ S }) ∩
        (⋂ i : Fin k, { μ | ∑ S : Finset (Fin k), μ S * staircasePattern E S i = 1 }) := by
      ext μ; simp [InStaircasePolytope]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter (fun S => isClosed_le continuous_const (continuous_apply S))
    · refine isClosed_iInter (fun i => isClosed_eq ?_ continuous_const)
      fun_prop
  have hsub : { μ : Finset (Fin k) → ℝ | InStaircasePolytope k E μ } ⊆
      Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro μ hμ S _
    refine ⟨hμ.1 S, ?_⟩
    have hi0 := hμ.2 ⟨0, hk⟩
    have hle : μ S * staircasePattern E S ⟨0, hk⟩ ≤
        ∑ T : Finset (Fin k), μ T * staircasePattern E T ⟨0, hk⟩ :=
      Finset.single_le_sum (fun T _ => mul_nonneg (hμ.1 T) (staircasePattern_pos hE T ⟨0, hk⟩).le)
        (Finset.mem_univ S)
    have hpat : 1 ≤ staircasePattern E S ⟨0, hk⟩ := by
      unfold staircasePattern; split_ifs <;> linarith
    nlinarith [hμ.1 S]
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hclosed hsub

/-- Each single-layer face `𝒰_s` is compact. -/
theorem singleLayerFace_isCompact {k s : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : 1 < E) :
    IsCompact { μ : Finset (Fin k) → ℝ | InSingleLayerFace k s E μ } := by
  have hclosed : IsClosed { μ : Finset (Fin k) → ℝ | InSingleLayerFace k s E μ } := by
    have heq : { μ : Finset (Fin k) → ℝ | InSingleLayerFace k s E μ } =
        { μ | InStaircasePolytope k E μ } ∩
        (⋂ S : Finset (Fin k), ⋂ (_ : S.card ≠ s), { μ | μ S = 0 }) := by
      ext μ; simp [InSingleLayerFace]
    rw [heq]
    refine IsClosed.inter (staircasePolytope_isCompact hk hE).isClosed ?_
    exact isClosed_iInter (fun S => isClosed_iInter (fun _ =>
      isClosed_eq (continuous_apply S) continuous_const))
  exact (staircasePolytope_isCompact hk hE).of_isClosed_subset hclosed (fun _ h => h.1)

/-- The rational polytope `𝒫_s` of regular `s`-uniform probability distributions on `s`-subsets
    (Theorem 1(2), Appendix A). -/
def InRationalLayerPolytope (k s : ℕ) (ν : Finset (Fin k) → ℝ) : Prop :=
  (∀ S, 0 ≤ ν S) ∧
  (∀ S, S.card ≠ s → ν S = 0) ∧
  (∑ S : Finset (Fin k), ν S = 1) ∧
  (∀ i : Fin k, ∑ S : Finset (Fin k), (if i ∈ S then ν S else 0) = (s : ℝ) / (k : ℝ))

/-- Exact bijection between `𝒰_s` and the rational polytope `𝒫_s` via `μ = (k / (k + δ s)) ν`
    (Theorem 1(2), Appendix A). -/
theorem singleLayerFace_iff_rationalPolytope {k s : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : 1 < E)
    (μ : Finset (Fin k) → ℝ) :
    InSingleLayerFace k s E μ ↔
      ∃ ν : Finset (Fin k) → ℝ, InRationalLayerPolytope k s ν ∧
        ∀ S, μ S = ((k : ℝ) / ((k : ℝ) + (E - 1) * (s : ℝ))) * ν S := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hδ : 0 < E - 1 := sub_pos.mpr hE
  have hden_pos : 0 < (k : ℝ) + (E - 1) * (s : ℝ) := by positivity
  constructor
  · intro ⟨hμ, hsupp⟩
    let c : ℝ := ((k : ℝ) + (E - 1) * (s : ℝ)) / (k : ℝ)
    have hc_pos : 0 < c := div_pos hden_pos hkpos
    refine ⟨fun S => c * μ S, ⟨?_, ?_, ?_, ?_⟩, fun S => ?_⟩
    · intro S; exact mul_nonneg hc_pos.le (hμ.1 S)
    · intro S hS; dsimp only; rw [hsupp S hS, mul_zero]
    · -- ∑ μ_S = k / (k + δ s)
      have hsum : ∑ i : Fin k, ∑ S : Finset (Fin k), μ S * staircasePattern E S i = (k : ℝ) := by
        simp_rw [hμ.2]; simp
      rw [Finset.sum_comm] at hsum
      have hinner : ∀ S : Finset (Fin k),
          ∑ i : Fin k, μ S * staircasePattern E S i =
            μ S * ((k : ℝ) + (E - 1) * (s : ℝ)) := by
        intro S
        by_cases hS : S.card = s
        · rw [← Finset.mul_sum, sum_staircasePattern_eq, hS]
        · rw [hsupp S hS]; simp
      simp_rw [hinner, ← Finset.sum_mul] at hsum
      rw [← Finset.mul_sum]
      dsimp only [c]
      have htot : ∑ S : Finset (Fin k), μ S = (k : ℝ) / ((k : ℝ) + (E - 1) * (s : ℝ)) :=
        eq_div_of_mul_eq hden_pos.ne' hsum
      rw [htot]; field_simp
    · intro i
      have hi := hμ.2 i
      have hsplit : ∑ S : Finset (Fin k), μ S * staircasePattern E S i =
          (∑ S : Finset (Fin k), μ S) +
          (E - 1) * ∑ S : Finset (Fin k), (if i ∈ S then μ S else 0) := by
        simp_rw [staircasePattern_eq_one_add, mul_add, Finset.sum_add_distrib, mul_one]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
      have hsum_all : ∑ S : Finset (Fin k), μ S = (k : ℝ) / ((k : ℝ) + (E - 1) * (s : ℝ)) := by
        have hsum : ∑ j : Fin k, ∑ S : Finset (Fin k), μ S * staircasePattern E S j = (k : ℝ) := by
          simp_rw [hμ.2]; simp
        rw [Finset.sum_comm] at hsum
        have hinner : ∀ S : Finset (Fin k),
            ∑ j : Fin k, μ S * staircasePattern E S j =
              μ S * ((k : ℝ) + (E - 1) * (s : ℝ)) := by
          intro S
          by_cases hS : S.card = s
          · rw [← Finset.mul_sum, sum_staircasePattern_eq, hS]
          · rw [hsupp S hS]; simp
        simp_rw [hinner, ← Finset.sum_mul] at hsum
        exact eq_div_of_mul_eq hden_pos.ne' hsum
      rw [hsplit, hsum_all] at hi
      have hmem : ∑ S : Finset (Fin k), (if i ∈ S then μ S else 0) =
          (s : ℝ) / ((k : ℝ) + (E - 1) * (s : ℝ)) := by
        have h1 : (E - 1) * ∑ S : Finset (Fin k), (if i ∈ S then μ S else 0) =
            1 - (k : ℝ) / ((k : ℝ) + (E - 1) * (s : ℝ)) := by linarith
        have h2 : 1 - (k : ℝ) / ((k : ℝ) + (E - 1) * (s : ℝ)) =
            (E - 1) * ((s : ℝ) / ((k : ℝ) + (E - 1) * (s : ℝ))) := by field_simp; ring
        rw [h2] at h1
        exact mul_left_cancel₀ hδ.ne' h1
      have hre : ∑ S : Finset (Fin k), (if i ∈ S then c * μ S else 0) =
          c * ∑ S : Finset (Fin k), (if i ∈ S then μ S else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
      rw [hre, hmem]
      dsimp only [c]
      field_simp
    · dsimp only [c]; field_simp
  · rintro ⟨ν, ⟨hν_nn, hν_supp, hν_sum, hν_mem⟩, hμ_eq⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro S; rw [hμ_eq S]; exact mul_nonneg (div_nonneg hkpos.le hden_pos.le) (hν_nn S)
    · intro i
      simp_rw [hμ_eq, staircasePattern_eq_one_add]
      have hre : ∑ S : Finset (Fin k),
            ((k : ℝ) / ((k : ℝ) + (E - 1) * (s : ℝ))) * ν S *
              (1 + (E - 1) * if i ∈ S then 1 else 0) =
          ((k : ℝ) / ((k : ℝ) + (E - 1) * (s : ℝ))) *
            ((∑ S : Finset (Fin k), ν S) +
             (E - 1) * ∑ S : Finset (Fin k), (if i ∈ S then ν S else 0)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
      rw [hre, hν_sum, hν_mem i]
      field_simp
    · intro S hS; rw [hμ_eq S, hν_supp S hS, mul_zero]

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
