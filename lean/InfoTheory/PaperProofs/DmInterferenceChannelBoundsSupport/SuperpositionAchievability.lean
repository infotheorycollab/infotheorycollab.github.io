import InfoTheory.Bridge.ChannelAchievability
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.Problems.DmInterferenceChannelCapacity

/-!
# Operational Superposition Coding with Sequential Successive-Cancellation Decoding for DM-ICs

Proves that for any two-user DM-IC `W : InterferenceChannel X₁ X₂ Y₁ Y₂`, any blocklength
`n ≥ 1`, and any auxiliary law `P₁(x₁^n) P₂(u, x₂^n)` on `(X₁^n, U, X₂^n)`, every rate pair
`(R₁ / n, (R₂c + R₂p) / n)` satisfying
  `0 ≤ R₁ ≤ I(X₁^n; Y₁^n | U)`,
  `0 ≤ R₂c ≤ min (I(U; Y₁^n)) (I(U; Y₂^n))`,
  `0 ≤ R₂p ≤ I(X₂^n; Y₂^n | U)`
belongs to `icCapacityRegion W`, via superposition coding (cloud center `U`, satellite `X₂^n`,
independent user-1 codeword `X₁^n`) with sequential successive-cancellation decoding at both
receivers (`U` first, then `X₁^n` at receiver 1 and `X₂^n` at receiver 2), plus block padding
and closure.
-/

open Set Filter Topology InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.DmInterferenceChannelCapacity
open scoped BigOperators

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

private lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr 1; funext a; exact h a

private lemma sum_compl_eq_one_sub {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → ℝ) (h1 : ∑ a : α, f a = 1) :
    ∑ a : α, (if a ∉ S then f a else 0) = 1 - ∑ a ∈ S, f a := by
  have hS : ∑ a ∈ S, f a = ∑ a : α, if a ∈ S then f a else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hadd : (∑ a : α, if a ∉ S then f a else 0) + (∑ a : α, if a ∈ S then f a else 0) =
      ∑ a : α, f a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  linarith

/-! ### 1. Conditional channel and random cloud distribution -/

section CloudEnsemble

variable {U X : Type*} [Fintype U] [Fintype X]

/-- Conditional channel `P_{X | U}(x | u)` extracted from a joint distribution `Pux` on `U × X`
    (with an arbitrary fallback distribution on `X` when `P_U(u) = 0`). -/
noncomputable def icCondChannel [Nonempty X] (Pux : ProbDist (U × X)) : DMC U X where
  trans := fun u x => by
    classical
    exact if Pux.fst.pmf u = 0 then (if x = Classical.arbitrary X then 1 else 0)
    else Pux.pmf (u, x) / Pux.fst.pmf u
  nonneg := fun u x => by
    classical
    split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg (Pux.nonneg (u, x)) (Pux.fst.nonneg u)
  sum_one := fun u => by
    classical
    split_ifs with hu
    · simp
    · rw [← Finset.sum_div]
      have hsum : ∑ x : X, Pux.pmf (u, x) = Pux.fst.pmf u := rfl
      rw [hsum, div_self hu]

lemma icCondChannel_mul_fst [Nonempty X] (Pux : ProbDist (U × X)) (u : U) (x : X) :
    Pux.fst.pmf u * (icCondChannel Pux).trans u x = Pux.pmf (u, x) := by
  classical
  dsimp only [icCondChannel]
  by_cases hu : Pux.fst.pmf u = 0
  · rw [if_pos hu, hu, zero_mul]
    have hle : Pux.pmf (u, x) ≤ ∑ x' : X, Pux.pmf (u, x') :=
      Finset.single_le_sum (fun x' _ => Pux.nonneg (u, x')) (Finset.mem_univ x)
    have hsum : ∑ x' : X, Pux.pmf (u, x') = 0 := hu
    linarith [Pux.nonneg (u, x)]
  · rw [if_neg hu, mul_div_cancel₀ _ hu]

lemma icCondChannel_power_mul_iid [Nonempty X] (Pux : ProbDist (U × X)) (n : ℕ)
    (u : Fin n → U) (x : Fin n → X) :
    (iidDist Pux.fst n).pmf u * ((icCondChannel Pux).power n).trans u x =
      (iidDist Pux n).pmf (fun i => (u i, x i)) := by
  unfold iidDist DMC.power
  dsimp only
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => icCondChannel_mul_fst Pux (u i) (x i)

lemma icCondChannel_power_eq_div [Nonempty X] (Pux : ProbDist (U × X)) (n : ℕ)
    (u : Fin n → U) (x : Fin n → X) (hu : (iidDist Pux.fst n).pmf u ≠ 0) :
    ((icCondChannel Pux).power n).trans u x =
      (iidDist Pux n).pmf (fun i => (u i, x i)) / (iidDist Pux.fst n).pmf u := by
  rw [eq_div_iff hu, mul_comm, icCondChannel_power_mul_iid]

/-- A single superposition cloud: cloud center `u ∈ U^n` and `M` satellites `xs : Fin M → X^n`. -/
abbrev IcCloudCode (U X : Type*) (n M : ℕ) :=
  (Fin n → U) × (Fin M → Fin n → X)

/-- Distribution of a single random cloud `(U^n, (X^n(1), …, X^n(M)))`. -/
noncomputable def icCloudDist [Nonempty X] (Pux : ProbDist (U × X)) (n M : ℕ) :
    ProbDist (IcCloudCode U X n M) where
  pmf := fun c => (iidDist Pux.fst n).pmf c.1 *
    ∏ m : Fin M, ((icCondChannel Pux).power n).trans c.1 (c.2 m)
  nonneg := fun c => mul_nonneg ((iidDist Pux.fst n).nonneg c.1)
    (Finset.prod_nonneg fun m _ => ((icCondChannel Pux).power n).nonneg c.1 (c.2 m))
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u : Fin n → U,
        ∑ xs : Fin M → Fin n → X,
          (iidDist Pux.fst n).pmf u *
            ∏ m : Fin M, ((icCondChannel Pux).power n).trans u (xs m) =
        (iidDist Pux.fst n).pmf u := fun u => by
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have h1 : ∏ _m : Fin M, ∑ x : Fin n → X, ((icCondChannel Pux).power n).trans u x = 1 :=
        Finset.prod_eq_one fun _ _ => ((icCondChannel Pux).power n).sum_one u
      rw [h1, mul_one]
    simp_rw [hinner]
    exact (iidDist Pux.fst n).sum_one

private lemma sum_pi_prod_mul_single {α : Type*} [Fintype α] {M : ℕ}
    (Q : ProbDist α) (m₀ : Fin M) (f : α → ℝ) :
    ∑ xs : Fin M → α, (∏ m : Fin M, Q.pmf (xs m)) * f (xs m₀) =
      ∑ x : α, Q.pmf x * f x := by
  classical
  have hterm : ∀ xs : Fin M → α,
      (∏ m : Fin M, Q.pmf (xs m)) * f (xs m₀) =
        ∏ m : Fin M, (if m = m₀ then Q.pmf (xs m) * f (xs m) else Q.pmf (xs m)) := fun xs => by
    rw [Finset.prod_ite, Finset.filter_eq' _ m₀, if_pos (Finset.mem_univ m₀),
      Finset.prod_singleton]
    have hne : (Finset.univ.filter (fun m : Fin M => ¬ m = m₀)) = Finset.univ.erase m₀ := by
      ext m; simp
    rw [hne, mul_comm (Q.pmf (xs m₀) * f (xs m₀)), ← mul_assoc,
      Finset.prod_erase_mul _ _ (Finset.mem_univ m₀)]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun m x => if m = m₀ then Q.pmf x * f x else Q.pmf x)]
  rw [Finset.prod_eq_single m₀]
  · simp
  · intro m _ hm; simp [hm, Q.sum_one]
  · intro h; exact (h (Finset.mem_univ m₀)).elim

private lemma sum_pi_prod_mul_pair {α : Type*} [Fintype α] {M : ℕ}
    (Q : ProbDist α) (m₁ m₂ : Fin M) (hne : m₂ ≠ m₁) (f g : α → ℝ) :
    ∑ xs : Fin M → α, (∏ m : Fin M, Q.pmf (xs m)) * (f (xs m₁) * g (xs m₂)) =
      (∑ x : α, Q.pmf x * f x) * (∑ x : α, Q.pmf x * g x) := by
  classical
  have hterm : ∀ xs : Fin M → α,
      (∏ m : Fin M, Q.pmf (xs m)) * (f (xs m₁) * g (xs m₂)) =
        ∏ m : Fin M,
          (if m = m₁ then Q.pmf (xs m) * f (xs m)
           else if m = m₂ then Q.pmf (xs m) * g (xs m)
           else Q.pmf (xs m)) := fun xs => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₁),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₂⟩)]
    have h1 : (∏ m ∈ (Finset.univ.erase m₁).erase m₂,
        if m = m₁ then Q.pmf (xs m) * f (xs m)
        else if m = m₂ then Q.pmf (xs m) * g (xs m)
        else Q.pmf (xs m)) =
        ∏ m ∈ (Finset.univ.erase m₁).erase m₂, Q.pmf (xs m) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm2 : m ≠ m₂ := (Finset.mem_erase.mp hm).1
      have hm1 : m ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      simp [hm1, hm2]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₁),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₂⟩)]
    simp only [↓reduceIte, hne, h1]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun m x =>
    if m = m₁ then Q.pmf x * f x else if m = m₂ then Q.pmf x * g x else Q.pmf x)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₁),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₂⟩)]
  have hrest : ∏ m ∈ (Finset.univ.erase m₁).erase m₂,
      (∑ x : α, if m = m₁ then Q.pmf x * f x else if m = m₂ then Q.pmf x * g x else Q.pmf x) = 1 := by
    refine Finset.prod_eq_one fun m hm => ?_
    have hm2 : m ≠ m₂ := (Finset.mem_erase.mp hm).1
    have hm1 : m ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    simp [hm1, hm2, Q.sum_one]
  simp only [↓reduceIte, hne, hrest, mul_one]

lemma icCloudDist_sum_single_sat [Nonempty X] (Pux : ProbDist (U × X)) (n M : ℕ)
    (m : Fin M) (f : (Fin n → U) → (Fin n → X) → ℝ) :
    ∑ c : IcCloudCode U X n M, (icCloudDist Pux n M).pmf c * f c.1 (c.2 m) =
      ∑ u : Fin n → U, ∑ x : Fin n → X, (iidDist Pux n).pmf (fun i => (u i, x i)) * f u x := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [icCloudDist, mul_assoc]
  rw [← Finset.mul_sum]
  let Q : ProbDist (Fin n → X) :=
    { pmf := ((icCondChannel Pux).power n).trans u
      nonneg := ((icCondChannel Pux).power n).nonneg u
      sum_one := ((icCondChannel Pux).power n).sum_one u }
  have hQ := sum_pi_prod_mul_single Q m (fun x => f u x)
  dsimp only [Q] at hQ
  rw [hQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, icCondChannel_power_mul_iid]

lemma icCloudDist_sum_pair_sat [Nonempty X] (Pux : ProbDist (U × X)) (n M : ℕ)
    (m m' : Fin M) (hne : m' ≠ m) (f g : (Fin n → U) → (Fin n → X) → ℝ) :
    ∑ c : IcCloudCode U X n M, (icCloudDist Pux n M).pmf c * (f c.1 (c.2 m) * g c.1 (c.2 m')) =
      ∑ u : Fin n → U,
        (∑ x : Fin n → X, (iidDist Pux n).pmf (fun i => (u i, x i)) * f u x) *
        (∑ x' : Fin n → X, ((icCondChannel Pux).power n).trans u x' * g u x') := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [icCloudDist, mul_assoc]
  rw [← Finset.mul_sum]
  let Q : ProbDist (Fin n → X) :=
    { pmf := ((icCondChannel Pux).power n).trans u
      nonneg := ((icCondChannel Pux).power n).nonneg u
      sum_one := ((icCondChannel Pux).power n).sum_one u }
  have hQ := sum_pi_prod_mul_pair Q m m' hne (fun x => f u x) (fun x' => g u x')
  dsimp only [Q] at hQ
  rw [hQ, ← mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, icCondChannel_power_mul_iid]

lemma icCloudDist_sum_center_only [Nonempty X] (Pux : ProbDist (U × X)) (n M : ℕ)
    (f : (Fin n → U) → ℝ) :
    ∑ c : IcCloudCode U X n M, (icCloudDist Pux n M).pmf c * f c.1 =
      ∑ u : Fin n → U, (iidDist Pux.fst n).pmf u * f u := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [icCloudDist, mul_right_comm ((iidDist Pux.fst n).pmf u), ← Finset.mul_sum]
  have h1 : ∑ xs : Fin M → Fin n → X,
      ∏ m : Fin M, ((icCondChannel Pux).power n).trans u (xs m) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => ((icCondChannel Pux).power n).sum_one u
  rw [h1, mul_one]

end CloudEnsemble

/-! ### 2. Three-way jointly weakly typical set and conditional packing bound -/

section TripleTypicality

variable {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]

/-- Zip equivalence `(U^n × X^n × Y^n) ≃ (U × X × Y)^n`. -/
def tripleZipEquiv (U X Y : Type*) (n : ℕ) :
    ((Fin n → U) × (Fin n → X) × (Fin n → Y)) ≃ (Fin n → U × X × Y) where
  toFun := fun t i => (t.1 i, t.2.1 i, t.2.2 i)
  invFun := fun z => (fun i => (z i).1, fun i => (z i).2.1, fun i => (z i).2.2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv := fun _ => rfl

/-- Three-way jointly weakly typical set `A_ε^(n)(U, X, Y)` for a joint law `P` on `U × X × Y`. -/
noncomputable def icTripleTypicalSet (P : ProbDist (U × X × Y)) (n : ℕ) (ε : ℝ) :
    Finset ((Fin n → U) × (Fin n → X) × (Fin n → Y)) := by
  classical
  exact Finset.univ.filter fun t =>
    t.1 ∈ weakTypicalSet (P.map Prod.fst) n ε ∧
    (fun i => (t.1 i, t.2.1 i)) ∈ weakTypicalSet (P.map (fun z => (z.1, z.2.1))) n ε ∧
    (fun i => (t.1 i, t.2.2 i)) ∈ weakTypicalSet (P.map (fun z => (z.1, z.2.2))) n ε ∧
    tripleZipEquiv U X Y n t ∈ weakTypicalSet P n ε

lemma mem_icTripleTypicalSet (P : ProbDist (U × X × Y)) (n : ℕ) (ε : ℝ)
    (t : (Fin n → U) × (Fin n → X) × (Fin n → Y)) :
    t ∈ icTripleTypicalSet P n ε ↔
      t.1 ∈ weakTypicalSet (P.map Prod.fst) n ε ∧
      (fun i => (t.1 i, t.2.1 i)) ∈ weakTypicalSet (P.map (fun z => (z.1, z.2.1))) n ε ∧
      (fun i => (t.1 i, t.2.2 i)) ∈ weakTypicalSet (P.map (fun z => (z.1, z.2.2))) n ε ∧
      tripleZipEquiv U X Y n t ∈ weakTypicalSet P n ε := by
  classical
  simp [icTripleTypicalSet]

lemma icTripleTypicalSet_card_le (P : ProbDist (U × X × Y)) (n : ℕ) (ε : ℝ) :
    ((icTripleTypicalSet P n ε).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy P + ε)) := by
  classical
  have hsub : (icTripleTypicalSet P n ε).map (tripleZipEquiv U X Y n).toEmbedding ⊆
      weakTypicalSet P n ε := by
    intro z hz
    rw [Finset.mem_map] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    exact ((mem_icTripleTypicalSet P n ε t).mp ht).2.2.2
  have hcard : (icTripleTypicalSet P n ε).card ≤ (weakTypicalSet P n ε).card := by
    rw [← Finset.card_map (tripleZipEquiv U X Y n).toEmbedding]
    exact Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (weakTypicalSet_card_le P n ε)

open Classical in
private lemma iidDist_pullback_compl {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (n : ℕ) (f : α → β) (S : Finset (Fin n → β)) :
    ∑ z : Fin n → α,
      (if (fun i => f (z i)) ∉ S then (iidDist P n).pmf z else 0) =
    1 - ∑ b ∈ S, (iidDist (P.map f) n).pmf b := by
  have hmap : (iidDist P n).map (fun z i => f (z i)) = iidDist (P.map f) n := by
    apply probDist_ext; intro b
    simp only [ProbDist.map, iidDist]
    have hterm : ∀ z : Fin n → α,
        (if (fun i => f (z i)) = b then ∏ i : Fin n, P.pmf (z i) else 0) =
          ∏ i : Fin n, (if f (z i) = b i then P.pmf (z i) else 0) := fun z => by
      by_cases hz : (fun i => f (z i)) = b
      · rw [if_pos hz]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [if_pos (congr_fun hz i)]
      · rw [if_neg hz]
        have hex : ∃ i, f (z i) ≠ b i := by
          by_contra hall; push Not at hall; exact hz (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    trans ∑ z : Fin n → α, ∏ i : Fin n, (if f (z i) = b i then P.pmf (z i) else 0)
    · exact Finset.sum_congr rfl fun z _ => by convert hterm z
    · exact (Fintype.prod_sum (fun i a => if f a = b i then P.pmf a else 0)).symm
  have htot : ∑ z : Fin n → α,
      (if (fun i => f (z i)) ∈ S then (iidDist P n).pmf z else 0) =
      ∑ b ∈ S, (iidDist (P.map f) n).pmf b := by
    rw [← hmap]
    simp only [ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : (fun i => f (z i)) ∈ S
    · rw [if_pos hz, Finset.sum_eq_single (fun i => f (z i))]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h hz).elim
    · rw [if_neg hz]
      exact (Finset.sum_eq_zero fun b hb => if_neg (fun h => hz (by rwa [h]))).symm
  have hsplit : ∑ z : Fin n → α,
      (if (fun i => f (z i)) ∉ S then (iidDist P n).pmf z else 0) +
    ∑ z : Fin n → α,
      (if (fun i => f (z i)) ∈ S then (iidDist P n).pmf z else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    trans ∑ z : Fin n → α, (iidDist P n).pmf z
    · refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    · exact (iidDist P n).sum_one
  linarith

/-- Probability of `icTripleTypicalSet P n ε` under `P^n` tends to `1`. -/
theorem icTripleTypicalSet_prob_tendsto_one (P : ProbDist (U × X × Y))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      1 - δ ≤ ∑ t ∈ icTripleTypicalSet P n ε, (iidDist P n).pmf (tripleZipEquiv U X Y n t) := by
  classical
  have hδ4 : 0 < δ / 4 := by linarith
  obtain ⟨N₁, hN₁⟩ := aep_typical_prob_tendsto_one (P.map Prod.fst) hε hδ4
  obtain ⟨N₂, hN₂⟩ := aep_typical_prob_tendsto_one (P.map (fun z => (z.1, z.2.1))) hε hδ4
  obtain ⟨N₃, hN₃⟩ := aep_typical_prob_tendsto_one (P.map (fun z => (z.1, z.2.2))) hε hδ4
  obtain ⟨N₄, hN₄⟩ := aep_typical_prob_tendsto_one P hε hδ4
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
  have h2 := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have h3 := hN₃ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have h4 := hN₄ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hcomp :
      1 - ∑ t ∈ icTripleTypicalSet P n ε, (iidDist P n).pmf (tripleZipEquiv U X Y n t) =
      ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y),
        if t ∉ icTripleTypicalSet P n ε then (iidDist P n).pmf (tripleZipEquiv U X Y n t) else 0 := by
    have hsum1 : ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y),
        (iidDist P n).pmf (tripleZipEquiv U X Y n t) = 1 := by
      rw [Fintype.sum_equiv (tripleZipEquiv U X Y n) _ (fun z => (iidDist P n).pmf z) (fun _ => rfl)]
      exact (iidDist P n).sum_one
    exact (sum_compl_eq_one_sub (icTripleTypicalSet P n ε)
      (fun t => (iidDist P n).pmf (tripleZipEquiv U X Y n t)) hsum1).symm
  have hunion :
      ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y),
        (if t ∉ icTripleTypicalSet P n ε then (iidDist P n).pmf (tripleZipEquiv U X Y n t) else 0) ≤
      (1 - ∑ u ∈ weakTypicalSet (P.map Prod.fst) n ε, (iidDist (P.map Prod.fst) n).pmf u) +
      (1 - ∑ ux ∈ weakTypicalSet (P.map (fun z => (z.1, z.2.1))) n ε,
        (iidDist (P.map (fun z => (z.1, z.2.1))) n).pmf ux) +
      (1 - ∑ uy ∈ weakTypicalSet (P.map (fun z => (z.1, z.2.2))) n ε,
        (iidDist (P.map (fun z => (z.1, z.2.2))) n).pmf uy) +
      (1 - ∑ z ∈ weakTypicalSet P n ε, (iidDist P n).pmf z) := by
    have hP_id : P.map id = P := probDist_ext fun a => by
      simp only [ProbDist.map, id_eq]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'; simp [ha']
      · simp
    have hpush4 : 1 - ∑ z ∈ weakTypicalSet P n ε, (iidDist P n).pmf z =
        ∑ z : Fin n → U × X × Y, (if (fun i => id (z i)) ∉ weakTypicalSet P n ε then (iidDist P n).pmf z else 0) := by
      have := iidDist_pullback_compl P n id (weakTypicalSet P n ε)
      rw [hP_id] at this
      convert this.symm
    have hp1 : 1 - ∑ u ∈ weakTypicalSet (P.map Prod.fst) n ε, (iidDist (P.map Prod.fst) n).pmf u =
        ∑ z : Fin n → U × X × Y, (if (fun i => (z i).1) ∉ weakTypicalSet (P.map Prod.fst) n ε then (iidDist P n).pmf z else 0) := by
      convert (iidDist_pullback_compl P n Prod.fst (weakTypicalSet (P.map Prod.fst) n ε)).symm
    have hp2 : 1 - ∑ ux ∈ weakTypicalSet (P.map (fun z => (z.1, z.2.1))) n ε,
        (iidDist (P.map (fun z => (z.1, z.2.1))) n).pmf ux =
        ∑ z : Fin n → U × X × Y, (if (fun i => ((z i).1, (z i).2.1)) ∉ weakTypicalSet (P.map (fun z => (z.1, z.2.1))) n ε then (iidDist P n).pmf z else 0) := by
      convert (iidDist_pullback_compl P n (fun z => (z.1, z.2.1)) (weakTypicalSet (P.map (fun z => (z.1, z.2.1))) n ε)).symm
    have hp3 : 1 - ∑ uy ∈ weakTypicalSet (P.map (fun z => (z.1, z.2.2))) n ε,
        (iidDist (P.map (fun z => (z.1, z.2.2))) n).pmf uy =
        ∑ z : Fin n → U × X × Y, (if (fun i => ((z i).1, (z i).2.2)) ∉ weakTypicalSet (P.map (fun z => (z.1, z.2.2))) n ε then (iidDist P n).pmf z else 0) := by
      convert (iidDist_pullback_compl P n (fun z => (z.1, z.2.2)) (weakTypicalSet (P.map (fun z => (z.1, z.2.2))) n ε)).symm
    rw [hp1, hp2, hp3, hpush4]
    have hrew1 : ∑ z : Fin n → U × X × Y,
        (if (fun i => (z i).1) ∉ weakTypicalSet (P.map Prod.fst) n ε then (iidDist P n).pmf z else 0) =
        ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y),
          (if t.1 ∉ weakTypicalSet (P.map Prod.fst) n ε then (iidDist P n).pmf (tripleZipEquiv U X Y n t) else 0) :=
      (Fintype.sum_equiv (tripleZipEquiv U X Y n) _ _ (fun _ => rfl)).symm
    have hrew2 : ∑ z : Fin n → U × X × Y,
        (if (fun i => ((z i).1, (z i).2.1)) ∉ weakTypicalSet (P.map (fun z => (z.1, z.2.1))) n ε then (iidDist P n).pmf z else 0) =
        ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y),
          (if (fun i => (t.1 i, t.2.1 i)) ∉ weakTypicalSet (P.map (fun z => (z.1, z.2.1))) n ε
           then (iidDist P n).pmf (tripleZipEquiv U X Y n t) else 0) :=
      (Fintype.sum_equiv (tripleZipEquiv U X Y n) _ _ (fun _ => rfl)).symm
    have hrew3 : ∑ z : Fin n → U × X × Y,
        (if (fun i => ((z i).1, (z i).2.2)) ∉ weakTypicalSet (P.map (fun z => (z.1, z.2.2))) n ε then (iidDist P n).pmf z else 0) =
        ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y),
          (if (fun i => (t.1 i, t.2.2 i)) ∉ weakTypicalSet (P.map (fun z => (z.1, z.2.2))) n ε
           then (iidDist P n).pmf (tripleZipEquiv U X Y n t) else 0) :=
      (Fintype.sum_equiv (tripleZipEquiv U X Y n) _ _ (fun _ => rfl)).symm
    have hrew4 : ∑ z : Fin n → U × X × Y,
        (if (fun i => id (z i)) ∉ weakTypicalSet P n ε then (iidDist P n).pmf z else 0) =
        ∑ t : (Fin n → U) × (Fin n → X) × (Fin n → Y),
          (if tripleZipEquiv U X Y n t ∉ weakTypicalSet P n ε
           then (iidDist P n).pmf (tripleZipEquiv U X Y n t) else 0) :=
      (Fintype.sum_equiv (tripleZipEquiv U X Y n) _ _ (fun _ => rfl)).symm
    rw [hrew1, hrew2, hrew3, hrew4]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hnn := (iidDist P n).nonneg (tripleZipEquiv U X Y n t)
    by_cases ht : t ∈ icTripleTypicalSet P n ε
    · rw [ite_eq_right (not_not.mpr ht)]
      split_ifs <;> linarith
    · rw [ite_eq_left ht]
      rw [mem_icTripleTypicalSet] at ht
      push Not at ht
      by_cases h1' : t.1 ∈ weakTypicalSet (P.map Prod.fst) n ε
      · by_cases h2' : (fun i => (t.1 i, t.2.1 i)) ∈ weakTypicalSet (P.map (fun z => (z.1, z.2.1))) n ε
        · by_cases h3' : (fun i => (t.1 i, t.2.2 i)) ∈ weakTypicalSet (P.map (fun z => (z.1, z.2.2))) n ε
          · have h4' := ht h1' h2' h3'
            rw [ite_eq_left h4']
            split_ifs <;> linarith
          · rw [ite_eq_left h3']
            split_ifs <;> linarith
        · rw [ite_eq_left h2']
          split_ifs <;> linarith
      · rw [ite_eq_left h1']
        split_ifs <;> linarith
  linarith

/-- Conditional packing bound on `icTripleTypicalSet P n ε`:
    `∑_{(u,x,y) ∈ A_ε} P_{UY}^n(u, y) P_{X|U}^n(x | u) ≤ 2^{-n(I(X; Y | U) - 4ε)}`. -/
theorem icTripleTypicalSet_cond_indep_prob_le [Nonempty X] (P : ProbDist (U × X × Y))
    (n : ℕ) (ε : ℝ) :
    let P_UX := P.map (fun z => (z.1, z.2.1))
    let P_UY := P.map (fun z => (z.1, z.2.2))
    ∑ t ∈ icTripleTypicalSet P n ε,
      (iidDist P_UY n).pmf (fun i => (t.1 i, t.2.2 i)) *
        ((icCondChannel P_UX).power n).trans t.1 t.2.1 ≤
      (2 : ℝ) ^ (-((n : ℝ) * (condMutualInfo (P.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) := by
  dsimp only
  let P_U := P.map Prod.fst
  let P_UX := P.map (fun z => (z.1, z.2.1))
  let P_UY := P.map (fun z => (z.1, z.2.2))
  have hPU_eq : P_UX.fst = P_U := by
    apply probDist_ext; intro u
    simp only [ProbDist.fst, ProbDist.map, P_UX, P_U]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z.1 = u
    · rw [if_pos hz, Finset.sum_eq_single z.2.1]
      · simp [hz]
      · intro x _ hx; simp [Prod.ext_iff, Ne.symm hx]
      · simp
    · rw [if_neg hz]
      exact Finset.sum_eq_zero fun x _ => by simp [Prod.ext_iff, hz]
  have hterm : ∀ t ∈ icTripleTypicalSet P n ε,
      (iidDist P_UY n).pmf (fun i => (t.1 i, t.2.2 i)) *
        ((icCondChannel P_UX).power n).trans t.1 t.2.1 ≤
      (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UY - ε))) *
      ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UX - ε))) /
        (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_U + ε)))) := by
    intro t ht
    obtain ⟨hu, hux, huy, _⟩ := (mem_icTripleTypicalSet P n ε t).mp ht
    simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hux huy
    have hu_pos : 0 < (iidDist P_UX.fst n).pmf t.1 := by
      rw [hPU_eq]
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hu.1
    rw [icCondChannel_power_eq_div P_UX n t.1 t.2.1 hu_pos.ne', hPU_eq]
    have hdiv : (iidDist P_UX n).pmf (fun i => (t.1 i, t.2.1 i)) / (iidDist P_U n).pmf t.1 ≤
        (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UX - ε))) /
          (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_U + ε))) :=
      div_le_div₀ (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hux.2
        (Real.rpow_pos_of_pos (by norm_num) _) hu.1
    exact mul_le_mul huy.2 hdiv (div_nonneg ((iidDist P_UX n).nonneg _) ((iidDist P_U n).nonneg _))
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  have hsum :
      ∑ t ∈ icTripleTypicalSet P n ε,
        (iidDist P_UY n).pmf (fun i => (t.1 i, t.2.2 i)) *
          ((icCondChannel P_UX).power n).trans t.1 t.2.1 ≤
      ((icTripleTypicalSet P n ε).card : ℝ) *
        ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UY - ε))) *
        ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UX - ε))) /
          (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_U + ε))))) := by
    calc _ ≤ ∑ _t ∈ icTripleTypicalSet P n ε, _ := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfac_nn : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UY - ε))) *
      ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UX - ε))) /
        (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_U + ε)))) := by positivity
  -- Identify condMutualInfo (P.map (x, y, u)) = H(U, X) + H(U, Y) - H(U, X, Y) - H(U).
  have hcmi : condMutualInfo (P.map (fun z => (z.2.1, z.2.2, z.1))) =
      shannonEntropy P_UX + shannonEntropy P_UY - shannonEntropy P - shannonEntropy P_U := by
    unfold condMutualInfo
    dsimp only
    have h1 : (P.map (fun z => (z.2.1, z.2.2, z.1))).map (fun t => (t.1, t.2.2)) =
        P_UX.map Prod.swap := by
      simp only [map_comp_eq, Function.comp_def, P_UX, Prod.swap]
    have h2 : (P.map (fun z => (z.2.1, z.2.2, z.1))).map (fun t => (t.2.1, t.2.2)) =
        P_UY.map Prod.swap := by
      simp only [map_comp_eq, Function.comp_def, P_UY, Prod.swap]
    have h3 : (P.map (fun z => (z.2.1, z.2.2, z.1))).map (fun t => t.2.2) = P_U := by
      simp only [map_comp_eq, Function.comp_def, P_U]
    have hinj : Function.Injective (fun z : U × X × Y => (z.2.1, z.2.2, z.1)) := by
      rintro ⟨u₁, x₁, y₁⟩ ⟨u₂, x₂, y₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
    rw [h1, h2, h3,
      shannonEntropy_map_injective P_UX Prod.swap_injective,
      shannonEntropy_map_injective P_UY Prod.swap_injective,
      shannonEntropy_map_injective P hinj]
  calc _ ≤ ((icTripleTypicalSet P n ε).card : ℝ) * _ := hsum
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy P + ε)) *
          ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UY - ε))) *
          ((2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_UX - ε))) /
            (2 : ℝ) ^ (-((n : ℝ) * (shannonEntropy P_U + ε))))) :=
        mul_le_mul_of_nonneg_right (icTripleTypicalSet_card_le P n ε) hfac_nn
    _ = (2 : ℝ) ^ (-((n : ℝ) * (condMutualInfo (P.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) := by
        rw [hcmi, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring

end TripleTypicality

/-! ### 3. Sequential successive-cancellation decoder & random-coding bound for DM-ICs -/

section SequentialIC

variable {X₁ X₂ Y₁ Y₂ U : Type*}
  [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Fintype U]

/-- Joint law `P₁(x₁) P₂(u, x₂) W(y₁, y₂ | x₁, x₂)` for user-2 superposition coding on a DM-IC. -/
def icSupJoint (W : InterferenceChannel X₁ X₂ Y₁ Y₂)
    (P₁ : ProbDist X₁) (P₂ : ProbDist (U × X₂)) :
    ProbDist (X₁ × (U × X₂) × (Y₁ × Y₂)) where
  pmf := fun t => P₁.pmf t.1 * P₂.pmf t.2.1 * W.trans (t.1, t.2.1.2) t.2.2
  nonneg := fun t => mul_nonneg (mul_nonneg (P₁.nonneg _) (P₂.nonneg _)) (W.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
    have hW : ∀ x₁ x₂, ∑ y₁ : Y₁, ∑ y₂ : Y₂, W.trans (x₁, x₂) (y₁, y₂) = 1 :=
      fun x₁ x₂ => by rw [← Fintype.sum_prod_type]; exact W.sum_one (x₁, x₂)
    simp_rw [hW, mul_one]
    have h2 : ∑ u : U, ∑ x₂ : X₂, P₂.pmf (u, x₂) = 1 := by
      rw [← Fintype.sum_prod_type]; exact P₂.sum_one
    have hstep : ∑ x₁ : X₁, ∑ u : U, ∑ x₂ : X₂, P₁.pmf x₁ * P₂.pmf (u, x₂) = ∑ x₁ : X₁, P₁.pmf x₁ := by
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      have hinner : ∀ u : U, ∑ x₂ : X₂, P₁.pmf x₁ * P₂.pmf (u, x₂) = P₁.pmf x₁ * ∑ x₂ : X₂, P₂.pmf (u, x₂) :=
        fun u => (Finset.mul_sum _ _ _).symm
      simp_rw [hinner]
      rw [← Finset.mul_sum, h2, mul_one]
    rw [hstep, P₁.sum_one]

/-- Second-stage conditional typicality decoder: given decoded cloud center `û : Fin N → U`,
    codebook `xs : Fin M → Fin N → X`, and received sequence `y : Fin N → Y`, returns the
    unique `m : Fin M` with `(û, xs m, y) ∈ icTripleTypicalSet P N ε`, else `⟨0, hM⟩`. -/
noncomputable def seqStage2Dec {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (U × X × Y)) (N M : ℕ) (hM : 0 < M) (ε : ℝ)
    (uhat : Fin N → U) (xs : Fin M → Fin N → X) (y : Fin N → Y) : Fin M := by
  classical
  exact if h : ∃! m : Fin M, (uhat, xs m, y) ∈ icTripleTypicalSet P N ε then
    Classical.choose h
  else
    ⟨0, hM⟩

open Classical in
private lemma seqStage2Dec_err_le {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (U × X × Y)) (N M : ℕ) (hM : 0 < M) (ε : ℝ)
    (uhat : Fin N → U) (xs : Fin M → Fin N → X) (y : Fin N → Y) (m : Fin M) :
    (if seqStage2Dec P N M hM ε uhat xs y ≠ m then (1 : ℝ) else 0) ≤
      (if (uhat, xs m, y) ∉ icTripleTypicalSet P N ε then (1 : ℝ) else 0) +
      ∑ m' ∈ Finset.univ.erase m,
        (if (uhat, xs m', y) ∈ icTripleTypicalSet P N ε then (1 : ℝ) else 0) := by
  classical
  have hnn : (0 : ℝ) ≤ ∑ m' ∈ Finset.univ.erase m,
      if (uhat, xs m', y) ∈ icTripleTypicalSet P N ε then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases herr : seqStage2Dec P N M hM ε uhat xs y ≠ m
  · rw [if_pos herr]
    by_cases hm : (uhat, xs m, y) ∈ icTripleTypicalSet P N ε
    · rw [if_neg (not_not.mpr hm), zero_add]
      have hex : ∃ m' : Fin M, m' ≠ m ∧ (uhat, xs m', y) ∈ icTripleTypicalSet P N ε := by
        by_contra hnone; push Not at hnone
        have huniq : ∃! k : Fin M, (uhat, xs k, y) ∈ icTripleTypicalSet P N ε :=
          ⟨m, hm, fun k hk => by by_contra hne; exact hnone k hne hk⟩
        have hdec : seqStage2Dec P N M hM ε uhat xs y = m := by
          unfold seqStage2Dec
          rw [dite_eq_left huniq]
          have hspec := Classical.choose_spec huniq
          by_contra hne; exact hnone _ hne hspec.1
        exact herr hdec
      obtain ⟨m', hm', hmem'⟩ := hex
      calc (1 : ℝ) = (if (uhat, xs m', y) ∈ icTripleTypicalSet P N ε then (1 : ℝ) else 0) := by
            rw [if_pos hmem']
        _ ≤ _ := Finset.single_le_sum
            (f := fun k => if (uhat, xs k, y) ∈ icTripleTypicalSet P N ε then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hm', Finset.mem_univ m'⟩)
    · rw [if_pos hm]; linarith
  · rw [if_neg herr]
    have h0 : (0 : ℝ) ≤ if (uhat, xs m, y) ∉ icTripleTypicalSet P N ε then (1 : ℝ) else 0 := by
      split_ifs <;> norm_num
    linarith

open Classical in
private lemma jointTypicalDec_err_le {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) (N M : ℕ) (hM : 0 < M) (ε : ℝ)
    (enc : Fin M → Fin N → α) (y : Fin N → β) (m : Fin M) :
    (if jointTypicalDec P N M hM ε enc y ≠ m then (1 : ℝ) else 0) ≤
      (if (enc m, y) ∉ jointTypicalSet P N ε then (1 : ℝ) else 0) +
      ∑ m' ∈ Finset.univ.erase m,
        (if (enc m', y) ∈ jointTypicalSet P N ε then (1 : ℝ) else 0) := by
  classical
  have hnn : (0 : ℝ) ≤ ∑ m' ∈ Finset.univ.erase m,
      if (enc m', y) ∈ jointTypicalSet P N ε then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases herr : jointTypicalDec P N M hM ε enc y ≠ m
  · rw [if_pos herr]
    by_cases hm : (enc m, y) ∈ jointTypicalSet P N ε
    · rw [if_neg (not_not.mpr hm), zero_add]
      have hex : ∃ m' : Fin M, m' ≠ m ∧ (enc m', y) ∈ jointTypicalSet P N ε := by
        by_contra hnone; push Not at hnone
        have huniq : ∃! k : Fin M, (enc k, y) ∈ jointTypicalSet P N ε :=
          ⟨m, hm, fun k hk => by by_contra hne; exact hnone k hne hk⟩
        have hdec : jointTypicalDec P N M hM ε enc y = m := by
          unfold jointTypicalDec
          rw [dite_eq_left huniq]
          have hspec := Classical.choose_spec huniq
          by_contra hne; exact hnone _ hne hspec.1
        exact herr hdec
      obtain ⟨m', hm', hmem'⟩ := hex
      calc (1 : ℝ) = (if (enc m', y) ∈ jointTypicalSet P N ε then (1 : ℝ) else 0) := by
            rw [if_pos hmem']
        _ ≤ _ := Finset.single_le_sum
            (f := fun k => if (enc k, y) ∈ jointTypicalSet P N ε then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num)
            (Finset.mem_erase.mpr ⟨hm', Finset.mem_univ m'⟩)
    · rw [if_pos hm]; linarith
  · rw [if_neg herr]
    have h0 : (0 : ℝ) ≤ if (enc m, y) ∉ jointTypicalSet P N ε then (1 : ℝ) else 0 := by
      split_ifs <;> norm_num
    linarith

private lemma exists_le_of_weighted_sum_le {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (B : ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hsum : ∑ i, w i * f i ≤ B) : ∃ i, f i ≤ B := by
  by_contra h
  push Not at h
  have hgt : B < ∑ i, w i * f i := by
    have h1 : ∑ i, w i * B < ∑ i, w i * f i := by
      have hex : ∃ i : ι, 0 < w i := by
        by_contra hnone; push Not at hnone
        have h0 : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hnone i) (hw0 i)
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (hw0 i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (h i₀) hi₀⟩
    rw [← Finset.sum_mul, hw1, one_mul] at h1
    exact h1
  linarith

/-- Helper: marginalizing `(Y₁, Y₂)` to `Y₁` or `Y₂` on `W^N`. -/
private lemma icPower_sum_y2 (W : InterferenceChannel X₁ X₂ Y₁ Y₂) (N : ℕ)
    (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y₁ : Fin N → Y₁) :
    ∑ y₂ : Fin N → Y₂, (W.power N).trans (fun i => (x₁ i, x₂ i)) (fun i => (y₁ i, y₂ i)) =
      ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂') := by
  unfold DMC.power; dsimp only
  exact (Fintype.prod_sum (fun i y₂' => W.trans (x₁ i, x₂ i) (y₁ i, y₂'))).symm

private lemma icPower_sum_y1 (W : InterferenceChannel X₁ X₂ Y₁ Y₂) (N : ℕ)
    (x₁ : Fin N → X₁) (x₂ : Fin N → X₂) (y₂ : Fin N → Y₂) :
    ∑ y₁ : Fin N → Y₁, (W.power N).trans (fun i => (x₁ i, x₂ i)) (fun i => (y₁ i, y₂ i)) =
      ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i) := by
  unfold DMC.power; dsimp only
  exact (Fintype.prod_sum (fun i y₁' => W.trans (x₁ i, x₂ i) (y₁', y₂ i))).symm

set_option maxHeartbeats 800000 in
theorem ic_superposition_sequential_random_coding_bound
    [Nonempty X₁] [Nonempty X₂]
    (W : InterferenceChannel X₁ X₂ Y₁ Y₂)
    (P₁ : ProbDist X₁) (P₂ : ProbDist (U × X₂))
    (N M₁ M₂c M₂p M₂ : ℕ) (hM₁ : 0 < M₁) (hM₂c : 0 < M₂c) (hM₂p : 0 < M₂p) (hM₂ : 0 < M₂)
    (hM₂_le : M₂ ≤ M₂c * M₂p) (ε : ℝ) :
    let J := icSupJoint W P₁ P₂
    let P_UY1 := J.map (fun z => (z.2.1.1, z.2.2.1))
    let P_UY2 := J.map (fun z => (z.2.1.1, z.2.2.2))
    let P_UX1Y1 := J.map (fun z => (z.2.1.1, z.1, z.2.2.1))
    let P_UX2Y2 := J.map (fun z => (z.2.1.1, z.2.1.2, z.2.2.2))
    ∃ (enc₁ : Fin M₁ → Fin N → X₁) (enc₂ : Fin M₂ → Fin N → X₂)
      (dec₁ : (Fin N → Y₁) → Fin M₁) (dec₂ : (Fin N → Y₂) → Fin M₂),
      ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin N → Y₁ × Y₂,
          (if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
           then (W.power N).trans (fun i => (enc₁ m₁ i, enc₂ m₂ i)) y else 0) ≤
        (1 - ∑ xy ∈ jointTypicalSet P_UY1 N ε, (jointIidDist P_UY1 N).pmf xy) +
        (1 - ∑ xy ∈ jointTypicalSet P_UY2 N ε, (jointIidDist P_UY2 N).pmf xy) +
        (1 - ∑ t ∈ icTripleTypicalSet P_UX1Y1 N ε, (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N t)) +
        (1 - ∑ t ∈ icTripleTypicalSet P_UX2Y2 N ε, (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N t)) +
        ((M₂c - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo P_UY1 - 3 * ε))) +
        ((M₂c - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo P_UY2 - 3 * ε))) +
        ((M₁ - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((N : ℝ) * (condMutualInfo (P_UX1Y1.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) +
        ((M₂p - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((N : ℝ) * (condMutualInfo (P_UX2Y2.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) := by
  classical
  dsimp only
  let J := icSupJoint W P₁ P₂
  let P_UY1 := J.map (fun z => (z.2.1.1, z.2.2.1))
  let P_UY2 := J.map (fun z => (z.2.1.1, z.2.2.2))
  let P_UX1Y1 := J.map (fun z => (z.2.1.1, z.1, z.2.2.1))
  let P_UX2Y2 := J.map (fun z => (z.2.1.1, z.2.1.2, z.2.2.2))
  -- Split message index m₂ : Fin M₂ into (m₂c, m₂p) : Fin M₂c × Fin M₂p via finProdFinEquiv.
  let split2 : Fin M₂ → Fin M₂c × Fin M₂p := fun m₂ => finProdFinEquiv.symm (Fin.castLE hM₂_le m₂)
  let join2 : Fin M₂c × Fin M₂p → Fin M₂ := fun p =>
    let idx := finProdFinEquiv p
    if h : idx.1 < M₂ then ⟨idx.1, h⟩ else ⟨0, hM₂⟩
  have hjoin_split : ∀ m₂ : Fin M₂, join2 (split2 m₂) = m₂ := fun m₂ => by
    dsimp only [join2, split2]
    rw [Equiv.apply_symm_apply]
    simp [Fin.castLE, m₂.2]
  -- Random codebook ensemble: C₁ : Fin M₁ → Fin N → X₁, C₂ : Fin M₂c → IcCloudCode U X₂ N M₂p.
  let Q₁ : ProbDist (Fin N → X₁) := iidDist P₁ N
  let Q₂ : ProbDist (IcCloudCode U X₂ N M₂p) := icCloudDist P₂ N M₂p
  let w₁ : (Fin M₁ → Fin N → X₁) → ℝ := fun c₁ => ∏ m₁ : Fin M₁, Q₁.pmf (c₁ m₁)
  let w₂ : (Fin M₂c → IcCloudCode U X₂ N M₂p) → ℝ := fun c₂ => ∏ m₂c : Fin M₂c, Q₂.pmf (c₂ m₂c)
  have hw₁0 : ∀ c₁, 0 ≤ w₁ c₁ := fun c₁ => Finset.prod_nonneg fun _ _ => Q₁.nonneg _
  have hw₂0 : ∀ c₂, 0 ≤ w₂ c₂ := fun c₂ => Finset.prod_nonneg fun _ _ => Q₂.nonneg _
  have hw₁1 : ∑ c₁, w₁ c₁ = 1 := by
    unfold w₁; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => Q₁.sum_one
  have hw₂1 : ∑ c₂, w₂ c₂ = 1 := by
    unfold w₂; rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => Q₂.sum_one
  -- Sequential decoders for a given codebook pair (c₁, c₂).
  let dec₁Of (c₁ : Fin M₁ → Fin N → X₁) (c₂ : Fin M₂c → IcCloudCode U X₂ N M₂p)
      (y₁ : Fin N → Y₁) : Fin M₁ :=
    let mhat := jointTypicalDec P_UY1 N M₂c hM₂c ε (fun m => (c₂ m).1) y₁
    seqStage2Dec P_UX1Y1 N M₁ hM₁ ε (c₂ mhat).1 c₁ y₁
  let dec₂Of (c₂ : Fin M₂c → IcCloudCode U X₂ N M₂p) (y₂ : Fin N → Y₂) : Fin M₂ :=
    let mtilde := jointTypicalDec P_UY2 N M₂c hM₂c ε (fun m => (c₂ m).1) y₂
    let mptilde := seqStage2Dec P_UX2Y2 N M₂p hM₂p ε (c₂ mtilde).1 (c₂ mtilde).2 y₂
    join2 (mtilde, mptilde)
  let enc₂Of (c₂ : Fin M₂c → IcCloudCode U X₂ N M₂p) (m₂ : Fin M₂) : Fin N → X₂ :=
    (c₂ (split2 m₂).1).2 (split2 m₂).2
  let B : ℝ :=
    (1 - ∑ xy ∈ jointTypicalSet P_UY1 N ε, (jointIidDist P_UY1 N).pmf xy) +
    (1 - ∑ xy ∈ jointTypicalSet P_UY2 N ε, (jointIidDist P_UY2 N).pmf xy) +
    (1 - ∑ t ∈ icTripleTypicalSet P_UX1Y1 N ε, (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N t)) +
    (1 - ∑ t ∈ icTripleTypicalSet P_UX2Y2 N ε, (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N t)) +
    ((M₂c - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo P_UY1 - 3 * ε))) +
    ((M₂c - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo P_UY2 - 3 * ε))) +
    ((M₁ - 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((N : ℝ) * (condMutualInfo (P_UX1Y1.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) +
    ((M₂p - 1 : ℕ) : ℝ) *
      (2 : ℝ) ^ (-((N : ℝ) * (condMutualInfo (P_UX2Y2.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε)))
  -- Key marginal identities for single-letter distributions.
  have hP_UX1Y1_pmf (u : U) (x₁ : X₁) (y₁ : Y₁) :
      P_UX1Y1.pmf (u, x₁, y₁) =
        P₁.pmf x₁ * ∑ x₂ : X₂, P₂.pmf (u, x₂) * ∑ y₂ : Y₂, W.trans (x₁, x₂) (y₁, y₂) := by
    simp only [P_UX1Y1, ProbDist.map, J, icSupJoint]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single u]
      · simp_rw [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_eq_single y₁]
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => by simp [mul_assoc]
        · intro y₁' _ hy₁'; exact Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hy₁']
        · simp
      · intro u' _ hu'
        exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun y _ => by simp [Prod.ext_iff, hu']
      · simp
    · intro x₁' _ hx₁'
      exact Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hx₁']
    · simp
  have hP_UY1_pmf (u : U) (y₁ : Y₁) :
      P_UY1.pmf (u, y₁) =
        ∑ x₁ : X₁, P₁.pmf x₁ * ∑ x₂ : X₂, P₂.pmf (u, x₂) * ∑ y₂ : Y₂, W.trans (x₁, x₂) (y₁, y₂) := by
    have h1 : P_UY1 = P_UX1Y1.map (fun z => (z.1, z.2.2)) := by
      simp only [P_UY1, P_UX1Y1, map_comp_eq, Function.comp_def]
    rw [h1]
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single y₁]
      · simp [hP_UX1Y1_pmf]
      · intro y₁' _ hy₁'; simp [Prod.ext_iff, hy₁']
      · simp
    · intro u' _ hu'; exact Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hu']
    · simp
  have hP_UX2Y2_pmf (u : U) (x₂ : X₂) (y₂ : Y₂) :
      P_UX2Y2.pmf (u, x₂, y₂) =
        P₂.pmf (u, x₂) * ∑ x₁ : X₁, P₁.pmf x₁ * ∑ y₁ : Y₁, W.trans (x₁, x₂) (y₁, y₂) := by
    simp only [P_UX2Y2, ProbDist.map, J, icSupJoint]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single x₂]
      · rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_eq_single y₂]
        · simp; ring
        · intro y₂' _ hy₂'; simp [Prod.ext_iff, hy₂']
        · simp
      · intro x₂' _ hx₂'; exact Finset.sum_eq_zero fun y _ => by simp [Prod.ext_iff, hx₂']
      · simp
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y _ => by simp [Prod.ext_iff, hu']
    · simp
  have hP_UY2_pmf (u : U) (y₂ : Y₂) :
      P_UY2.pmf (u, y₂) =
        ∑ x₂ : X₂, P₂.pmf (u, x₂) * ∑ x₁ : X₁, P₁.pmf x₁ * ∑ y₁ : Y₁, W.trans (x₁, x₂) (y₁, y₂) := by
    have h1 : P_UY2 = P_UX2Y2.map (fun z => (z.1, z.2.2)) := by
      simp only [P_UY2, P_UX2Y2, map_comp_eq, Function.comp_def]
    rw [h1]
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_eq_single y₂]
      · simp [hP_UX2Y2_pmf]
      · intro y₂' _ hy₂'; simp [Prod.ext_iff, hy₂']
      · simp
    · intro u' _ hu'; exact Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hu']
    · simp
  -- Marginal U-distributions coincide: P_UY1.fst = P_UY2.fst = P₂.fst!
  have hPU1_fst : P_UY1.fst = P₂.fst := by
    apply probDist_ext; intro u
    change ∑ y₁ : Y₁, P_UY1.pmf (u, y₁) = ∑ x₂ : X₂, P₂.pmf (u, x₂)
    simp_rw [hP_UY1_pmf]
    rw [Finset.sum_comm]
    have h1 : ∀ x₁ : X₁, ∑ y₁ : Y₁, P₁.pmf x₁ *
        ∑ x₂ : X₂, P₂.pmf (u, x₂) * ∑ y₂ : Y₂, W.trans (x₁, x₂) (y₁, y₂) =
        P₁.pmf x₁ * ∑ x₂ : X₂, P₂.pmf (u, x₂) := fun x₁ => by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [← Finset.mul_sum, ← Fintype.sum_prod_type, W.sum_one, mul_one]
    simp_rw [h1, ← Finset.sum_mul, P₁.sum_one, one_mul]
  have hPU2_fst : P_UY2.fst = P₂.fst := by
    apply probDist_ext; intro u
    change ∑ y₂ : Y₂, P_UY2.pmf (u, y₂) = ∑ x₂ : X₂, P₂.pmf (u, x₂)
    simp_rw [hP_UY2_pmf]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ x₁ : X₁, ∑ y₂ : Y₂, P₁.pmf x₁ * ∑ y₁ : Y₁, W.trans (x₁, x₂) (y₁, y₂) =
        P₁.pmf x₁ := fun x₁ => by
      rw [← Finset.mul_sum, Finset.sum_comm, ← Fintype.sum_prod_type, W.sum_one, mul_one]
    simp_rw [h1, P₁.sum_one, mul_one]
  -- For Receiver 1 stage 2: P_UX1Y1.map (u, x₁) = prod (P₂.fst) P₁, so icCondChannel = P₁!
  have hP_UX1_eq : P_UX1Y1.map (fun z => (z.1, z.2.1)) = P₂.fst.prod P₁ := by
    apply probDist_ext; rintro ⟨u, x₁⟩
    simp only [ProbDist.map, ProbDist.prod]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single x₁]
      · simp only [↓reduceIte]
        simp_rw [hP_UX1Y1_pmf, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∑ x₂ : X₂, ∑ y₁ : Y₁, P₂.pmf (u, x₂) * ∑ y₂ : Y₂, W.trans (x₁, x₂) (y₁, y₂) =
            P₂.fst.pmf u := by
          change _ = ∑ x₂ : X₂, P₂.pmf (u, x₂)
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [← Finset.mul_sum, ← Fintype.sum_prod_type, W.sum_one, mul_one]
        rw [h1, mul_comm]
      · intro x₁' _ hx₁'; exact Finset.sum_eq_zero fun y₁ _ => by simp [Prod.ext_iff, hx₁']
      · simp
    · intro u' _ hu'; exact Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hu']
    · simp
  have hP_UX2_eq : P_UX2Y2.map (fun z => (z.1, z.2.1)) = P₂ := by
    apply probDist_ext; rintro ⟨u, x₂⟩
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single x₂]
      · simp only [↓reduceIte]
        simp_rw [hP_UX2Y2_pmf, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have h1 : ∑ x₁ : X₁, ∑ y₂ : Y₂, P₁.pmf x₁ * ∑ y₁ : Y₁, W.trans (x₁, x₂) (y₁, y₂) = 1 := by
          trans ∑ x₁ : X₁, P₁.pmf x₁
          · refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [← Finset.mul_sum, Finset.sum_comm, ← Fintype.sum_prod_type, W.sum_one, mul_one]
          · exact P₁.sum_one
        rw [h1, mul_one]
      · intro x₂' _ hx₂'; exact Finset.sum_eq_zero fun y₂ _ => by simp [Prod.ext_iff, hx₂']
      · simp
    · intro u' _ hu'; exact Finset.sum_eq_zero fun p _ => by simp [Prod.ext_iff, hu']
    · simp
  -- Pointwise error bound for any fixed (m₁, m₂): E_{c₁, c₂}[err(m₁, m₂)] ≤ B!
  have hpair : ∀ (m₁ : Fin M₁) (m₂ : Fin M₂),
      ∑ c₁ : Fin M₁ → Fin N → X₁, ∑ c₂ : Fin M₂c → IcCloudCode U X₂ N M₂p,
        w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
          (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
           then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0) ≤ B := by
    intro m₁ m₂
    set m₂c := (split2 m₂).1
    set m₂p := (split2 m₂).2
    -- Split the error indicator into 4 stage indicators (2 at Rx1, 2 at Rx2).
    have hind : ∀ (c₁ : Fin M₁ → Fin N → X₁) (c₂ : Fin M₂c → IcCloudCode U X₂ N M₂p)
        (y : Fin N → Y₁ × Y₂),
        let y₁ : Fin N → Y₁ := fun i => (y i).1
        let y₂ : Fin N → Y₂ := fun i => (y i).2
        (if dec₁Of c₁ c₂ y₁ ≠ m₁ ∨ dec₂Of c₂ y₂ ≠ m₂ then (1 : ℝ) else 0) ≤
        (if jointTypicalDec P_UY1 N M₂c hM₂c ε (fun m => (c₂ m).1) y₁ ≠ m₂c then (1 : ℝ) else 0) +
        (if jointTypicalDec P_UY2 N M₂c hM₂c ε (fun m => (c₂ m).1) y₂ ≠ m₂c then (1 : ℝ) else 0) +
        (if seqStage2Dec P_UX1Y1 N M₁ hM₁ ε (c₂ m₂c).1 c₁ y₁ ≠ m₁ then (1 : ℝ) else 0) +
        (if seqStage2Dec P_UX2Y2 N M₂p hM₂p ε (c₂ m₂c).1 (c₂ m₂c).2 y₂ ≠ m₂p then (1 : ℝ) else 0) := by
      intro c₁ c₂ y y₁ y₂
      have hnn1 : (0 : ℝ) ≤ if jointTypicalDec P_UY1 N M₂c hM₂c ε (fun m => (c₂ m).1) y₁ ≠ m₂c then 1 else 0 := by split_ifs <;> norm_num
      have hnn2 : (0 : ℝ) ≤ if jointTypicalDec P_UY2 N M₂c hM₂c ε (fun m => (c₂ m).1) y₂ ≠ m₂c then 1 else 0 := by split_ifs <;> norm_num
      have hnn3 : (0 : ℝ) ≤ if seqStage2Dec P_UX1Y1 N M₁ hM₁ ε (c₂ m₂c).1 c₁ y₁ ≠ m₁ then 1 else 0 := by split_ifs <;> norm_num
      have hnn4 : (0 : ℝ) ≤ if seqStage2Dec P_UX2Y2 N M₂p hM₂p ε (c₂ m₂c).1 (c₂ m₂c).2 y₂ ≠ m₂p then 1 else 0 := by split_ifs <;> norm_num
      have hle1 : (if dec₁Of c₁ c₂ y₁ ≠ m₁ ∨ dec₂Of c₂ y₂ ≠ m₂ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      by_cases h1 : jointTypicalDec P_UY1 N M₂c hM₂c ε (fun m => (c₂ m).1) y₁ = m₂c
      · by_cases h2 : jointTypicalDec P_UY2 N M₂c hM₂c ε (fun m => (c₂ m).1) y₂ = m₂c
        · have hd1 : dec₁Of c₁ c₂ y₁ = seqStage2Dec P_UX1Y1 N M₁ hM₁ ε (c₂ m₂c).1 c₁ y₁ := by
            simp only [dec₁Of, h1]
          have hd2 : dec₂Of c₂ y₂ = join2 (m₂c, seqStage2Dec P_UX2Y2 N M₂p hM₂p ε (c₂ m₂c).1 (c₂ m₂c).2 y₂) := by
            simp only [dec₂Of, h2]
          by_cases h3 : seqStage2Dec P_UX1Y1 N M₁ hM₁ ε (c₂ m₂c).1 c₁ y₁ = m₁
          · by_cases h4 : seqStage2Dec P_UX2Y2 N M₂p hM₂p ε (c₂ m₂c).1 (c₂ m₂c).2 y₂ = m₂p
            · have heq2 : dec₂Of c₂ y₂ = m₂ := by rw [hd2, h4]; exact hjoin_split m₂
              rw [hd1, h3, heq2]
              simp only [ne_eq, not_true_eq_false, or_self, ↓reduceIte]
              linarith
            · have hv : (if seqStage2Dec P_UX2Y2 N M₂p hM₂p ε (c₂ m₂c).1 (c₂ m₂c).2 y₂ ≠ m₂p then (1 : ℝ) else 0) = 1 := if_pos h4
              linarith
          · have hv : (if seqStage2Dec P_UX1Y1 N M₁ hM₁ ε (c₂ m₂c).1 c₁ y₁ ≠ m₁ then (1 : ℝ) else 0) = 1 := if_pos h3
            linarith
        · have hv : (if jointTypicalDec P_UY2 N M₂c hM₂c ε (fun m => (c₂ m).1) y₂ ≠ m₂c then (1 : ℝ) else 0) = 1 := if_pos h2
          linarith
      · have hv : (if jointTypicalDec P_UY1 N M₂c hM₂c ε (fun m => (c₂ m).1) y₁ ≠ m₂c then (1 : ℝ) else 0) = 1 := if_pos h1
        linarith
    -- Split the sum over y : Fin N → Y₁ × Y₂ into y₁ and y₂ via Equiv.arrowProdEquivProdArrow.
    let eY : (Fin N → Y₁ × Y₂) ≃ (Fin N → Y₁) × (Fin N → Y₂) :=
      { toFun := fun y => (fun i => (y i).1, fun i => (y i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    -- Apply hind + jointTypicalDec_err_le + seqStage2Dec_err_le, then bound each of the 8 sums!
    have hstep1 :
        ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
          (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
           then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0) ≤
        (∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
          (if ((c₂ m₂c).1, y₁) ∉ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂')) +
        (∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
          (if ((c₂ m₂c).1, y₂) ∉ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i)) +
        (∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
          (if ((c₂ m₂c).1, c₁ m₁, y₁) ∉ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂')) +
        (∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
          (if ((c₂ m₂c).1, enc₂Of c₂ m₂, y₂) ∉ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i)) +
        (∑ m' ∈ Finset.univ.erase m₂c, ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
          (if ((c₂ m').1, y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂')) +
        (∑ m' ∈ Finset.univ.erase m₂c, ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
          (if ((c₂ m').1, y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i)) +
        (∑ m₁' ∈ Finset.univ.erase m₁, ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
          (if ((c₂ m₂c).1, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂')) +
        (∑ m₂p' ∈ Finset.univ.erase m₂p, ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
          (if ((c₂ m₂c).1, (c₂ m₂c).2 m₂p', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i)) := by
      -- Pull all 8 outer sums together inside ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y.
      have hpull1 (g : (Fin M₁ → Fin N → X₁) → (Fin M₂c → IcCloudCode U X₂ N M₂p) → (Fin N → Y₁) → ℝ) :
          ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
            g c₁ c₂ y₁ * ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') =
          ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
            g c₁ c₂ (fun i => (y i).1) * (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y := by
        refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
        congr 1
        symm
        rw [Fintype.sum_equiv eY (fun y => g c₁ c₂ (fun i => (y i).1) * (W.power N).trans _ y)
          (fun p => g c₁ c₂ p.1 * (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) (fun i => (p.1 i, p.2 i)))
          (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        dsimp only
        rw [← Finset.mul_sum, icPower_sum_y2]
      have hpull2 (g : (Fin M₁ → Fin N → X₁) → (Fin M₂c → IcCloudCode U X₂ N M₂p) → (Fin N → Y₂) → ℝ) :
          ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
            g c₁ c₂ y₂ * ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) =
          ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
            g c₁ c₂ (fun i => (y i).2) * (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y := by
        refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
        congr 1
        symm
        rw [Fintype.sum_equiv eY (fun y => g c₁ c₂ (fun i => (y i).2) * (W.power N).trans _ y)
          (fun p => g c₁ c₂ p.2 * (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) (fun i => (p.1 i, p.2 i)))
          (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        dsimp only
        rw [← Finset.mul_sum, icPower_sum_y1]
      -- Swap the 4 erase sums inside ∑ c₁, ∑ c₂, w₁ * w₂ * ∑ y.
      have hswap {ι : Type} (S : Finset ι)
          (F : ι → (Fin M₁ → Fin N → X₁) → (Fin M₂c → IcCloudCode U X₂ N M₂p) → (Fin N → Y₁ × Y₂) → ℝ) :
          ∑ k ∈ S, ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
            F k c₁ c₂ y * (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y =
          ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
            (∑ k ∈ S, F k c₁ c₂ y) * (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul]
      rw [hpull1, hpull2, hpull1, hpull2]
      simp_rw [hpull1, hpull2]
      rw [hswap (ι := Fin M₂c) (Finset.univ.erase m₂c)
            (fun (m' : Fin M₂c) _ c₂ y => if ((c₂ m').1, fun i => (y i).1) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0),
          hswap (ι := Fin M₂c) (Finset.univ.erase m₂c)
            (fun (m' : Fin M₂c) _ c₂ y => if ((c₂ m').1, fun i => (y i).2) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0),
          hswap (ι := Fin M₁) (Finset.univ.erase m₁)
            (fun (m₁' : Fin M₁) c₁ c₂ y => if ((c₂ m₂c).1, c₁ m₁', fun i => (y i).1) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0),
          hswap (ι := Fin M₂p) (Finset.univ.erase m₂p)
            (fun (m₂p' : Fin M₂p) _ c₂ y => if ((c₂ m₂c).1, (c₂ m₂c).2 m₂p', fun i => (y i).2) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0)]
      have hpull_mul : ∀ (A B : (Fin M₁ → Fin N → X₁) → (Fin M₂c → IcCloudCode U X₂ N M₂p) → (Fin N → Y₁ × Y₂) → ℝ),
          (∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y, A c₁ c₂ y) + (∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y, B c₁ c₂ y) =
          ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y, (A c₁ c₂ y + B c₁ c₂ y) := fun A B => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
      simp_rw [hpull_mul, ← add_mul]
      refine Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (mul_nonneg (hw₁0 c₁) (hw₂0 c₂))
      have hW_nn := (W.power N).nonneg (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y
      have hite : (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
            then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0) =
          (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
            then (1 : ℝ) else 0) * (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y := by
        split_ifs <;> ring
      rw [hite]
      refine mul_le_mul_of_nonneg_right ?_ hW_nn
      have h0 := hind c₁ c₂ y
      have h1 := jointTypicalDec_err_le P_UY1 N M₂c hM₂c ε (fun m => (c₂ m).1) (fun i => (y i).1) m₂c
      have h2 := jointTypicalDec_err_le P_UY2 N M₂c hM₂c ε (fun m => (c₂ m).1) (fun i => (y i).2) m₂c
      have h3 := seqStage2Dec_err_le P_UX1Y1 N M₁ hM₁ ε (c₂ m₂c).1 c₁ (fun i => (y i).1) m₁
      have h4 := seqStage2Dec_err_le P_UX2Y2 N M₂p hM₂p ε (c₂ m₂c).1 (c₂ m₂c).2 (fun i => (y i).2) m₂p
      dsimp only [enc₂Of, m₂c, m₂p] at h0 h1 h2 h3 h4 ⊢
      linarith
    -- Helper: evaluate E_{c₁, c₂} of a function of ((c₂ m₂c).1, c₁ m₁, y₁) against W₁^N.
    have hE_UX1Y1 (f : (Fin N → U) → (Fin N → X₁) → (Fin N → Y₁) → ℝ) :
        ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
          f (c₂ m₂c).1 (c₁ m₁) y₁ * ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') =
        ∑ t : (Fin N → U) × (Fin N → X₁) × (Fin N → Y₁),
          (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N t) * f t.1 t.2.1 t.2.2 := by
      have h1 : ∀ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
            f (c₂ m₂c).1 (c₁ m₁) y₁ * ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') =
          w₁ c₁ * ∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
            ∑ y₁ : Fin N → Y₁, f u (c₁ m₁) y₁ * ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂') := fun c₁ => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        dsimp only [w₂, enc₂Of, m₂c, m₂p]
        rw [sum_pi_prod_mul_single Q₂ (split2 m₂).1 (fun c => ∑ y₁ : Fin N → Y₁,
          f c.1 (c₁ m₁) y₁ * ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, c.2 (split2 m₂).2 i) (y₁ i, y₂'))]
        exact icCloudDist_sum_single_sat P₂ N M₂p (split2 m₂).2 (fun u x₂ =>
          ∑ y₁ : Fin N → Y₁, f u (c₁ m₁) y₁ * ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂'))
      simp_rw [h1]
      dsimp only [w₁]
      rw [sum_pi_prod_mul_single Q₁ m₁ (fun x₁ =>
        ∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
          ∑ y₁ : Fin N → Y₁, f u x₁ y₁ * ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂'))]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      have hprod : (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N (u, x₁, y₁)) =
          Q₁.pmf x₁ * ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
            ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂') := by
        simp only [Q₁, iidDist, tripleZipEquiv, Equiv.coe_fn_mk, hP_UX1Y1_pmf]
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun x₂ _ => by rw [Finset.prod_mul_distrib]
      rw [hprod, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₂ _ => by ring
    -- Helper: evaluate E_{c₁, c₂} of a function of ((c₂ m₂c).1, enc₂Of c₂ m₂, y₂) against W₂^N.
    have hE_UX2Y2 (f : (Fin N → U) → (Fin N → X₂) → (Fin N → Y₂) → ℝ) :
        ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
          f (c₂ m₂c).1 (enc₂Of c₂ m₂) y₂ * ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) =
        ∑ t : (Fin N → U) × (Fin N → X₂) × (Fin N → Y₂),
          (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N t) * f t.1 t.2.1 t.2.2 := by
      have h1 : ∀ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
            f (c₂ m₂c).1 (enc₂Of c₂ m₂) y₂ * ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) =
          w₁ c₁ * ∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
            ∑ y₂ : Fin N → Y₂, f u x₂ y₂ * ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, x₂ i) (y₁', y₂ i) := fun c₁ => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        dsimp only [w₂, enc₂Of, m₂c, m₂p]
        rw [sum_pi_prod_mul_single Q₂ (split2 m₂).1 (fun c => ∑ y₂ : Fin N → Y₂,
          f c.1 (c.2 (split2 m₂).2) y₂ * ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, c.2 (split2 m₂).2 i) (y₁', y₂ i))]
        exact icCloudDist_sum_single_sat P₂ N M₂p (split2 m₂).2 (fun u x₂ =>
          ∑ y₂ : Fin N → Y₂, f u x₂ y₂ * ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, x₂ i) (y₁', y₂ i))
      simp_rw [h1]
      dsimp only [w₁]
      rw [sum_pi_prod_mul_single Q₁ m₁ (fun x₁ =>
        ∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
          ∑ y₂ : Fin N → Y₂, f u x₂ y₂ * ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i))]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      have hprod : (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N (u, x₂, y₂)) =
          (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
            ∑ x₁ : Fin N → X₁, Q₁.pmf x₁ *
              ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i) := by
        simp only [Q₁, iidDist, tripleZipEquiv, Equiv.coe_fn_mk, hP_UX2Y2_pmf]
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun x₁ _ => by rw [Finset.prod_mul_distrib]
      rw [hprod, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => by ring
    -- Term 1: miss prob of (u, y₁) ∈ A_ε(U, Y₁).
    have hT1 :
        ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
          (if ((c₂ m₂c).1, y₁) ∉ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') =
        1 - ∑ xy ∈ jointTypicalSet P_UY1 N ε, (jointIidDist P_UY1 N).pmf xy := by
      rw [hE_UX1Y1 (fun u _ y₁ => if (u, y₁) ∉ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)]
      have hmarg : ∀ u y₁, ∑ x₁ : Fin N → X₁, (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N (u, x₁, y₁)) =
          (jointIidDist P_UY1 N).pmf (u, y₁) := fun u y₁ => by
        simp only [iidDist, jointIidDist, tripleZipEquiv, Equiv.coe_fn_mk, hP_UX1Y1_pmf, hP_UY1_pmf]
        exact (Fintype.prod_sum (fun i x₁ => P₁.pmf x₁ * ∑ x₂, P₂.pmf (u i, x₂) * ∑ y₂, W.trans (x₁, x₂) (y₁ i, y₂))).symm
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hstep : ∑ u : Fin N → U, ∑ x₁ : Fin N → X₁, ∑ y₁ : Fin N → Y₁,
          (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N (u, x₁, y₁)) *
            (if (u, y₁) ∉ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0) =
          ∑ xy : (Fin N → U) × (Fin N → Y₁),
            if xy ∉ jointTypicalSet P_UY1 N ε then (jointIidDist P_UY1 N).pmf xy else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [← Finset.sum_mul, hmarg u y₁]
        split_ifs <;> ring
      rw [hstep]
      exact sum_compl_eq_one_sub (jointTypicalSet P_UY1 N ε)
        (fun xy => (jointIidDist P_UY1 N).pmf xy) (jointIidDist P_UY1 N).sum_one
    -- Term 2: miss prob of (u, y₂) ∈ A_ε(U, Y₂).
    have hT2 :
        ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
          (if ((c₂ m₂c).1, y₂) ∉ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) =
        1 - ∑ xy ∈ jointTypicalSet P_UY2 N ε, (jointIidDist P_UY2 N).pmf xy := by
      rw [hE_UX2Y2 (fun u _ y₂ => if (u, y₂) ∉ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)]
      have hmarg : ∀ u y₂, ∑ x₂ : Fin N → X₂, (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N (u, x₂, y₂)) =
          (jointIidDist P_UY2 N).pmf (u, y₂) := fun u y₂ => by
        simp only [iidDist, jointIidDist, tripleZipEquiv, Equiv.coe_fn_mk, hP_UX2Y2_pmf, hP_UY2_pmf]
        exact (Fintype.prod_sum (fun i x₂ => P₂.pmf (u i, x₂) * ∑ x₁, P₁.pmf x₁ * ∑ y₁, W.trans (x₁, x₂) (y₁, y₂ i))).symm
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hstep : ∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, ∑ y₂ : Fin N → Y₂,
          (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N (u, x₂, y₂)) *
            (if (u, y₂) ∉ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0) =
          ∑ xy : (Fin N → U) × (Fin N → Y₂),
            if xy ∉ jointTypicalSet P_UY2 N ε then (jointIidDist P_UY2 N).pmf xy else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [← Finset.sum_mul, hmarg u y₂]
        split_ifs <;> ring
      rw [hstep]
      exact sum_compl_eq_one_sub (jointTypicalSet P_UY2 N ε)
        (fun xy => (jointIidDist P_UY2 N).pmf xy) (jointIidDist P_UY2 N).sum_one
    -- Term 3: miss prob of (u, x₁, y₁) ∈ A_ε(U, X₁, Y₁).
    have hT3 :
        ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
          (if ((c₂ m₂c).1, c₁ m₁, y₁) ∉ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') =
        1 - ∑ t ∈ icTripleTypicalSet P_UX1Y1 N ε, (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N t) := by
      rw [hE_UX1Y1 (fun u x₁ y₁ => if (u, x₁, y₁) ∉ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0)]
      have hsum1 : ∑ t : (Fin N → U) × (Fin N → X₁) × (Fin N → Y₁),
          (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N t) = 1 := by
        rw [Fintype.sum_equiv (tripleZipEquiv U X₁ Y₁ N) _ (fun z => (iidDist P_UX1Y1 N).pmf z) (fun _ => rfl)]
        exact (iidDist P_UX1Y1 N).sum_one
      have hstep : ∑ t : (Fin N → U) × (Fin N → X₁) × (Fin N → Y₁),
          (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N t) *
            (if t ∉ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) =
          ∑ t : (Fin N → U) × (Fin N → X₁) × (Fin N → Y₁),
            if t ∉ icTripleTypicalSet P_UX1Y1 N ε then (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N t) else 0 :=
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hstep]
      exact sum_compl_eq_one_sub (icTripleTypicalSet P_UX1Y1 N ε)
        (fun t => (iidDist P_UX1Y1 N).pmf (tripleZipEquiv U X₁ Y₁ N t)) hsum1
    -- Term 4: miss prob of (u, x₂, y₂) ∈ A_ε(U, X₂, Y₂).
    have hT4 :
        ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
          (if ((c₂ m₂c).1, enc₂Of c₂ m₂, y₂) ∉ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) =
        1 - ∑ t ∈ icTripleTypicalSet P_UX2Y2 N ε, (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N t) := by
      rw [hE_UX2Y2 (fun u x₂ y₂ => if (u, x₂, y₂) ∉ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0)]
      have hsum1 : ∑ t : (Fin N → U) × (Fin N → X₂) × (Fin N → Y₂),
          (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N t) = 1 := by
        rw [Fintype.sum_equiv (tripleZipEquiv U X₂ Y₂ N) _ (fun z => (iidDist P_UX2Y2 N).pmf z) (fun _ => rfl)]
        exact (iidDist P_UX2Y2 N).sum_one
      have hstep : ∑ t : (Fin N → U) × (Fin N → X₂) × (Fin N → Y₂),
          (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N t) *
            (if t ∉ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0) =
          ∑ t : (Fin N → U) × (Fin N → X₂) × (Fin N → Y₂),
            if t ∉ icTripleTypicalSet P_UX2Y2 N ε then (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N t) else 0 :=
        Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hstep]
      exact sum_compl_eq_one_sub (icTripleTypicalSet P_UX2Y2 N ε)
        (fun t => (iidDist P_UX2Y2 N).pmf (tripleZipEquiv U X₂ Y₂ N t)) hsum1
    -- Term 5: wrong cloud m' ≠ m₂c at Rx1.
    have hT5 :
        ∑ m' ∈ Finset.univ.erase m₂c, ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
          (if ((c₂ m').1, y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') ≤
        ((M₂c - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo P_UY1 - 3 * ε))) := by
      have hinner : ∀ m' ∈ Finset.univ.erase m₂c,
          ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
            (if ((c₂ m').1, y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0) *
              ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') ≤
          (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo P_UY1 - 3 * ε))) := by
        intro m' hm'
        have hne : m' ≠ m₂c := (Finset.mem_erase.mp hm').1
        -- Swap ∑ y₁ to the outside so c₂ m₂c and c₂ m' factor!
        have hrew :
            ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
              (if ((c₂ m').1, y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0) *
                ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') =
            ∑ y₁ : Fin N → Y₁,
              (∑ u' : Fin N → U, (iidDist P_UY1.fst N).pmf u' *
                (if (u', y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)) *
              (iidDist P_UY1.snd N).pmf y₁ := by
          have hstep : ∀ c₁,
              ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
                (if ((c₂ m').1, y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0) *
                  ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') =
              w₁ c₁ * ∑ y₁ : Fin N → Y₁,
                (∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
                  (if (u', y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)) *
                (∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂')) := fun c₁ => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            dsimp only [w₂, enc₂Of, m₂c, m₂p]
            have hmul : ∀ c₂ : Fin M₂c → IcCloudCode U X₂ N M₂p,
                (∏ m : Fin M₂c, Q₂.pmf (c₂ m)) *
                  ((if ((c₂ m').1, y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0) *
                    ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, (c₂ (split2 m₂).1).2 (split2 m₂).2 i) (y₁ i, y₂')) =
                (∏ m : Fin M₂c, Q₂.pmf (c₂ m)) *
                  ((∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, (c₂ (split2 m₂).1).2 (split2 m₂).2 i) (y₁ i, y₂')) *
                   (if ((c₂ m').1, y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)) := fun _ => by ring
            simp_rw [hmul]
            rw [sum_pi_prod_mul_pair Q₂ (split2 m₂).1 m' hne
              (fun c => ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, c.2 (split2 m₂).2 i) (y₁ i, y₂'))
              (fun c => if (c.1, y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)]
            dsimp only [Q₂]
            rw [icCloudDist_sum_single_sat P₂ N M₂p (split2 m₂).2
                (fun _ x₂ => ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂')),
              icCloudDist_sum_center_only P₂ N M₂p
                (fun u' => if (u', y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0),
              mul_comm]
            simp_rw [Finset.mul_sum]
          simp_rw [hstep]
          dsimp only [w₁]
          rw [sum_pi_prod_mul_single Q₁ m₁ (fun x₁ => ∑ y₁ : Fin N → Y₁,
            (∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
              (if (u', y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)) *
            (∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
              ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂')))]
          have hdist1 :
              ∑ x₁ : Fin N → X₁, Q₁.pmf x₁ * ∑ y₁ : Fin N → Y₁,
                (∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
                  (if (u', y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)) *
                (∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂')) =
              ∑ x₁ : Fin N → X₁, ∑ y₁ : Fin N → Y₁, Q₁.pmf x₁ *
                ((∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
                  (if (u', y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)) *
                (∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂'))) :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          rw [hdist1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [hPU1_fst]
          have hpull : ∀ x₁, Q₁.pmf x₁ *
              ((∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
                (if (u', y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)) *
              (∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂'))) =
              (∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
                (if (u', y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)) *
              (Q₁.pmf x₁ * ∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂')) := fun _ => by ring
          simp_rw [hpull]
          rw [← Finset.mul_sum]
          congr 1
          -- Identify ∑ x₁, Q₁(x₁) ∑ u, ∑ x₂, P₂^N(u, x₂) W₁^N(y₁|x₁, x₂) = (iidDist P_UY1.snd N).pmf y₁.
          have hsnd : P_UY1.snd.pmf = fun y₁' =>
              ∑ u : U, ∑ x₁ : X₁, P₁.pmf x₁ * ∑ x₂ : X₂, P₂.pmf (u, x₂) * ∑ y₂ : Y₂, W.trans (x₁, x₂) (y₁', y₂) := by
            funext y₁'; change ∑ u : U, P_UY1.pmf (u, y₁') = _; simp_rw [hP_UY1_pmf]
          simp only [iidDist, Q₁, hsnd]
          rw [Fintype.prod_sum]
          have h1 : ∀ u : Fin N → U,
              ∏ i : Fin N, ∑ x₁ : X₁, P₁.pmf x₁ * ∑ x₂ : X₂, P₂.pmf (u i, x₂) * ∑ y₂ : Y₂, W.trans (x₁, x₂) (y₁ i, y₂) =
              ∑ x₁ : Fin N → X₁, (∏ i : Fin N, P₁.pmf (x₁ i)) *
                ∑ x₂ : Fin N → X₂, (∏ i : Fin N, P₂.pmf (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₂ : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂) := fun u => by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.prod_mul_distrib]
            congr 1
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun x₂ _ => by rw [Finset.prod_mul_distrib]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => by rw [← Finset.mul_sum]
        rw [hrew]
        have hsum_eq :
            ∑ y₁ : Fin N → Y₁,
              (∑ u' : Fin N → U, (iidDist P_UY1.fst N).pmf u' *
                (if (u', y₁) ∈ jointTypicalSet P_UY1 N ε then (1 : ℝ) else 0)) *
              (iidDist P_UY1.snd N).pmf y₁ =
            ∑ xy ∈ jointTypicalSet P_UY1 N ε, ((iidDist P_UY1.fst N).prod (iidDist P_UY1.snd N)).pmf xy := by
          have hF : ∑ xy ∈ jointTypicalSet P_UY1 N ε,
              ((iidDist P_UY1.fst N).prod (iidDist P_UY1.snd N)).pmf xy =
              ∑ xy : (Fin N → U) × (Fin N → Y₁),
                if xy ∈ jointTypicalSet P_UY1 N ε then
                  ((iidDist P_UY1.fst N).prod (iidDist P_UY1.snd N)).pmf xy
                else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hF, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u' _ => by
            dsimp only [ProbDist.prod]; split_ifs <;> ring
        rw [hsum_eq]
        exact jointTypicalSet_indep_prob_le P_UY1 N ε
      calc _ ≤ ∑ _m' ∈ Finset.univ.erase m₂c, (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo P_UY1 - 3 * ε))) :=
            Finset.sum_le_sum hinner
        _ = _ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m₂c),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Term 6: wrong cloud m' ≠ m₂c at Rx2.
    have hT6 :
        ∑ m' ∈ Finset.univ.erase m₂c, ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
          (if ((c₂ m').1, y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) ≤
        ((M₂c - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo P_UY2 - 3 * ε))) := by
      have hinner : ∀ m' ∈ Finset.univ.erase m₂c,
          ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
            (if ((c₂ m').1, y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0) *
              ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) ≤
          (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo P_UY2 - 3 * ε))) := by
        intro m' hm'
        have hne : m' ≠ m₂c := (Finset.mem_erase.mp hm').1
        have hrew :
            ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
              (if ((c₂ m').1, y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0) *
                ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) =
            ∑ y₂ : Fin N → Y₂,
              (∑ u' : Fin N → U, (iidDist P_UY2.fst N).pmf u' *
                (if (u', y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)) *
              (iidDist P_UY2.snd N).pmf y₂ := by
          have hstep : ∀ c₁,
              ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
                (if ((c₂ m').1, y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) =
              w₁ c₁ * ∑ y₂ : Fin N → Y₂,
                (∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
                  (if (u', y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)) *
                (∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, x₂ i) (y₁', y₂ i)) := fun c₁ => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            dsimp only [w₂, enc₂Of, m₂c, m₂p]
            have hmul : ∀ c₂ : Fin M₂c → IcCloudCode U X₂ N M₂p,
                (∏ m : Fin M₂c, Q₂.pmf (c₂ m)) *
                  ((if ((c₂ m').1, y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0) *
                    ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, (c₂ (split2 m₂).1).2 (split2 m₂).2 i) (y₁', y₂ i)) =
                (∏ m : Fin M₂c, Q₂.pmf (c₂ m)) *
                  ((∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, (c₂ (split2 m₂).1).2 (split2 m₂).2 i) (y₁', y₂ i)) *
                   (if ((c₂ m').1, y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)) := fun _ => by ring
            simp_rw [hmul]
            rw [sum_pi_prod_mul_pair Q₂ (split2 m₂).1 m' hne
              (fun c => ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, c.2 (split2 m₂).2 i) (y₁', y₂ i))
              (fun c => if (c.1, y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)]
            dsimp only [Q₂]
            rw [icCloudDist_sum_single_sat P₂ N M₂p (split2 m₂).2
                (fun _ x₂ => ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, x₂ i) (y₁', y₂ i)),
              icCloudDist_sum_center_only P₂ N M₂p
                (fun u' => if (u', y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0),
              mul_comm]
            simp_rw [Finset.mul_sum]
          simp_rw [hstep]
          dsimp only [w₁]
          rw [sum_pi_prod_mul_single Q₁ m₁ (fun x₁ => ∑ y₂ : Fin N → Y₂,
            (∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
              (if (u', y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)) *
            (∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
              ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i)))]
          have hdist2 :
              ∑ x₁ : Fin N → X₁, Q₁.pmf x₁ * ∑ y₂ : Fin N → Y₂,
                (∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
                  (if (u', y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)) *
                (∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i)) =
              ∑ x₁ : Fin N → X₁, ∑ y₂ : Fin N → Y₂, Q₁.pmf x₁ *
                ((∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
                  (if (u', y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)) *
                (∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i))) :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          rw [hdist2, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [hPU2_fst]
          have hpull : ∀ x₁, Q₁.pmf x₁ *
              ((∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
                (if (u', y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)) *
              (∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i))) =
              (∑ u' : Fin N → U, (iidDist P₂.fst N).pmf u' *
                (if (u', y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)) *
              (Q₁.pmf x₁ * ∑ u : Fin N → U, ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i)) := fun _ => by ring
          simp_rw [hpull]
          rw [← Finset.mul_sum]
          congr 1
          have hsnd : P_UY2.snd.pmf = fun y₂' =>
              ∑ u : U, ∑ x₂ : X₂, P₂.pmf (u, x₂) * ∑ x₁ : X₁, P₁.pmf x₁ * ∑ y₁ : Y₁, W.trans (x₁, x₂) (y₁, y₂') := by
            funext y₂'; change ∑ u : U, P_UY2.pmf (u, y₂') = _; simp_rw [hP_UY2_pmf]
          simp only [iidDist, Q₁, hsnd]
          rw [Fintype.prod_sum]
          have h1 : ∀ u : Fin N → U,
              ∏ i : Fin N, ∑ x₂ : X₂, P₂.pmf (u i, x₂) * ∑ x₁ : X₁, P₁.pmf x₁ * ∑ y₁ : Y₁, W.trans (x₁, x₂) (y₁, y₂ i) =
              ∑ x₂ : Fin N → X₂, (∏ i : Fin N, P₂.pmf (u i, x₂ i)) *
                ∑ x₁ : Fin N → X₁, (∏ i : Fin N, P₁.pmf (x₁ i)) *
                  ∏ i : Fin N, ∑ y₁ : Y₁, W.trans (x₁ i, x₂ i) (y₁, y₂ i) := fun u => by
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.prod_mul_distrib]
            congr 1
            rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun x₁ _ => by rw [Finset.prod_mul_distrib]
          simp_rw [h1]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          refine Finset.sum_congr rfl fun x₂ _ => by ring
        rw [hrew]
        have hsum_eq :
            ∑ y₂ : Fin N → Y₂,
              (∑ u' : Fin N → U, (iidDist P_UY2.fst N).pmf u' *
                (if (u', y₂) ∈ jointTypicalSet P_UY2 N ε then (1 : ℝ) else 0)) *
              (iidDist P_UY2.snd N).pmf y₂ =
            ∑ xy ∈ jointTypicalSet P_UY2 N ε, ((iidDist P_UY2.fst N).prod (iidDist P_UY2.snd N)).pmf xy := by
          have hF : ∑ xy ∈ jointTypicalSet P_UY2 N ε,
              ((iidDist P_UY2.fst N).prod (iidDist P_UY2.snd N)).pmf xy =
              ∑ xy : (Fin N → U) × (Fin N → Y₂),
                if xy ∈ jointTypicalSet P_UY2 N ε then
                  ((iidDist P_UY2.fst N).prod (iidDist P_UY2.snd N)).pmf xy
                else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hF, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u' _ => by
            dsimp only [ProbDist.prod]; split_ifs <;> ring
        rw [hsum_eq]
        exact jointTypicalSet_indep_prob_le P_UY2 N ε
      calc _ ≤ ∑ _m' ∈ Finset.univ.erase m₂c, (2 : ℝ) ^ (-((N : ℝ) * (mutualInfo P_UY2 - 3 * ε))) :=
            Finset.sum_le_sum hinner
        _ = _ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m₂c),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Term 7: wrong user-1 codeword m₁' ≠ m₁ at Rx1 stage 2 (given true cloud u).
    have hT7 :
        ∑ m₁' ∈ Finset.univ.erase m₁, ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
          (if ((c₂ m₂c).1, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') ≤
        ((M₁ - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((N : ℝ) * (condMutualInfo (P_UX1Y1.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) := by
      have hinner : ∀ m₁' ∈ Finset.univ.erase m₁,
          ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
            (if ((c₂ m₂c).1, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
              ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') ≤
          (2 : ℝ) ^ (-((N : ℝ) * (condMutualInfo (P_UX1Y1.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) := by
        intro m₁' hm₁'
        have hne : m₁' ≠ m₁ := (Finset.mem_erase.mp hm₁').1
        have hrew :
            ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
              (if ((c₂ m₂c).1, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') =
            ∑ t ∈ icTripleTypicalSet P_UX1Y1 N ε,
              (iidDist (P_UX1Y1.map (fun z => (z.1, z.2.2))) N).pmf (fun i => (t.1 i, t.2.2 i)) *
                ((icCondChannel (P_UX1Y1.map (fun z => (z.1, z.2.1)))).power N).trans t.1 t.2.1 := by
          -- First average over c₂ (only c₂ m₂c appears!).
          have h1 : ∀ c₁,
              ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₁ : Fin N → Y₁,
                (if ((c₂ m₂c).1, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                  ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁ i, y₂') =
              w₁ c₁ * ∑ u : Fin N → U, ∑ y₁ : Fin N → Y₁,
                (if (u, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                (∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂')) := fun c₁ => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            congr 1
            dsimp only [w₂, enc₂Of, m₂c, m₂p]
            rw [sum_pi_prod_mul_single Q₂ (split2 m₂).1 (fun c => ∑ y₁ : Fin N → Y₁,
              (if (c.1, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, c.2 (split2 m₂).2 i) (y₁ i, y₂'))]
            dsimp only [Q₂]
            rw [icCloudDist_sum_single_sat P₂ N M₂p (split2 m₂).2
              (fun u x₂ => ∑ y₁ : Fin N → Y₁,
                (if (u, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                  ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂'))]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            refine Finset.sum_congr rfl fun x₂ _ => by ring
          simp_rw [h1]
          have h1' : ∑ c₁ : Fin M₁ → Fin N → X₁,
                w₁ c₁ * ∑ u : Fin N → U, ∑ y₁ : Fin N → Y₁,
                  (if (u, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                  (∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                    ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂')) =
              ∑ u : Fin N → U, ∑ c₁ : Fin M₁ → Fin N → X₁,
                w₁ c₁ * ∑ y₁ : Fin N → Y₁,
                  (if (u, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                  (∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                    ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂')) := by
            trans ∑ c₁ : Fin M₁ → Fin N → X₁, ∑ u : Fin N → U,
                w₁ c₁ * ∑ y₁ : Fin N → Y₁,
                  (if (u, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                  (∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                    ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂'))
            · exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
            · exact Finset.sum_comm
          rw [h1']
          have hstep :
              ∑ u : Fin N → U, ∑ c₁ : Fin M₁ → Fin N → X₁,
                w₁ c₁ * ∑ y₁ : Fin N → Y₁,
                  (if (u, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                  (∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                    ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂')) =
              ∑ u : Fin N → U, ∑ x₁' : Fin N → X₁, ∑ y₁ : Fin N → Y₁,
                (if (u, x₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                ((iidDist P_UY1 N).pmf (fun i => (u i, y₁ i)) * Q₁.pmf x₁') := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hdist7 :
                ∑ c₁ : Fin M₁ → Fin N → X₁, w₁ c₁ * ∑ y₁ : Fin N → Y₁,
                  (if (u, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                  (∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                    ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂')) =
                ∑ c₁ : Fin M₁ → Fin N → X₁, ∑ y₁ : Fin N → Y₁, w₁ c₁ *
                  ((if (u, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                  (∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                    ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂'))) :=
              Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
            rw [hdist7, Finset.sum_comm]
            trans ∑ y₁ : Fin N → Y₁, ∑ x₁' : Fin N → X₁,
                (if (u, x₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                ((iidDist P_UY1 N).pmf (fun i => (u i, y₁ i)) * Q₁.pmf x₁')
            · refine Finset.sum_congr rfl fun y₁ _ => ?_
              dsimp only [w₁]
              have hmul : ∀ c₁ : Fin M₁ → Fin N → X₁,
                  (∏ m : Fin M₁, Q₁.pmf (c₁ m)) *
                    ((if (u, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0) *
                      ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                        ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂')) =
                  (∏ m : Fin M₁, Q₁.pmf (c₁ m)) *
                    ((∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                        ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (c₁ m₁ i, x₂ i) (y₁ i, y₂')) *
                     (if (u, c₁ m₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0)) := fun _ => by ring
              simp_rw [hmul]
              rw [sum_pi_prod_mul_pair Q₁ m₁ m₁' hne
                (fun x₁ => ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂'))
                (fun x₁' => if (u, x₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε then (1 : ℝ) else 0)]
              have hUY1 : ∑ x₁ : Fin N → X₁, Q₁.pmf x₁ *
                  ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                    ∏ i : Fin N, ∑ y₂' : Y₂, W.trans (x₁ i, x₂ i) (y₁ i, y₂') =
                  (iidDist P_UY1 N).pmf (fun i => (u i, y₁ i)) := by
                simp only [Q₁, iidDist, hP_UY1_pmf]
                rw [Fintype.prod_sum]
                refine Finset.sum_congr rfl fun x₁ _ => ?_
                rw [Finset.prod_mul_distrib]
                congr 1
                rw [Fintype.prod_sum]
                refine Finset.sum_congr rfl fun x₂ _ => by rw [Finset.prod_mul_distrib]
              rw [hUY1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₁' _ => by ring
            · exact Finset.sum_comm
          have hF : ∑ t ∈ icTripleTypicalSet P_UX1Y1 N ε,
              (iidDist (P_UX1Y1.map (fun z => (z.1, z.2.2))) N).pmf (fun i => (t.1 i, t.2.2 i)) *
                ((icCondChannel (P_UX1Y1.map (fun z => (z.1, z.2.1)))).power N).trans t.1 t.2.1 =
              ∑ t : (Fin N → U) × (Fin N → X₁) × (Fin N → Y₁),
                if t ∈ icTripleTypicalSet P_UX1Y1 N ε then
                  (iidDist (P_UX1Y1.map (fun z => (z.1, z.2.2))) N).pmf (fun i => (t.1 i, t.2.2 i)) *
                    ((icCondChannel (P_UX1Y1.map (fun z => (z.1, z.2.1)))).power N).trans t.1 t.2.1
                else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hstep, hF, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x₁' _ =>
            Finset.sum_congr rfl fun y₁ _ => ?_
          by_cases ht : (u, x₁', y₁) ∈ icTripleTypicalSet P_UX1Y1 N ε
          · rw [if_pos ht, if_pos ht, one_mul]
            have hUY1_eq : P_UX1Y1.map (fun z => (z.1, z.2.2)) = P_UY1 := by
              simp only [P_UY1, P_UX1Y1, map_comp_eq, Function.comp_def]
            rw [hUY1_eq, hP_UX1_eq]
            congr 1
            -- Show ((icCondChannel (P₂.fst.prod P₁)).power N).trans u x₁' = Q₁.pmf x₁'
            -- using u ∈ weakTypicalSet P_U N ε ⇒ (iidDist P₂.fst N).pmf u > 0!
            have hu_mem := ((mem_icTripleTypicalSet P_UX1Y1 N ε (u, x₁', y₁)).mp ht).1
            have hPU_eq : P_UX1Y1.map Prod.fst = P₂.fst := by
              rw [← hPU1_fst]
              apply probDist_ext; intro u'
              have h1 : P_UX1Y1.map Prod.fst = P_UY1.map Prod.fst := by
                simp only [P_UX1Y1, P_UY1, map_comp_eq, Function.comp_def]
              rw [h1]
              simp only [ProbDist.map, ProbDist.fst, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single u']
              · simp
              · intro u'' _ hu''; exact Finset.sum_eq_zero fun _ _ => by simp [hu'']
              · simp
            rw [hPU_eq] at hu_mem
            simp only [weakTypicalSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
            have hu_pos : 0 < (iidDist P₂.fst N).pmf u :=
              lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hu_mem.1
            have hfst_prod : (P₂.fst.prod P₁).fst = P₂.fst := by
              apply probDist_ext; intro u'
              change ∑ x₁ : X₁, P₂.fst.pmf u' * P₁.pmf x₁ = P₂.fst.pmf u'
              rw [← Finset.mul_sum, P₁.sum_one, mul_one]
            rw [icCondChannel_power_eq_div (P₂.fst.prod P₁) N u x₁' (by rw [hfst_prod]; exact hu_pos.ne'),
              hfst_prod]
            have hprod_pmf : (iidDist (P₂.fst.prod P₁) N).pmf (fun i => (u i, x₁' i)) =
                (iidDist P₂.fst N).pmf u * Q₁.pmf x₁' := by
              simp only [iidDist, ProbDist.prod, Q₁, Finset.prod_mul_distrib]
            rw [hprod_pmf, mul_div_cancel_left₀ _ hu_pos.ne']
          · rw [if_neg ht, if_neg ht, zero_mul]
        rw [hrew]
        exact icTripleTypicalSet_cond_indep_prob_le P_UX1Y1 N ε
      calc _ ≤ ∑ _m₁' ∈ Finset.univ.erase m₁,
            (2 : ℝ) ^ (-((N : ℝ) * (condMutualInfo (P_UX1Y1.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) :=
            Finset.sum_le_sum hinner
        _ = _ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m₁),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Term 8: wrong satellite m₂p' ≠ m₂p inside the true cloud m₂c at Rx2 stage 2.
    have hT8 :
        ∑ m₂p' ∈ Finset.univ.erase m₂p, ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
          (if ((c₂ m₂c).1, (c₂ m₂c).2 m₂p', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0) *
            ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) ≤
        ((M₂p - 1 : ℕ) : ℝ) *
          (2 : ℝ) ^ (-((N : ℝ) * (condMutualInfo (P_UX2Y2.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) := by
      have hinner : ∀ m₂p' ∈ Finset.univ.erase m₂p,
          ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
            (if ((c₂ m₂c).1, (c₂ m₂c).2 m₂p', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0) *
              ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) ≤
          (2 : ℝ) ^ (-((N : ℝ) * (condMutualInfo (P_UX2Y2.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) := by
        intro m₂p' hm₂p'
        have hne : m₂p' ≠ m₂p := (Finset.mem_erase.mp hm₂p').1
        have hrew :
            ∑ c₁, ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
              (if ((c₂ m₂c).1, (c₂ m₂c).2 m₂p', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0) *
                ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) =
            ∑ t ∈ icTripleTypicalSet P_UX2Y2 N ε,
              (iidDist (P_UX2Y2.map (fun z => (z.1, z.2.2))) N).pmf (fun i => (t.1 i, t.2.2 i)) *
                ((icCondChannel (P_UX2Y2.map (fun z => (z.1, z.2.1)))).power N).trans t.1 t.2.1 := by
          have h1 : ∀ c₁,
              ∑ c₂, w₁ c₁ * w₂ c₂ * ∑ y₂ : Fin N → Y₂,
                (if ((c₂ m₂c).1, (c₂ m₂c).2 m₂p', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, enc₂Of c₂ m₂ i) (y₁', y₂ i) =
              w₁ c₁ * ∑ y₂ : Fin N → Y₂, ∑ u : Fin N → U,
                (∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, x₂ i) (y₁', y₂ i)) *
                (∑ x₂' : Fin N → X₂, ((icCondChannel P₂).power N).trans u x₂' *
                  (if (u, x₂', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0)) := fun c₁ => by
            simp_rw [mul_assoc, ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            dsimp only [w₂, enc₂Of, m₂c, m₂p]
            rw [sum_pi_prod_mul_single Q₂ (split2 m₂).1 (fun c =>
              (if (c.1, c.2 m₂p', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0) *
                ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, c.2 (split2 m₂).2 i) (y₁', y₂ i))]
            have hmul : ∀ c : IcCloudCode U X₂ N M₂p,
                Q₂.pmf c * ((if (c.1, c.2 m₂p', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, c.2 (split2 m₂).2 i) (y₁', y₂ i)) =
                Q₂.pmf c * ((∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, c.2 (split2 m₂).2 i) (y₁', y₂ i)) *
                  (if (c.1, c.2 m₂p', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0)) := fun _ => by ring
            simp_rw [hmul]
            rw [icCloudDist_sum_pair_sat P₂ N M₂p (split2 m₂).2 m₂p' hne
              (fun _ x₂ => ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (c₁ m₁ i, x₂ i) (y₁', y₂ i))
              (fun u x₂' => if (u, x₂', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0)]
            refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
          simp_rw [h1]
          dsimp only [w₁]
          rw [sum_pi_prod_mul_single Q₁ m₁ (fun x₁ => ∑ y₂ : Fin N → Y₂, ∑ u : Fin N → U,
            (∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
              ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i)) *
            (∑ x₂' : Fin N → X₂, ((icCondChannel P₂).power N).trans u x₂' *
              (if (u, x₂', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0)))]
          have hdist8 :
              ∑ x₁ : Fin N → X₁, Q₁.pmf x₁ * ∑ y₂ : Fin N → Y₂, ∑ u : Fin N → U,
                (∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i)) *
                (∑ x₂' : Fin N → X₂, ((icCondChannel P₂).power N).trans u x₂' *
                  (if (u, x₂', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0)) =
              ∑ x₁ : Fin N → X₁, ∑ y₂ : Fin N → Y₂, ∑ u : Fin N → U, Q₁.pmf x₁ *
                ((∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i)) *
                (∑ x₂' : Fin N → X₂, ((icCondChannel P₂).power N).trans u x₂' *
                  (if (u, x₂', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0))) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          rw [hdist8, Finset.sum_comm]
          have hUY2_eq : P_UX2Y2.map (fun z => (z.1, z.2.2)) = P_UY2 := by
            simp only [P_UY2, P_UX2Y2, map_comp_eq, Function.comp_def]
          have hF : ∑ t ∈ icTripleTypicalSet P_UX2Y2 N ε,
              (iidDist P_UY2 N).pmf (fun i => (t.1 i, t.2.2 i)) *
                ((icCondChannel P₂).power N).trans t.1 t.2.1 =
              ∑ t : (Fin N → U) × (Fin N → X₂) × (Fin N → Y₂),
                if t ∈ icTripleTypicalSet P_UX2Y2 N ε then
                  (iidDist P_UY2 N).pmf (fun i => (t.1 i, t.2.2 i)) *
                    ((icCondChannel P₂).power N).trans t.1 t.2.1
                else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hUY2_eq, hP_UX2_eq, hF, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          trans ∑ y₂ : Fin N → Y₂, ∑ u : Fin N → U, ∑ x₂' : Fin N → X₂,
              if (u, x₂', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then
                (iidDist P_UY2 N).pmf (fun i => (u i, y₂ i)) *
                  ((icCondChannel P₂).power N).trans u x₂'
              else 0
          · refine Finset.sum_congr rfl fun y₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hpull : ∀ x₁, Q₁.pmf x₁ *
                ((∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i)) *
                (∑ x₂' : Fin N → X₂, ((icCondChannel P₂).power N).trans u x₂' *
                  (if (u, x₂', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0))) =
                (Q₁.pmf x₁ * ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i)) *
                (∑ x₂' : Fin N → X₂, ((icCondChannel P₂).power N).trans u x₂' *
                  (if (u, x₂', y₂) ∈ icTripleTypicalSet P_UX2Y2 N ε then (1 : ℝ) else 0)) := fun _ => by ring
            simp_rw [hpull]
            rw [← Finset.sum_mul]
            have hUY2 : ∑ x₁ : Fin N → X₁, Q₁.pmf x₁ *
                ∑ x₂ : Fin N → X₂, (iidDist P₂ N).pmf (fun i => (u i, x₂ i)) *
                  ∏ i : Fin N, ∑ y₁' : Y₁, W.trans (x₁ i, x₂ i) (y₁', y₂ i) =
                (iidDist P_UY2 N).pmf (fun i => (u i, y₂ i)) := by
              simp only [Q₁, iidDist, hP_UY2_pmf]
              rw [Fintype.prod_sum]
              have h2 : ∀ x₂ : Fin N → X₂,
                  ∏ i : Fin N, P₂.pmf (u i, x₂ i) * ∑ x₁ : X₁, P₁.pmf x₁ * ∑ y₁ : Y₁, W.trans (x₁, x₂ i) (y₁, y₂ i) =
                  (∏ i : Fin N, P₂.pmf (u i, x₂ i)) *
                    ∑ x₁ : Fin N → X₁, (∏ i : Fin N, P₁.pmf (x₁ i)) *
                      ∏ i : Fin N, ∑ y₁ : Y₁, W.trans (x₁ i, x₂ i) (y₁, y₂ i) := fun x₂ => by
                rw [Finset.prod_mul_distrib]
                congr 1
                rw [Fintype.prod_sum]
                refine Finset.sum_congr rfl fun x₁ _ => by rw [Finset.prod_mul_distrib]
              simp_rw [h2, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
            rw [hUY2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₂' _ => by split_ifs <;> ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        rw [hrew]
        exact icTripleTypicalSet_cond_indep_prob_le P_UX2Y2 N ε
      calc _ ≤ ∑ _m₂p' ∈ Finset.univ.erase m₂p,
            (2 : ℝ) ^ (-((N : ℝ) * (condMutualInfo (P_UX2Y2.map (fun z => (z.2.1, z.2.2, z.1))) - 4 * ε))) :=
            Finset.sum_le_sum hinner
        _ = _ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m₂p),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  -- Average over (m₁, m₂) and pick a deterministic codebook pair (c₁, c₂) with avg error ≤ B!
  let avgErr : (Fin M₁ → Fin N → X₁) × (Fin M₂c → IcCloudCode U X₂ N M₂p) → ℝ := fun cc =>
    ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
      ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin N → Y₁ × Y₂,
        (if dec₁Of cc.1 cc.2 (fun i => (y i).1) ≠ m₁ ∨ dec₂Of cc.2 (fun i => (y i).2) ≠ m₂
         then (W.power N).trans (fun i => (cc.1 m₁ i, enc₂Of cc.2 m₂ i)) y else 0)
  let wTot : (Fin M₁ → Fin N → X₁) × (Fin M₂c → IcCloudCode U X₂ N M₂p) → ℝ :=
    fun cc => w₁ cc.1 * w₂ cc.2
  have hwTot0 : ∀ cc, 0 ≤ wTot cc := fun cc => mul_nonneg (hw₁0 cc.1) (hw₂0 cc.2)
  have hwTot1 : ∑ cc, wTot cc = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [wTot, ← Finset.mul_sum, hw₂1, mul_one, hw₁1]
  have hexp : ∑ cc, wTot cc * avgErr cc ≤ B := by
    have hM12_pos : (0 : ℝ) < ((M₁ * M₂ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM₁ hM₂
    have hswap : ∑ cc, wTot cc * avgErr cc =
        ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            ∑ c₁ : Fin M₁ → Fin N → X₁, ∑ c₂ : Fin M₂c → IcCloudCode U X₂ N M₂p,
              w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
                (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
                 then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0) := by
      rw [Fintype.sum_prod_type]
      simp_rw [wTot, avgErr]
      have h1 : ∀ c₁ c₂, w₁ c₁ * w₂ c₂ * (((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin N → Y₁ × Y₂,
            (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
             then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0)) =
          ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
              (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
               then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0) := fun c₁ c₂ => by
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => Finset.mul_sum _ _ _
      simp_rw [h1]
      have h2 : ∑ c₁, ∑ c₂, ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
          ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
              (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
               then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0) =
          ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
          ∑ c₁, ∑ c₂, ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂,
            w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
              (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
               then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₁ _ => (Finset.mul_sum _ _ _).symm
      rw [h2]
      congr 1
      trans ∑ m₁ : Fin M₁, ∑ c₁, ∑ c₂, ∑ m₂ : Fin M₂,
          w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
            (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
             then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0)
      · trans ∑ c₁, ∑ m₁ : Fin M₁, ∑ c₂, ∑ m₂ : Fin M₂,
            w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
              (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
               then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0)
        · exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun m₁ _ => ?_
        trans ∑ c₁, ∑ m₂ : Fin M₂, ∑ c₂,
            w₁ c₁ * w₂ c₂ * ∑ y : Fin N → Y₁ × Y₂,
              (if dec₁Of c₁ c₂ (fun i => (y i).1) ≠ m₁ ∨ dec₂Of c₂ (fun i => (y i).2) ≠ m₂
               then (W.power N).trans (fun i => (c₁ m₁ i, enc₂Of c₂ m₂ i)) y else 0)
        · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
        · exact Finset.sum_comm
    rw [hswap]
    calc ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, _
      _ ≤ ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * ∑ _m₁ : Fin M₁, ∑ _m₂ : Fin M₂, B :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => hpair m₁ m₂) (by positivity)
      _ = ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) * (((M₁ * M₂ : ℕ) : ℝ) * B) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = B := by field_simp [hM12_pos.ne']
  obtain ⟨⟨c₁, c₂⟩, hcc⟩ := exists_le_of_weighted_sum_le wTot avgErr B hwTot0 hwTot1 hexp
  exact ⟨c₁, enc₂Of c₂, dec₁Of c₁ c₂, dec₂Of c₂, hcc⟩

/-! ### 4. Block-padded operational achievability on `icPower W n` → `icCapacityRegion W` -/

private lemma two_rpow_neg_le_of_ge {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {q : ℕ}
    (hq : log2 (1 / δ) / ε ≤ (q : ℝ)) :
    (2 : ℝ) ^ (-((q : ℝ) * ε)) ≤ δ := by
  have h1 : log2 (1 / δ) ≤ (q : ℝ) * ε := (div_le_iff₀ hε).mp hq
  have h2 : (1 / δ) ≤ (2 : ℝ) ^ ((q : ℝ) * ε) := by
    have hpos : 0 < 1 / δ := by positivity
    have hlog2 : (2 : ℝ) ^ log2 (1 / δ) = 1 / δ := by
      unfold log2
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log hpos]
    rw [← hlog2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow_pos : 0 < (2 : ℝ) ^ ((q : ℝ) * ε) := Real.rpow_pos_of_pos (by norm_num) _
  rw [inv_le_iff_one_le_mul₀' hpow_pos]
  have h3 := mul_le_mul_of_nonneg_right h2 hδ.le
  rw [one_div_mul_cancel hδ.ne'] at h3
  linarith

set_option maxHeartbeats 1600000 in
/-- **Operational Superposition Coding + Sequential Decoding Achievability on `W^{⊗ n}`**:
    Given `n ≥ 1`, `W : InterferenceChannel X₁ X₂ Y₁ Y₂`, independent `P₁ : ProbDist (Fin n → X₁)`,
    and superposition law `P₂ : ProbDist (U × (Fin n → X₂))`, any rate pair `(R₁ / n, (R₂c + R₂p) / n)`
    with `0 ≤ R₁ ≤ I(X₁^n; Y₁^n | U)`, `0 ≤ R₂c ≤ min(I(U; Y₁^n), I(U; Y₂^n))`, and
    `0 ≤ R₂p ≤ I(X₂^n; Y₂^n | U)` belongs to the operational capacity region `icCapacityRegion W`. -/
theorem ic_superposition_sequential_mem_icCapacityRegion
    [Nonempty X₁] [Nonempty X₂]
    (W : InterferenceChannel X₁ X₂ Y₁ Y₂) {n : ℕ} (hn : 1 ≤ n)
    (P₁ : ProbDist (Fin n → X₁)) (P₂ : ProbDist (U × (Fin n → X₂)))
    {R₁ R₂c R₂p : ℝ} (hR₁0 : 0 ≤ R₁) (hR₂c0 : 0 ≤ R₂c) (hR₂p0 : 0 ≤ R₂p)
    (hR₁ : R₁ ≤ condMutualInfo
      ((icSupJoint (icPower W n) P₁ P₂).map (fun z => (z.1, z.2.2.1, z.2.1.1))))
    (hR₂c1 : R₂c ≤ mutualInfo ((icSupJoint (icPower W n) P₁ P₂).map (fun z => (z.2.1.1, z.2.2.1))))
    (hR₂c2 : R₂c ≤ mutualInfo ((icSupJoint (icPower W n) P₁ P₂).map (fun z => (z.2.1.1, z.2.2.2))))
    (hR₂p : R₂p ≤ condMutualInfo
      ((icSupJoint (icPower W n) P₁ P₂).map (fun z => (z.2.1.2, z.2.2.2, z.2.1.1)))) :
    (R₁ / (n : ℝ), (R₂c + R₂p) / (n : ℝ)) ∈ icCapacityRegion W := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let Wn := icPower W n
  let J := icSupJoint Wn P₁ P₂
  let P_UY1 := J.map (fun z => (z.2.1.1, z.2.2.1))
  let P_UY2 := J.map (fun z => (z.2.1.1, z.2.2.2))
  let P_UX1Y1 := J.map (fun z => (z.2.1.1, z.1, z.2.2.1))
  let P_UX2Y2 := J.map (fun z => (z.2.1.1, z.2.1.2, z.2.2.2))
  -- First prove that every strictly interior scaled pair (t * R₁ / n, t * (R₂c + R₂p) / n)
  -- with 0 < t < 1 is operationally achievable on W (before closure)!
  have hinterior : ∀ t : ℝ, 0 < t → t < 1 →
      (t * R₁ / (n : ℝ), t * (R₂c + R₂p) / (n : ℝ)) ∈ icCapacityRegion W := by
    intro t ht0 ht1
    refine subset_closure ?_
    refine ⟨by positivity, by positivity, fun δ hδ => ?_⟩
    set r₁ := t * R₁
    set r₂c := t * R₂c
    set r₂p := t * R₂p
    -- Pick a small rate margin `η > 0` for block-padding slack and ceiling slack.
    let I1 := condMutualInfo (P_UX1Y1.map (fun z => (z.2.1, z.2.2, z.1)))
    let I2c1 := mutualInfo P_UY1
    let I2c2 := mutualInfo P_UY2
    let I2p := condMutualInfo (P_UX2Y2.map (fun z => (z.2.1, z.2.2, z.1)))
    have hI1_eq : I1 = condMutualInfo (J.map (fun z => (z.1, z.2.2.1, z.2.1.1))) := by
      simp only [I1, P_UX1Y1, map_comp_eq, Function.comp_def]
    have hI2p_eq : I2p = condMutualInfo (J.map (fun z => (z.2.1.2, z.2.2.2, z.2.1.1))) := by
      simp only [I2p, P_UX2Y2, map_comp_eq, Function.comp_def]
    let g1 : ℝ := if R₁ = 0 then 1 else I1 - r₁
    let g2c1 : ℝ := if R₂c = 0 then 1 else I2c1 - r₂c
    let g2c2 : ℝ := if R₂c = 0 then 1 else I2c2 - r₂c
    let g2p : ℝ := if R₂p = 0 then 1 else I2p - r₂p
    have hg1 : 0 < g1 := by
      dsimp only [g1]; split_ifs with h
      · exact zero_lt_one
      · have hpos : 0 < R₁ := lt_of_le_of_ne hR₁0 (Ne.symm h)
        rw [hI1_eq]; nlinarith
    have hg2c1 : 0 < g2c1 := by
      dsimp only [g2c1]; split_ifs with h
      · exact zero_lt_one
      · have hpos : 0 < R₂c := lt_of_le_of_ne hR₂c0 (Ne.symm h)
        nlinarith
    have hg2c2 : 0 < g2c2 := by
      dsimp only [g2c2]; split_ifs with h
      · exact zero_lt_one
      · have hpos : 0 < R₂c := lt_of_le_of_ne hR₂c0 (Ne.symm h)
        nlinarith
    have hg2p : 0 < g2p := by
      dsimp only [g2p]; split_ifs with h
      · exact zero_lt_one
      · have hpos : 0 < R₂p := lt_of_le_of_ne hR₂p0 (Ne.symm h)
        rw [hI2p_eq]; nlinarith
    let ε : ℝ := min (min g1 g2p) (min g2c1 g2c2) / 10
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hδ8 : 0 < δ / 8 := by linarith
    obtain ⟨Q₁, hQ₁⟩ := joint_aep_prob_tendsto_one P_UY1 hε hδ8
    obtain ⟨Q₂, hQ₂⟩ := joint_aep_prob_tendsto_one P_UY2 hε hδ8
    obtain ⟨Q₃, hQ₃⟩ := icTripleTypicalSet_prob_tendsto_one P_UX1Y1 hε hδ8
    obtain ⟨Q₄, hQ₄⟩ := icTripleTypicalSet_prob_tendsto_one P_UX2Y2 hε hδ8
    obtain ⟨Q₅, hQ₅⟩ := exists_nat_ge (log2 (1 / (δ / 8)) / ε)
    obtain ⟨Q₆, hQ₆⟩ := exists_nat_ge ((R₁ + R₂c + R₂p + 2) / ε)
    let Qmax := max (max (max Q₁ Q₂) (max Q₃ Q₄)) (max (max Q₅ Q₆) 1)
    refine ⟨n * Qmax, fun N hN => ?_⟩
    dsimp only
    let q := N / n
    have hq_ge : Qmax ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hN)
    have hqn_le : q * n ≤ N := Nat.div_mul_le_self N n
    have hN_lt : N < (q + 1) * n := by
      have := Nat.lt_div_mul_add (a := N) (b := n) (by omega)
      dsimp only [q]
      rw [Nat.add_one_mul]
      exact this
    have hq_pos : 1 ≤ q := le_trans (le_trans (le_max_right _ 1) (le_max_right _ _)) hq_ge
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((N : ℝ) * (t * R₁ / (n : ℝ)))))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((N : ℝ) * (t * (R₂c + R₂p) / (n : ℝ)))))
    -- Split M₂ into M₂c and M₂p with M₂ ≤ M₂c * M₂p.
    let M₂c := if R₂c = 0 then 1 else Nat.ceil ((2 : ℝ) ^ ((N : ℝ) * (r₂c / (n : ℝ))))
    let M₂p := if R₂p = 0 then 1 else Nat.ceil ((2 : ℝ) ^ ((N : ℝ) * (r₂p / (n : ℝ))))
    have hM₁ : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    have hM₂ : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
    have hM₂c : 0 < M₂c := by
      dsimp only [M₂c]; split_ifs
      · exact Nat.one_pos
      · exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
    have hM₂p : 0 < M₂p := by
      dsimp only [M₂p]; split_ifs
      · exact Nat.one_pos
      · exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
    have hM₂_le : M₂ ≤ M₂c * M₂p := by
      apply max_le
      · exact Nat.mul_pos hM₂c hM₂p
      · apply Nat.floor_le_of_le
        have h1 : (2 : ℝ) ^ ((N : ℝ) * (r₂c / (n : ℝ))) ≤ (M₂c : ℝ) := by
          dsimp only [M₂c]; split_ifs with h
          · simp [r₂c, h]
          · exact Nat.le_ceil _
        have h2 : (2 : ℝ) ^ ((N : ℝ) * (r₂p / (n : ℝ))) ≤ (M₂p : ℝ) := by
          dsimp only [M₂p]; split_ifs with h
          · simp [r₂p, h]
          · exact Nat.le_ceil _
        have hexp : (2 : ℝ) ^ ((N : ℝ) * (t * (R₂c + R₂p) / (n : ℝ))) =
            (2 : ℝ) ^ ((N : ℝ) * (r₂c / (n : ℝ))) * (2 : ℝ) ^ ((N : ℝ) * (r₂p / (n : ℝ))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; dsimp [r₂c, r₂p]; ring
        rw [hexp, Nat.cast_mul]
        exact mul_le_mul h1 h2 (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    -- Apply random-coding bound on Wn = icPower W n at blocklength q!
    obtain ⟨enc₁q, enc₂q, dec₁q, dec₂q, hbound⟩ :=
      ic_superposition_sequential_random_coding_bound Wn P₁ P₂ q M₁ M₂c M₂p M₂
        hM₁ hM₂c hM₂p hM₂ hM₂_le ε
    -- Pad the length-(q * n) code to length N using arbitrary symbols (x₁₀, x₂₀)!
    let x₁₀ : X₁ := Classical.arbitrary X₁
    let x₂₀ : X₂ := Classical.arbitrary X₂
    let enc₁ : Fin M₁ → Fin N → X₁ := fun m₁ i =>
      if h : i.1 < q * n then
        enc₁q m₁ ⟨i.1 / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr h⟩
          ⟨i.1 % n, Nat.mod_lt _ (by omega)⟩
      else x₁₀
    let enc₂ : Fin M₂ → Fin N → X₂ := fun m₂ i =>
      if h : i.1 < q * n then
        enc₂q m₂ ⟨i.1 / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr h⟩
          ⟨i.1 % n, Nat.mod_lt _ (by omega)⟩
      else x₂₀
    let proj₁ : (Fin N → Y₁) → (Fin q → Fin n → Y₁) := fun y₁ j l =>
      y₁ ⟨j.1 * n + l.1, by
        have hj : j.1 + 1 ≤ q := j.2
        have hl : l.1 < n := l.2
        calc j.1 * n + l.1 < j.1 * n + n := by omega
          _ = (j.1 + 1) * n := by ring
          _ ≤ q * n := Nat.mul_le_mul_right n hj
          _ ≤ N := hqn_le⟩
    let proj₂ : (Fin N → Y₂) → (Fin q → Fin n → Y₂) := fun y₂ j l =>
      y₂ ⟨j.1 * n + l.1, by
        have hj : j.1 + 1 ≤ q := j.2
        have hl : l.1 < n := l.2
        calc j.1 * n + l.1 < j.1 * n + n := by omega
          _ = (j.1 + 1) * n := by ring
          _ ≤ q * n := Nat.mul_le_mul_right n hj
          _ ≤ N := hqn_le⟩
    let dec₁ : (Fin N → Y₁) → Fin M₁ := fun y₁ => dec₁q (proj₁ y₁)
    let dec₂ : (Fin N → Y₂) → Fin M₂ := fun y₂ => dec₂q (proj₂ y₂)
    refine ⟨enc₁, enc₂, dec₁, dec₂, ?_⟩
    -- Exact error equality between the padded length-N code on W and the length-q code on Wn!
    have herr_eq :
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin N → Y₁ × Y₂,
          (if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2) ≠ m₂
           then (W.power N).trans (fun i => (enc₁ m₁ i, enc₂ m₂ i)) y else 0) =
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin q → (Fin n → Y₁) × (Fin n → Y₂),
          (if dec₁q (fun j => (y j).1) ≠ m₁ ∨ dec₂q (fun j => (y j).2) ≠ m₂
           then (Wn.power q).trans (fun j => (enc₁q m₁ j, enc₂q m₂ j)) y else 0) := by
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
      -- Split Fin N into (Fin q × Fin n) ⊕ Fin (N - q * n).
      let eIdx : Fin N ≃ (Fin q × Fin n) ⊕ Fin (N - q * n) :=
        { toFun := fun i =>
            if h : i.1 < q * n then
              Sum.inl (⟨i.1 / n, (Nat.div_lt_iff_lt_mul (by omega)).mpr h⟩,
                       ⟨i.1 % n, Nat.mod_lt _ (by omega)⟩)
            else Sum.inr ⟨i.1 - q * n, by omega⟩
          invFun := fun s => match s with
            | Sum.inl (j, l) => ⟨j.1 * n + l.1, by
                have := j.2; have := l.2; nlinarith⟩
            | Sum.inr r => ⟨q * n + r.1, by have := r.2; omega⟩
          left_inv := fun i => by
            dsimp only; split_ifs with h
            · ext; dsimp only; exact Nat.div_add_mod' i.1 n
            · ext; dsimp only; omega
          right_inv := fun s => by
            rcases s with ⟨j, l⟩ | r
            · have hlt : j.1 * n + l.1 < q * n := by
                have := j.2; have := l.2; nlinarith
              simp only [hlt, ↓reduceDIte]
              congr 1; apply Prod.ext
              · ext; dsimp only
                rw [Nat.mul_comm j.1 n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt l.2, add_zero]
              · ext; dsimp only
                rw [Nat.mul_comm j.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt l.2]
            · have hge : ¬ (q * n + r.1 < q * n) := by omega
              simp only [hge, ↓reduceDIte]
              congr 1; ext; dsimp only; omega }
      let eY : (Fin N → Y₁ × Y₂) ≃
          (Fin q → (Fin n → Y₁) × (Fin n → Y₂)) × (Fin (N - q * n) → Y₁ × Y₂) :=
        { toFun := fun y =>
            (fun j => (proj₁ (fun i => (y i).1) j, proj₂ (fun i => (y i).2) j),
             fun r => y (eIdx.symm (Sum.inr r)))
          invFun := fun p i => match eIdx i with
            | Sum.inl (j, l) => ((p.1 j).1 l, (p.1 j).2 l)
            | Sum.inr r => p.2 r
          left_inv := fun y => by
            funext i
            dsimp only
            cases he : eIdx i with
            | inl jl =>
              rcases jl with ⟨j, l⟩
              have hi : i = eIdx.symm (Sum.inl (j, l)) := by rw [← he, Equiv.symm_apply_apply]
              rw [hi]; rfl
            | inr r =>
              have hi : i = eIdx.symm (Sum.inr r) := by rw [← he, Equiv.symm_apply_apply]
              rw [hi]
          right_inv := fun ⟨yq, yr⟩ => by
            apply Prod.ext
            · funext j; apply Prod.ext
              · funext l
                dsimp only [proj₁]
                have h : eIdx ⟨j.1 * n + l.1, by have := j.2; have := l.2; nlinarith⟩ = Sum.inl (j, l) :=
                  eIdx.apply_symm_apply (Sum.inl (j, l))
                rw [h]
              · funext l
                dsimp only [proj₂]
                have h : eIdx ⟨j.1 * n + l.1, by have := j.2; have := l.2; nlinarith⟩ = Sum.inl (j, l) :=
                  eIdx.apply_symm_apply (Sum.inl (j, l))
                rw [h]
            · funext r
              dsimp only
              rw [eIdx.apply_symm_apply] }
      rw [Fintype.sum_equiv eY _ (fun p =>
          if dec₁q (fun j => (p.1 j).1) ≠ m₁ ∨ dec₂q (fun j => (p.1 j).2) ≠ m₂ then
            (Wn.power q).trans (fun j => (enc₁q m₁ j, enc₂q m₂ j)) p.1 *
              (W.power (N - q * n)).trans (fun _ => (x₁₀, x₂₀)) p.2
          else 0) (fun y => ?_)]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun yq _ => ?_
        by_cases h : dec₁q (fun j => (yq j).1) ≠ m₁ ∨ dec₂q (fun j => (yq j).2) ≠ m₂
        · simp_rw [if_pos h, ← Finset.mul_sum, (W.power (N - q * n)).sum_one, mul_one]
        · simp [h]
      · -- Show the transition probability factors as (Wn^q) * (W^(N - q*n)).
        have hdec1 : dec₁ (fun i => (y i).1) = dec₁q (fun j => ((eY y).1 j).1) := rfl
        have hdec2 : dec₂ (fun i => (y i).2) = dec₂q (fun j => ((eY y).1 j).2) := rfl
        rw [hdec1, hdec2]
        by_cases h : dec₁q (fun j => ((eY y).1 j).1) ≠ m₁ ∨ dec₂q (fun j => ((eY y).1 j).2) ≠ m₂
        · rw [if_pos h, if_pos h]
          unfold DMC.power Wn icPower; dsimp only
          rw [Fintype.prod_equiv eIdx _ (fun s => match s with
            | Sum.inl (j, l) => W.trans (enc₁q m₁ j l, enc₂q m₂ j l) (((eY y).1 j).1 l, ((eY y).1 j).2 l)
            | Sum.inr r => W.trans (x₁₀, x₂₀) ((eY y).2 r)) (fun i => ?_)]
          · rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
          · dsimp only [eIdx, Equiv.coe_fn_mk, enc₁, enc₂, eY, proj₁, proj₂]
            split_ifs with hi
            · congr 1; apply congr_arg y; ext; exact (Nat.div_add_mod' i.1 n).symm
            · congr 1; apply congr_arg y; ext; change i.1 = q * n + (i.1 - q * n); omega
        · rw [if_neg h, if_neg h]
    rw [herr_eq]
    refine hbound.trans ?_
    -- Bound each of the 8 terms by δ / 8!
    have hq1 : Q₁ ≤ q := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hq_ge
    have hq2 : Q₂ ≤ q := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hq_ge
    have hq3 : Q₃ ≤ q := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hq_ge
    have hq4 : Q₄ ≤ q := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hq_ge
    have hq5 : log2 (1 / (δ / 8)) / ε ≤ (q : ℝ) :=
      le_trans hQ₅ (by exact_mod_cast le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hq_ge)
    have hq6 : (R₁ + R₂c + R₂p + 2) / ε ≤ (q : ℝ) :=
      le_trans hQ₆ (by exact_mod_cast le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hq_ge)
    have hpow_le : (2 : ℝ) ^ (-((q : ℝ) * ε)) ≤ δ / 8 := two_rpow_neg_le_of_ge hε hδ8 hq5
    have hqε_ge : R₁ + R₂c + R₂p + 2 ≤ (q : ℝ) * ε := (div_le_iff₀ hε).mp hq6
    have hN_div_n : (N : ℝ) / (n : ℝ) ≤ (q : ℝ) + 1 := by
      have h1 : (N : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast hN_lt.le
      rw [div_le_iff₀ hn_pos]; push_cast at h1; linarith
    have ht1 : 1 - ∑ xy ∈ jointTypicalSet P_UY1 q ε, (jointIidDist P_UY1 q).pmf xy ≤ δ / 8 := by
      linarith [hQ₁ q hq1]
    have ht2 : 1 - ∑ xy ∈ jointTypicalSet P_UY2 q ε, (jointIidDist P_UY2 q).pmf xy ≤ δ / 8 := by
      linarith [hQ₂ q hq2]
    have ht3 : 1 - ∑ t ∈ icTripleTypicalSet P_UX1Y1 q ε,
        (iidDist P_UX1Y1 q).pmf (tripleZipEquiv U (Fin n → X₁) (Fin n → Y₁) q t) ≤ δ / 8 := by
      linarith [hQ₃ q hq3]
    have ht4 : 1 - ∑ t ∈ icTripleTypicalSet P_UX2Y2 q ε,
        (iidDist P_UX2Y2 q).pmf (tripleZipEquiv U (Fin n → X₂) (Fin n → Y₂) q t) ≤ δ / 8 := by
      linarith [hQ₄ q hq4]
    -- Helper for packing terms with `M = 1` or `M - 1 ≤ 2^(N * r / n)`.
    have hpack (M : ℕ) (r I : ℝ) (hr0 : 0 ≤ r) (hrR : r ≤ R₁ + R₂c + R₂p)
        (hM_ub : ((M - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (r / (n : ℝ))))
        (hgap : 10 * ε ≤ I - r) (c : ℝ) (hc : c ≤ 4) :
        ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((q : ℝ) * (I - c * ε))) ≤ δ / 8 := by
      have hNr : (N : ℝ) * (r / (n : ℝ)) ≤ (q : ℝ) * r + (q : ℝ) * ε := by
        have h1 : (N : ℝ) * (r / (n : ℝ)) = ((N : ℝ) / (n : ℝ)) * r := by ring
        rw [h1]
        have h2 : ((N : ℝ) / (n : ℝ)) * r ≤ ((q : ℝ) + 1) * r :=
          mul_le_mul_of_nonneg_right hN_div_n hr0
        linarith
      calc ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((q : ℝ) * (I - c * ε)))
        _ ≤ (2 : ℝ) ^ ((N : ℝ) * (r / (n : ℝ))) * (2 : ℝ) ^ (-((q : ℝ) * (I - c * ε))) :=
            mul_le_mul_of_nonneg_right hM_ub (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ ((N : ℝ) * (r / (n : ℝ)) - (q : ℝ) * (I - c * ε)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← sub_eq_add_neg]
        _ ≤ (2 : ℝ) ^ (-((q : ℝ) * ε)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
            nlinarith
        _ ≤ δ / 8 := hpow_le
    have ht5 : ((M₂c - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((q : ℝ) * (I2c1 - 3 * ε))) ≤ δ / 8 := by
      by_cases h0 : R₂c = 0
      · simp [M₂c, h0]; linarith
      · have hM_ub : ((M₂c - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (r₂c / (n : ℝ))) := by
          dsimp only [M₂c]; rw [if_neg h0]
          have hpos : 0 < (2 : ℝ) ^ ((N : ℝ) * (r₂c / (n : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
          have h1 := Nat.ceil_lt_add_one hpos.le
          have hge1 : 1 ≤ Nat.ceil ((2 : ℝ) ^ ((N : ℝ) * (r₂c / (n : ℝ)))) := Nat.ceil_pos.mpr hpos
          rw [Nat.cast_sub hge1, Nat.cast_one]; linarith
        have hgap : 10 * ε ≤ I2c1 - r₂c := by
          have : 10 * ε ≤ g2c1 := by
            dsimp only [ε]; linarith [min_le_right (min g1 g2p) (min g2c1 g2c2), min_le_left g2c1 g2c2]
          simpa [g2c1, h0] using this
        exact hpack M₂c r₂c I2c1 (by positivity) (by nlinarith) hM_ub hgap 3 (by norm_num)
    have ht6 : ((M₂c - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((q : ℝ) * (I2c2 - 3 * ε))) ≤ δ / 8 := by
      by_cases h0 : R₂c = 0
      · simp [M₂c, h0]; linarith
      · have hM_ub : ((M₂c - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (r₂c / (n : ℝ))) := by
          dsimp only [M₂c]; rw [if_neg h0]
          have hpos : 0 < (2 : ℝ) ^ ((N : ℝ) * (r₂c / (n : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
          have h1 := Nat.ceil_lt_add_one hpos.le
          have hge1 : 1 ≤ Nat.ceil ((2 : ℝ) ^ ((N : ℝ) * (r₂c / (n : ℝ)))) := Nat.ceil_pos.mpr hpos
          rw [Nat.cast_sub hge1, Nat.cast_one]; linarith
        have hgap : 10 * ε ≤ I2c2 - r₂c := by
          have : 10 * ε ≤ g2c2 := by
            dsimp only [ε]; linarith [min_le_right (min g1 g2p) (min g2c1 g2c2), min_le_right g2c1 g2c2]
          simpa [g2c2, h0] using this
        exact hpack M₂c r₂c I2c2 (by positivity) (by nlinarith) hM_ub hgap 3 (by norm_num)
    have ht7 : ((M₁ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((q : ℝ) * (I1 - 4 * ε))) ≤ δ / 8 := by
      by_cases h0 : R₁ = 0
      · simp [M₁, r₁, h0]; linarith
      · have hM_ub : ((M₁ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (r₁ / (n : ℝ))) := by
          have hge1 : 1 ≤ M₁ := le_max_left 1 _
          rw [Nat.cast_sub hge1, Nat.cast_one]
          have hle : (M₁ : ℝ) ≤ max (1 : ℝ) ((2 : ℝ) ^ ((N : ℝ) * (r₁ / (n : ℝ)))) := by
            dsimp only [M₁]; push_cast
            exact max_le_max_left 1 (Nat.floor_le (Real.rpow_nonneg (by norm_num) _))
          have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (r₁ / (n : ℝ))) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          rw [max_eq_right h1le] at hle
          linarith
        have hgap : 10 * ε ≤ I1 - r₁ := by
          have : 10 * ε ≤ g1 := by
            dsimp only [ε]; linarith [min_le_left (min g1 g2p) (min g2c1 g2c2), min_le_left g1 g2p]
          simpa [g1, h0] using this
        exact hpack M₁ r₁ I1 (by positivity) (by nlinarith) hM_ub hgap 4 (by norm_num)
    have ht8 : ((M₂p - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((q : ℝ) * (I2p - 4 * ε))) ≤ δ / 8 := by
      by_cases h0 : R₂p = 0
      · simp [M₂p, h0]; linarith
      · have hM_ub : ((M₂p - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (r₂p / (n : ℝ))) := by
          dsimp only [M₂p]; rw [if_neg h0]
          have hpos : 0 < (2 : ℝ) ^ ((N : ℝ) * (r₂p / (n : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
          have h1 := Nat.ceil_lt_add_one hpos.le
          have hge1 : 1 ≤ Nat.ceil ((2 : ℝ) ^ ((N : ℝ) * (r₂p / (n : ℝ)))) := Nat.ceil_pos.mpr hpos
          rw [Nat.cast_sub hge1, Nat.cast_one]; linarith
        have hgap : 10 * ε ≤ I2p - r₂p := by
          have : 10 * ε ≤ g2p := by
            dsimp only [ε]; linarith [min_le_left (min g1 g2p) (min g2c1 g2c2), min_le_right g1 g2p]
          simpa [g2p, h0] using this
        exact hpack M₂p r₂p I2p (by positivity) (by nlinarith) hM_ub hgap 4 (by norm_num)
    linarith
  -- Take the limit as t → 1⁻ using closedness of icCapacityRegion W!
  have hcl : IsClosed (icCapacityRegion W) := isClosed_closure
  refine hcl.mem_of_tendsto (b := atTop)
    (f := fun k : ℕ => ((1 - 1 / ((k + 2 : ℕ) : ℝ)) * R₁ / (n : ℝ),
                       (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (R₂c + R₂p) / (n : ℝ)))
    ?_ (Filter.Eventually.of_forall fun k => hinterior _ ?_ ?_)
  · have htend1 : Tendsto (fun k : ℕ => 1 - 1 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
        dsimp only [Function.comp_def]
        push_cast; ring
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h0
      rw [sub_zero] at hsub
      exact hsub
    have hf1 : Tendsto (fun k : ℕ => (1 - 1 / ((k + 2 : ℕ) : ℝ)) * R₁ / (n : ℝ)) atTop
        (𝓝 (R₁ / (n : ℝ))) := by
      have h := (htend1.mul_const R₁).div_const (n : ℝ)
      rw [one_mul] at h
      exact h
    have hf2 : Tendsto (fun k : ℕ => (1 - 1 / ((k + 2 : ℕ) : ℝ)) * (R₂c + R₂p) / (n : ℝ)) atTop
        (𝓝 ((R₂c + R₂p) / (n : ℝ))) := by
      have h := (htend1.mul_const (R₂c + R₂p)).div_const (n : ℝ)
      rw [one_mul] at h
      exact h
    exact hf1.prodMk_nhds hf2
  · have hpos : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hle : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpos
    linarith
  · have hpos : 0 < 1 / ((k + 2 : ℕ) : ℝ) := by positivity
    linarith

end SequentialIC

end InfoTheory.PaperProofs.DmInterferenceChannelBounds
