import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Structural

/-!
# Erasure Profile Convexity and Corollary 2 (Common Deterministic Statistic)

Proves:
1. Polynomial representation, derivative bounds, and convexity of the `n`-letter erasure profile
   `G(q) = (1 / n) I(F; E_q(X)^n)` on `[0, 1]` (Verdú–Weissman 2008 / submodularity of conditional
   entropy, proved directly from the Bernstein polynomial expansion and conditioning reduces entropy).
2. **Corollary 2 (`cor:common-stat`)**: Complete characterization of `kSourceRegion P` when all
   three observations `Y_j` are independent erasures of a common deterministic statistic `S = d(X)`.
-/

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### General finite-alphabet erasure channel -/

/-- General erasure channel `E_q : X → Option X` revealing `x` with probability `q` and erasing
    (`none`) with probability `1 - q`. -/
def erasureChannelGen {X : Type} [Fintype X] [DecidableEq X]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Channel X (Option X) := fun x =>
  { pmf := fun o =>
      match o with
      | none => 1 - q
      | some x' => if x' = x then q else 0
    nonneg := fun o => by cases o with
      | none => linarith
      | some x' => dsimp only; split_ifs <;> linarith
    sum_one := by
      rw [Fintype.sum_option, Finset.sum_ite_eq' Finset.univ x]
      simp only [Finset.mem_univ, ↓reduceIte]; ring }

/-- Entropy of `E_q(X)` equals `h₂(q) + q * H(X)`. -/
lemma shannonEntropy_pushforward_erasure {X : Type} [Fintype X] [DecidableEq X]
    (PX : ProbDist X) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    shannonEntropy (pushforward PX (erasureChannelGen q hq0 hq1)) =
      binaryEntropy q + q * shannonEntropy PX := by
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_option]
  have hnone : (pushforward PX (erasureChannelGen q hq0 hq1)).pmf none = 1 - q := by
    dsimp only [pushforward, ProbDist.snd, jointOfChannel, erasureChannelGen]
    rw [← Finset.sum_mul, PX.sum_one, one_mul]
  have hsome : ∀ x : X, (pushforward PX (erasureChannelGen q hq0 hq1)).pmf (some x) = q * PX.pmf x := fun x => by
    dsimp only [pushforward, ProbDist.snd, jointOfChannel, erasureChannelGen]
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro x' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hnone]; simp_rw [hsome]
  by_cases hq : q = 0
  · subst hq; simp [negPLogP]
  · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
    have hterm : ∀ x : X, negPLogP (q * PX.pmf x) = q * negPLogP (PX.pmf x) + PX.pmf x * negPLogP q := fun x => by
      by_cases hpx : PX.pmf x = 0
      · rw [hpx]; simp [negPLogP]
      · have hpxp : 0 < PX.pmf x := lt_of_le_of_ne (PX.nonneg x) (Ne.symm hpx)
        unfold negPLogP
        rw [if_neg (not_le.mpr (mul_pos hqp hpxp)), if_neg (not_le.mpr hpxp), if_neg (not_le.mpr hqp)]
        unfold log2; rw [Real.log_mul hqp.ne' hpxp.ne', add_div]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, PX.sum_one, one_mul]
    ring

/-- Conditional entropy `H(E_q(X) | X) = h₂(q)`. -/
lemma condEntropy_erasure_given_X {X : Type} [Fintype X] [DecidableEq X]
    (PX : ProbDist X) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    condEntropy ((jointOfChannel PX (erasureChannelGen q hq0 hq1)).map Prod.swap) = binaryEntropy q := by
  unfold condEntropy
  have hsnd : ((jointOfChannel PX (erasureChannelGen q hq0 hq1)).map Prod.swap).snd = PX := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; change (jointOfChannel PX _).map Prod.fst = PX
    rw [← fst_eq_map]; exact jointOfChannel_fst PX _
  have hH_swap : shannonEntropy ((jointOfChannel PX (erasureChannelGen q hq0 hq1)).map Prod.swap) =
      shannonEntropy (jointOfChannel PX (erasureChannelGen q hq0 hq1)) :=
    InfoTheory.Bridge.shannonEntropy_map_injective _ Prod.swap_injective
  rw [hsnd, hH_swap]
  have hH_joint : shannonEntropy (jointOfChannel PX (erasureChannelGen q hq0 hq1)) =
      shannonEntropy PX + binaryEntropy q := by
    unfold shannonEntropy binaryEntropy
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : X, ∑ o : Option X, negPLogP ((jointOfChannel PX (erasureChannelGen q hq0 hq1)).pmf (x, o)) =
        negPLogP (PX.pmf x) + PX.pmf x * (negPLogP q + negPLogP (1 - q)) := fun x => by
      rw [Fintype.sum_option]
      dsimp only [jointOfChannel, erasureChannelGen]
      have hsum : ∑ x' : X, negPLogP (PX.pmf x * if x' = x then q else 0) = negPLogP (PX.pmf x * q) := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro x' _ hne; simp [hne, negPLogP]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      by_cases hpx : PX.pmf x = 0
      · rw [hpx]; simp [negPLogP]
      · have hpxp : 0 < PX.pmf x := lt_of_le_of_ne (PX.nonneg x) (Ne.symm hpx)
        have hmul : ∀ r : ℝ, 0 ≤ r → negPLogP (PX.pmf x * r) = r * negPLogP (PX.pmf x) + PX.pmf x * negPLogP r := fun r hr => by
          by_cases hr0 : r = 0
          · rw [hr0]; simp [negPLogP]
          · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
            unfold negPLogP
            rw [if_neg (not_le.mpr (mul_pos hpxp hrp)), if_neg (not_le.mpr hpxp), if_neg (not_le.mpr hrp)]
            unfold log2; rw [Real.log_mul hpxp.ne' hrp.ne', add_div]; ring
        rw [hmul (1 - q) (by linarith), hmul q hq0]; ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, PX.sum_one, one_mul]
  rw [hH_joint]; ring

/-! ### Bernstein polynomial erasure profile and convexity -/

/-- Subset conditional entropy `h(S) := H(X_S | F)` for `S ⊆ Fin n`. -/
def subsetCondEntropy {X : Type} [Fintype X] (PX : ProbDist X) (n K : ℕ)
    (f : (Fin n → X) → Fin K) (S : Finset (Fin n)) : ℝ :=
  condEntropy ((prodDist PX n).map (fun x => ((fun i : S => x i.1), f x)))

/-- Bernstein-weighted average `E_{T ~ Bern(q)^n}[H(X_T | F)] / n`. -/
def erasureCondPoly {X : Type} [Fintype X] (PX : ProbDist X) (n K : ℕ)
    (f : (Fin n → X) → Fin K) (q : ℝ) : ℝ :=
  (∑ S : Finset (Fin n), q ^ S.card * (1 - q) ^ (n - S.card) * subsetCondEntropy PX n K f S) / (n : ℝ)

/-- Erasure mutual information profile `G(q) = q H(X) - E_T[H(X_T | F)] / n`. -/
def erasureProfile {X : Type} [Fintype X] (PX : ProbDist X) (n K : ℕ)
    (f : (Fin n → X) → Fin K) (q : ℝ) : ℝ :=
  q * shannonEntropy PX - erasureCondPoly PX n K f q

/-- Submodularity of `S ↦ subsetCondEntropy PX n K f S`: adding `i` increases `H(X_S | F)` by
    at most `H(X)` and is nonincreasing in `S`. -/
lemma subsetCondEntropy_step_bounds {X : Type} [Fintype X] (PX : ProbDist X) (n K : ℕ)
    (f : (Fin n → X) → Fin K) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    0 ≤ subsetCondEntropy PX n K f (insert i S) - subsetCondEntropy PX n K f S ∧
    subsetCondEntropy PX n K f (insert i S) - subsetCondEntropy PX n K f S ≤ shannonEntropy PX := by
  -- Chain rule: H(X_{insert i S} | F) - H(X_S | F) = H(X_i | X_S, F)!
  let eIns : (∀ k : (insert i S : Finset (Fin n)), X) ≃ X × (∀ k : S, X) :=
    { toFun := fun g => (g ⟨i, Finset.mem_insert_self i S⟩, fun k => g ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
      invFun := fun p k => if h : k.1 = i then p.1 else p.2 ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩
      left_inv := fun g => by
        funext ⟨k, hk⟩; dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (by simp) ?_; funext ⟨k, hk⟩; dsimp only
        have hne : k ≠ i := fun heq => hi (heq ▸ hk)
        simp [hne] }
  have hstep : subsetCondEntropy PX n K f (insert i S) - subsetCondEntropy PX n K f S =
      condEntropy ((prodDist PX n).map (fun x => (x i, ((fun k : S => x k.1), f x)))) := by
    unfold subsetCondEntropy
    have hc := condEntropy_map_prodCongr ((prodDist PX n).map (fun x => ((fun k : (insert i S : Finset (Fin n)) => x k.1), f x))) eIns (Equiv.refl _)
    rw [InfoTheory.Bridge.map_comp_eq] at hc; rw [← hc]
    have hm : (prodDist PX n).map ((fun ab => (eIns ab.1, (Equiv.refl (Fin K)) ab.2)) ∘ fun x => ((fun k : (insert i S : Finset (Fin n)) => x k.1), f x)) =
        (prodDist PX n).map (fun x => ((x i, fun k : S => x k.1), f x)) := rfl
    rw [hm]; unfold condEntropy
    have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
      ((prodDist PX n).map (fun x => ((x i, fun k : S => x k.1), f x)))
      (f := fun p => (p.1.1, (p.1.2, p.2)))
      (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) (Prod.mk.inj (Prod.mk.inj h).2).2)
    rw [InfoTheory.Bridge.map_comp_eq] at hs1
    change shannonEntropy ((prodDist PX n).map (fun x => (x i, ((fun k : S => x k.1), f x)))) = _ at hs1
    have hs2 : ((prodDist PX n).map (fun x => (x i, ((fun k : S => x k.1), f x)))).snd =
        (prodDist PX n).map (fun x => ((fun k : S => x k.1), f x)) := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hs3 : ((prodDist PX n).map (fun x => ((x i, fun k : S => x k.1), f x))).snd =
        ((prodDist PX n).map (fun x => ((fun k : S => x k.1), f x))).snd := by
      rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [← hs1, hs2, hs3]; ring
  rw [hstep]
  refine ⟨condEntropy_nonneg _, ?_⟩
  have hle := condEntropy_le_shannonEntropy ((prodDist PX n).map (fun x => (x i, ((fun k : S => x k.1), f x))))
  have hfst : ((prodDist PX n).map (fun x => (x i, ((fun k : S => x k.1), f x)))).fst = PX := by
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
    exact prodDist_eval PX n i
  rw [hfst] at hle; exact hle

lemma subsetCondEntropy_submodular {X : Type} [Fintype X] (PX : ProbDist X) (n K : ℕ)
    (f : (Fin n → X) → Fin K) (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    subsetCondEntropy PX n K f (insert i (insert j S)) - subsetCondEntropy PX n K f (insert j S) ≤
    subsetCondEntropy PX n K f (insert i S) - subsetCondEntropy PX n K f S := by
  -- H(X_i | X_{insert j S}, F) ≤ H(X_i | X_S, F) by conditioning reduces entropy!
  have hstep : ∀ (T : Finset (Fin n)), i ∉ T →
      subsetCondEntropy PX n K f (insert i T) - subsetCondEntropy PX n K f T =
      condEntropy ((prodDist PX n).map (fun x => (x i, ((fun k : T => x k.1), f x)))) := fun T hiT => by
    let eIns : (∀ k : (insert i T : Finset (Fin n)), X) ≃ X × (∀ k : T, X) :=
      { toFun := fun g => (g ⟨i, Finset.mem_insert_self i T⟩, fun k => g ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
        invFun := fun p k => if h : k.1 = i then p.1 else p.2 ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩
        left_inv := fun g => by
          funext ⟨k, hk⟩; dsimp only; split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨a, b⟩ => by
          refine Prod.ext (by simp) ?_; funext ⟨k, hk⟩; dsimp only
          have hne : k ≠ i := fun heq => hiT (heq ▸ hk)
          simp [hne] }
    unfold subsetCondEntropy
    have hc := condEntropy_map_prodCongr ((prodDist PX n).map (fun x => ((fun k : (insert i T : Finset (Fin n)) => x k.1), f x))) eIns (Equiv.refl _)
    rw [InfoTheory.Bridge.map_comp_eq] at hc; rw [← hc]
    have hm : (prodDist PX n).map ((fun ab => (eIns ab.1, (Equiv.refl (Fin K)) ab.2)) ∘ fun x => ((fun k : (insert i T : Finset (Fin n)) => x k.1), f x)) =
        (prodDist PX n).map (fun x => ((x i, fun k : T => x k.1), f x)) := rfl
    rw [hm]; unfold condEntropy
    have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
      ((prodDist PX n).map (fun x => ((x i, fun k : T => x k.1), f x)))
      (f := fun p => (p.1.1, (p.1.2, p.2)))
      (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) (Prod.mk.inj (Prod.mk.inj h).2).2)
    rw [InfoTheory.Bridge.map_comp_eq] at hs1
    change shannonEntropy ((prodDist PX n).map (fun x => (x i, ((fun k : T => x k.1), f x)))) = _ at hs1
    have hs2 : ((prodDist PX n).map (fun x => (x i, ((fun k : T => x k.1), f x)))).snd =
        (prodDist PX n).map (fun x => ((fun k : T => x k.1), f x)) := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hs3 : ((prodDist PX n).map (fun x => ((x i, fun k : T => x k.1), f x))).snd =
        ((prodDist PX n).map (fun x => ((fun k : T => x k.1), f x))).snd := by
      rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [← hs1, hs2, hs3]; ring
  have hi' : i ∉ insert j S := by simp [hi, hij]
  rw [hstep (insert j S) hi', hstep S hi]
  let proj : ((∀ k : (insert j S : Finset (Fin n)), X) × Fin K) → ((∀ k : S, X) × Fin K) :=
    fun p => (fun k => p.1 ⟨k.1, Finset.mem_insert_of_mem k.2⟩, p.2)
  have hle := InfoTheory.Bridge.condEntropy_le_map_right ((prodDist PX n).map (fun x => (x i, ((fun k : (insert j S : Finset (Fin n)) => x k.1), f x)))) proj
  rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle

/-- Derivative identity for a general Boolean-cube Bernstein polynomial `∑_S q^|S| (1-q)^(n-|S|) h(S)`. -/
private lemma hasDerivAt_bernstein_cube {n : ℕ} (h : Finset (Fin n) → ℝ) (q : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ S : Finset (Fin n), t ^ S.card * (1 - t) ^ (n - S.card) * h S)
      (∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset,
        q ^ S.card * (1 - q) ^ (n - 1 - S.card) * (h (insert i S) - h S)) q := by
  have hd : ∀ S : Finset (Fin n),
      HasDerivAt (fun t : ℝ => t ^ S.card * (1 - t) ^ (n - S.card) * h S)
        (((S.card : ℝ) * q ^ (S.card - 1) * (1 - q) ^ (n - S.card) -
          ((n - S.card : ℕ) : ℝ) * q ^ S.card * (1 - q) ^ (n - S.card - 1)) * h S) q := fun S => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ S.card) ((S.card : ℝ) * q ^ (S.card - 1)) q :=
      hasDerivAt_pow S.card q
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (n - S.card))
        (-(((n - S.card : ℕ) : ℝ) * (1 - q) ^ (n - S.card - 1))) q := by
      have hc := (hasDerivAt_pow (n - S.card) (1 - q)).comp q ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q))
      simp only [Function.comp_def] at hc
      convert hc using 1; ring
    have h12 := h1.mul h2
    convert h12.mul_const (h S) using 1; ring
  convert HasDerivAt.sum (u := Finset.univ) (fun S _ => hd S) using 1
  · ext t; simp
  -- Match the sum over S with the double sum over (i, S ⊆ univ.erase i)!
  have hA : ∑ S : Finset (Fin n), (S.card : ℝ) * q ^ (S.card - 1) * (1 - q) ^ (n - S.card) * h S =
      ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset,
        q ^ S.card * (1 - q) ^ (n - 1 - S.card) * h (insert i S) := by
    have h1 : ∀ S : Finset (Fin n),
        (S.card : ℝ) * q ^ (S.card - 1) * (1 - q) ^ (n - S.card) * h S =
        ∑ i : Fin n, if i ∈ S then q ^ (S.card - 1) * (1 - q) ^ (n - S.card) * h S else 0 := fun S => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hf : (Finset.univ.filter fun i : Fin n => i ∈ S) = S := by ext i; simp
      rw [hf]; ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S hS => S.erase i) ?_ ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_powerset]; intro x hx
      rw [Finset.mem_erase] at hx; exact Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ _⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hi₁ : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have hi₂ : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
    · intro T hT
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
      refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩, ?_⟩
      exact Finset.erase_insert hiT
    · intro S hS
      have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
      have hc1 : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hiS
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hiS⟩
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      have hc2 : n - 1 - (S.erase i).card = n - S.card := by omega
      rw [hc2, hc1, Finset.insert_erase hiS]
  have hB : ∑ S : Finset (Fin n), ((n - S.card : ℕ) : ℝ) * q ^ S.card * (1 - q) ^ (n - S.card - 1) * h S =
      ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset,
        q ^ S.card * (1 - q) ^ (n - 1 - S.card) * h S := by
    have h1 : ∀ S : Finset (Fin n),
        ((n - S.card : ℕ) : ℝ) * q ^ S.card * (1 - q) ^ (n - S.card - 1) * h S =
        ∑ i : Fin n, if i ∉ S then q ^ S.card * (1 - q) ^ (n - S.card - 1) * h S else 0 := fun S => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hf : (Finset.univ.filter fun i : Fin n => i ∉ S) = Sᶜ := by ext i; simp
      rw [hf, Finset.card_compl, Fintype.card_fin]; ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => i ∉ S) = (Finset.univ.erase i).powerset := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, Finset.subset_iff, Finset.mem_erase]
      constructor
      · intro hiS x hx; exact ⟨fun heq => hiS (heq ▸ hx), trivial⟩
      · intro h hiS; exact (h hiS).1 rfl
    rw [hfilt]; refine Finset.sum_congr rfl fun S _ => ?_
    have : n - S.card - 1 = n - 1 - S.card := by omega
    rw [this]
  symm
  trans (∑ S : Finset (Fin n), ((S.card : ℝ) * q ^ (S.card - 1) * (1 - q) ^ (n - S.card) * h S)) -
      (∑ S : Finset (Fin n), (((n - S.card : ℕ) : ℝ) * q ^ S.card * (1 - q) ^ (n - S.card - 1) * h S))
  · rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun S _ => by ring
  rw [hA, hB, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun S _ => by ring

/-- Exact derivative and monotonicity/convexity of `erasureProfile` on `[0, 1]`. -/
theorem erasureProfile_properties {X : Type} [Fintype X] (PX : ProbDist X) {n K : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → X) → Fin K) :
    erasureProfile PX n K f 0 = 0 ∧
    erasureProfile PX n K f 1 = shannonEntropy PX - condEntropy ((prodDist PX n).map (fun x => (x, f x))) / (n : ℝ) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ∃ g : ℝ,
      HasDerivAt (erasureProfile PX n K f) g q ∧ 0 ≤ g ∧ g ≤ shannonEntropy PX) ∧
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (erasureProfile PX n K f) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0 : erasureProfile PX n K f 0 = 0 := by
    unfold erasureProfile erasureCondPoly
    rw [zero_mul, zero_sub, neg_eq_zero, div_eq_zero_iff]; left
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero, sub_zero, one_pow]
      unfold subsetCondEntropy
      haveI : Unique (∀ i : (∅ : Finset (Fin n)), X) := inferInstance
      apply le_antisymm _ (condEntropy_nonneg _)
      calc _ ≤ shannonEntropy ((prodDist PX n).map (fun x => ((fun i : (∅ : Finset (Fin n)) => x i.1), f x))).fst :=
            condEntropy_le_shannonEntropy _
        _ ≤ log2 (Fintype.card (∀ i : (∅ : Finset (Fin n)), X) : ℝ) := shannonEntropy_le_log2_card _
        _ = 0 := by rw [Fintype.card_unique]; simp [log2]
    · have hpos : S.card ≠ 0 := (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))
      rw [zero_pow hpos, zero_mul, zero_mul]
  have h1 : erasureProfile PX n K f 1 =
      shannonEntropy PX - condEntropy ((prodDist PX n).map (fun x => (x, f x))) / (n : ℝ) := by
    unfold erasureProfile erasureCondPoly; rw [one_mul]; congr 1; congr 1
    rw [Finset.sum_eq_single Finset.univ]
    · simp only [Finset.card_univ, Fintype.card_fin, one_pow, Nat.sub_self, pow_zero, one_mul]
      unfold subsetCondEntropy
      let eU : (∀ i : (Finset.univ : Finset (Fin n)), X) ≃ (Fin n → X) :=
        { toFun := fun g i => g ⟨i, Finset.mem_univ i⟩
          invFun := fun x i => x i.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hc := condEntropy_map_prodCongr ((prodDist PX n).map (fun x => ((fun i : (Finset.univ : Finset (Fin n)) => x i.1), f x))) eU (Equiv.refl _)
      rw [InfoTheory.Bridge.map_comp_eq] at hc; exact hc.symm
    · intro S _ hne
      have hlt : S.card < n := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hne⟩)
        simpa using this
      have hpos : n - S.card ≠ 0 := by omega
      rw [sub_self, zero_pow hpos, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- First derivative of erasureCondPoly is in [0, H(X)] and is nonincreasing on [0, 1]
  let dCond : ℝ → ℝ := fun q =>
    (∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset,
      q ^ S.card * (1 - q) ^ (n - 1 - S.card) *
        (subsetCondEntropy PX n K f (insert i S) - subsetCondEntropy PX n K f S)) / (n : ℝ)
  have hd_eq : ∀ q : ℝ, HasDerivAt (erasureProfile PX n K f) (shannonEntropy PX - dCond q) q := fun q => by
    have h1 := (hasDerivAt_id q).mul_const (shannonEntropy PX)
    have h2 := (hasDerivAt_bernstein_cube (subsetCondEntropy PX n K f) q).div_const (n : ℝ)
    have h12 := h1.sub h2
    convert h12 using 1
    · ext t; unfold erasureProfile erasureCondPoly; rfl
    · dsimp only [dCond]; ring
  have hd_bds : ∀ q ∈ Set.Icc (0 : ℝ) 1, 0 ≤ dCond q ∧ dCond q ≤ shannonEntropy PX := by
    intro q ⟨hq0, hq1⟩
    have hsum1 : ∀ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset,
        q ^ S.card * (1 - q) ^ (n - 1 - S.card) = 1 := fun i => by
      -- Binomial theorem on (Finset.univ.erase i) of size n - 1
      have hcard : (Finset.univ.erase i).card = n - 1 := by simp
      have h : ∑ S ∈ (Finset.univ.erase i).powerset, q ^ S.card * (1 - q) ^ (n - 1 - S.card) =
          ∑ k ∈ Finset.range ((Finset.univ.erase i).card + 1),
            (Finset.univ.erase i).card.choose k • (q ^ k * (1 - q) ^ (n - 1 - k)) :=
        Finset.sum_powerset_apply_card (fun k => q ^ k * (1 - q) ^ (n - 1 - k))
      rw [hcard] at h
      calc ∑ S ∈ (Finset.univ.erase i).powerset, q ^ S.card * (1 - q) ^ (n - 1 - S.card)
          = ∑ k ∈ Finset.range (n - 1 + 1), ((n - 1).choose k : ℝ) * (q ^ k * (1 - q) ^ (n - 1 - k)) := by
            rw [h]; refine Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]
        _ = (q + (1 - q)) ^ (n - 1) := by
            rw [add_pow]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = 1 := by ring_nf
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun S hS => ?_) hn_pos.le, ?_⟩
    · have hi : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      exact mul_nonneg (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _))
        (subsetCondEntropy_step_bounds PX n K f S i hi).1
    · rw [div_le_iff₀ hn_pos]
      calc ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset,
              q ^ S.card * (1 - q) ^ (n - 1 - S.card) * (subsetCondEntropy PX n K f (insert i S) - subsetCondEntropy PX n K f S)
          ≤ ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powerset,
              q ^ S.card * (1 - q) ^ (n - 1 - S.card) * shannonEntropy PX := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S hS => ?_
            have hi : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
            exact mul_le_mul_of_nonneg_left (subsetCondEntropy_step_bounds PX n K f S i hi).2
              (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _))
        _ = shannonEntropy PX * (n : ℝ) := by
            trans ∑ i : Fin n, (∑ S ∈ (Finset.univ.erase i).powerset, q ^ S.card * (1 - q) ^ (n - 1 - S.card)) * shannonEntropy PX
            · refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
            simp_rw [hsum1, one_mul]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Second derivative of erasureCondPoly is ≤ 0 (by submodularity), so dCond is antitone on [0, 1]!
  have hd_anti : AntitoneOn dCond (Set.Icc (0 : ℝ) 1) := by
    -- Differentiate each i-th term of dCond on [0, 1] using hasDerivAt_bernstein_cube on Fin (n - 1)!
    have hd_deriv_nonpos : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∃ d2 : ℝ, HasDerivAt dCond d2 q ∧ d2 ≤ 0 := by
      intro q ⟨hq0, hq1⟩
      -- For each i : Fin n, let e_i : Fin (n - 1) ≃ { k : Fin n // k ≠ i }
      have hterm : ∀ i : Fin n, ∃ d2i : ℝ,
          HasDerivAt (fun t : ℝ => ∑ S ∈ (Finset.univ.erase i).powerset,
            t ^ S.card * (1 - t) ^ (n - 1 - S.card) *
              (subsetCondEntropy PX n K f (insert i S) - subsetCondEntropy PX n K f S)) d2i q ∧ d2i ≤ 0 := fun i => by
        let m := n - 1
        have hcard : Fintype.card { k : Fin n // k ≠ i } = m := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin]
          have h1 : Fintype.card { k : Fin n // k = i } = 1 := Fintype.card_unique
          rw [h1]
        let e : Fin m ≃ { k : Fin n // k ≠ i } := (Fintype.equivFinOfCardEq hcard).symm
        let emb : Fin m ↪ Fin n := ⟨fun r => (e r).1, fun a b h => e.injective (Subtype.ext h)⟩
        let g : Finset (Fin m) → ℝ := fun T =>
          subsetCondEntropy PX n K f (insert i (T.map emb)) - subsetCondEntropy PX n K f (T.map emb)
        have hrew : (fun t : ℝ => ∑ S ∈ (Finset.univ.erase i).powerset,
            t ^ S.card * (1 - t) ^ (n - 1 - S.card) *
              (subsetCondEntropy PX n K f (insert i S) - subsetCondEntropy PX n K f S)) =
            (fun t : ℝ => ∑ T : Finset (Fin m), t ^ T.card * (1 - t) ^ (m - T.card) * g T) := by
          funext t
          symm
          refine Finset.sum_bij (fun T _ => T.map emb) ?_ ?_ ?_ ?_
          · intro T _; rw [Finset.mem_powerset]; intro x hx
            rcases Finset.mem_map.mp hx with ⟨r, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨(e r).2, Finset.mem_univ _⟩
          · intro T₁ _ T₂ _ heq; exact Finset.map_injective emb heq
          · intro S hS
            refine ⟨Finset.univ.filter (fun r : Fin m => emb r ∈ S), Finset.mem_univ _, ?_⟩
            ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨r, hr, rfl⟩; exact hr
            · intro hx
              have hne : x ≠ i := (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hx)).1
              exact ⟨e.symm ⟨x, hne⟩, by change (e (e.symm ⟨x, hne⟩)).1 ∈ S; rw [e.apply_symm_apply]; exact hx,
                by change (e (e.symm ⟨x, hne⟩)).1 = x; rw [e.apply_symm_apply]⟩
          · intro T _; simp only [Finset.card_map, g, m]
        rw [hrew]
        refine ⟨_, hasDerivAt_bernstein_cube g q, Finset.sum_nonpos fun r _ => Finset.sum_nonpos fun T hT => ?_⟩
        refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)) ?_
        have hrT : r ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
        have h1 : emb r ∉ T.map emb := fun h => hrT (by rcases Finset.mem_map.mp h with ⟨r', hr', heq⟩; exact emb.injective heq ▸ hr')
        have h2 : i ∉ T.map emb := fun h => by rcases Finset.mem_map.mp h with ⟨r', _, heq⟩; exact (e r').2 heq
        have hne : i ≠ emb r := (e r).2.symm
        dsimp only [g]; rw [Finset.map_insert]
        have hsub := subsetCondEntropy_submodular PX n K f (T.map emb) h2 h1 hne
        linarith
      choose d2i hd2i hle0 using hterm
      refine ⟨(∑ i : Fin n, d2i i) / (n : ℝ), ?_,
        div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun i _ => hle0 i) hn_pos.le⟩
      have hsum_d := (HasDerivAt.sum (u := Finset.univ) fun i _ => hd2i i).div_const (n : ℝ)
      convert hsum_d using 1
      ext t; simp only [dCond, Finset.sum_apply]
    exact antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun q hq => (hd_deriv_nonpos q hq).choose_spec.1.continuousAt.continuousWithinAt)
      (fun q hq => (hd_deriv_nonpos q (interior_subset hq)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun q hq => by
        obtain ⟨d2, hd2, hle⟩ := hd_deriv_nonpos q (interior_subset hq)
        rw [hd2.deriv]; exact hle)
  -- Hence erasureProfile' = H(X) - dCond is monotone on [0, 1], so erasureProfile is convex on [0, 1]!
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (erasureProfile PX n K f) := by
    have hmono_deriv : MonotoneOn (deriv (erasureProfile PX n K f)) (interior (Set.Icc (0 : ℝ) 1)) := by
      intro x hx y hy hxy
      rw [(hd_eq x).deriv, (hd_eq y).deriv]
      linarith [hd_anti (interior_subset hx) (interior_subset hy) hxy]
    exact hmono_deriv.convexOn_of_deriv (convex_Icc 0 1)
      (fun q _ => (hd_eq q).continuousAt.continuousWithinAt)
      (fun q _ => (hd_eq q).differentiableAt.differentiableWithinAt)
  exact ⟨h0, h1, fun q hq => ⟨shannonEntropy PX - dCond q, hd_eq q, by linarith [(hd_bds q hq).2], by linarith [(hd_bds q hq).1]⟩, hconv⟩

/-- Exact equality `(1 / n) * I(f(X^n); E_q(X)^n) = erasureProfile PX n K f q`. -/
lemma erasureProfile_eq_mutualInfo {X : Type} [Fintype X] [DecidableEq X]
    (PX : ProbDist X) {n K : ℕ} (hn : 1 ≤ n) (f : (Fin n → X) → Fin K)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    mutualInfo ((prodDist (jointOfChannel PX (erasureChannelGen q hq0 hq1)) n).map
      (fun z => (f (fun i => (z i).1), fun i => (z i).2))) / (n : ℝ) =
    erasureProfile PX n K f q := by
  -- Condition on the erasure mask S = { i | (z i).2 ≠ none }:
  -- (F, E_q^n) has the exact same mutual info as (F, (E_q^n, mask)) since mask is a function of E_q^n,
  -- and mask ~ Bern(q)^n is independent of (X^n, F)!
  let Pq := jointOfChannel PX (erasureChannelGen q hq0 hq1)
  let Pn := prodDist Pq n
  let mask : (Fin n → Option X) → Finset (Fin n) := fun o => Finset.univ.filter (fun i => (o i).isSome)
  have hmask_pmf : ∀ (S : Finset (Fin n)) (x : Fin n → X) (o : Fin n → Option X),
      (∀ i, o i = if i ∈ S then some (x i) else none) →
      Pn.pmf (fun i => (x i, o i)) =
        (prodDist PX n).pmf x * (q ^ S.card * (1 - q) ^ (n - S.card)) := fun S x o ho => by
    dsimp only [Pn, prodDist, Pq, jointOfChannel]
    rw [Finset.prod_mul_distrib]; congr 1
    calc ∏ i : Fin n, (erasureChannelGen q hq0 hq1 (x i)).pmf (o i)
        = ∏ i : Fin n, (if i ∈ S then q else 1 - q) := by
          refine Finset.prod_congr rfl fun i _ => ?_; rw [ho i]
          by_cases hi : i ∈ S <;> simp [hi, erasureChannelGen]
      _ = (∏ i ∈ S, q) * (∏ i ∈ Sᶜ, (1 - q)) := by
          rw [← Finset.prod_mul_prod_compl S]; refine congrArg₂ (· * ·)
            (Finset.prod_congr rfl fun i hi => by simp [hi])
            (Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi])
      _ = q ^ S.card * (1 - q) ^ (n - S.card) := by
          rw [Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  -- Compute H(E_q^n | F) = n h₂(q) + ∑_S q^|S| (1-q)^(n-|S|) H(X_S | F)!
  -- First, H(E_q^n) = n (h₂(q) + q H(X))
  have hH_Eq : shannonEntropy (Pn.map (fun z => fun i => (z i).2)) =
      (n : ℝ) * (binaryEntropy q + q * shannonEntropy PX) := by
    have hm : Pn.map (fun z => fun i => (z i).2) = prodDist (pushforward PX (erasureChannelGen q hq0 hq1)) n := by
      have : Pq.map Prod.snd = pushforward PX (erasureChannelGen q hq0 hq1) := by
        rw [← snd_eq_map]; exact jointOfChannel_snd PX _
      rw [← this, prodDist_map Pq Prod.snd n]
    rw [hm, shannonEntropy_prodDist, shannonEntropy_pushforward_erasure]
  -- Next, H(E_q^n | F) = H(mask) + H(E_q^n | mask, F) = n h₂(q) + ∑_S q^|S| (1-q)^(n-|S|) H(X_S | F)
  have hH_cond : condEntropy (Pn.map (fun z => (fun i => (z i).2, f (fun i => (z i).1)))) =
      (n : ℝ) * binaryEntropy q +
      ∑ S : Finset (Fin n), q ^ S.card * (1 - q) ^ (n - S.card) * subsetCondEntropy PX n K f S := by
    -- Express (E_q^n, F) via (mask, (X_mask, F)): for fixed mask S, E_q^n is in bijection with X_S!
    -- Even simpler: direct PMF calculation of H(E_q^n, F) - H(F)!
    have hF_eq : (Pn.map (fun z => (fun i => (z i).2, f (fun i => (z i).1)))).snd =
        (prodDist PX n).map f := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
      have h1 : Pn.map (fun z i => (z i).1) = prodDist PX n := by
        have : Pq.map Prod.fst = PX := by rw [← fst_eq_map]; exact jointOfChannel_fst PX _
        rw [← this, prodDist_map Pq Prod.fst n]
      rw [← h1, InfoTheory.Bridge.map_comp_eq]; rfl
    -- Compute H(E_q^n, F) by partitioning over o : Fin n → Option X by S = mask o!
    have hjoint_pmf : ∀ (o : Fin n → Option X) (k : Fin K),
        (Pn.map (fun z => (fun i => (z i).2, f (fun i => (z i).1)))).pmf (o, k) =
        q ^ (mask o).card * (1 - q) ^ (n - (mask o).card) *
        ((prodDist PX n).map (fun x => ((fun i : mask o => x i.1), f x))).pmf
          ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k) := fun o k => by
      dsimp only [ProbDist.map]
      -- Sum over z = (x, o) with f x = k and ∀ i, (o i = some (x i) if i ∈ mask o else none)
      have hLHS : ∑ z : Fin n → X × Option X,
          (if ((fun i => (z i).2), f (fun i => (z i).1)) = (o, k) then Pn.pmf z else 0) =
          ∑ x : Fin n → X,
            if ((fun i : mask o => x i.1), f x) = ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k) then
              (prodDist PX n).pmf x * (q ^ (mask o).card * (1 - q) ^ (n - (mask o).card)) else 0 := by
        -- Bijection x ↦ (fun i => (x i, o i)) on the nonzero terms
        let embed : (Fin n → X) → (Fin n → X × Option X) := fun x i => (x i, o i)
        have h1 : ∑ z : Fin n → X × Option X,
            (if ((fun i => (z i).2), f (fun i => (z i).1)) = (o, k) then Pn.pmf z else 0) =
            ∑ x : Fin n → X, if f x = k then Pn.pmf (embed x) else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun z _ => fun i => (z i).1) ?_ ?_ ?_ ?_
          · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj (Finset.mem_filter.mp hz).2).2⟩
          · intro z₁ hz₁ z₂ hz₂ heq; funext i
            have ho1 := congrFun (Prod.mk.inj (Finset.mem_filter.mp hz₁).2).1 i
            have ho2 := congrFun (Prod.mk.inj (Finset.mem_filter.mp hz₂).2).1 i
            exact Prod.ext (congrFun heq i) (ho1.trans ho2.symm)
          · intro x hx
            refine ⟨embed x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hx).2⟩, rfl⟩
          · intro z hz; congr 1; funext i
            exact Prod.ext rfl (congrFun (Prod.mk.inj (Finset.mem_filter.mp hz).2).1 i)
        rw [h1]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hmatch : (fun i : mask o => x i.1) = (fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2)
        · have ho_eq : ∀ i : Fin n, o i = if i ∈ mask o then some (x i) else none := fun i => by
            by_cases hi : i ∈ mask o
            · rw [if_pos hi]; have hget := congrFun hmatch ⟨i, hi⟩
              dsimp only at hget; rw [hget, Option.some_get]
            · rw [if_neg hi]; dsimp only [mask] at hi; simp at hi; exact hi
          by_cases hfk : f x = k
          · rw [if_pos hfk, if_pos (Prod.ext hmatch hfk)]; exact hmask_pmf (mask o) x o ho_eq
          · rw [if_neg hfk, if_neg (by intro h; exact hfk (Prod.mk.inj h).2)]
        · have hne_pair : ((fun i : mask o => x i.1), f x) ≠ ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k) := by
            intro h; exact hmatch (Prod.mk.inj h).1
          rw [if_neg hne_pair]
          by_cases hfk : f x = k
          · rw [if_pos hfk]
            -- Some i ∈ mask o has o i = some x' with x' ≠ x i, so Pn.pmf (embed x) = 0!
            have ⟨⟨i, hi⟩, hne⟩ : ∃ i : mask o, x i.1 ≠ (o i.1).get (Finset.mem_filter.mp i.2).2 := by
              by_contra hall; push_neg at hall; exact hmatch (funext hall)
            dsimp only [Pn, prodDist, embed, Pq, jointOfChannel]
            refine Finset.prod_eq_zero (i := i) (Finset.mem_univ i) (mul_eq_zero_of_right _ ?_)
            have his : (o i).isSome := (Finset.mem_filter.mp hi).2
            cases hox : o i with
            | none => simp [hox] at his
            | some x' =>
              dsimp only [erasureChannelGen]; rw [if_neg]; intro heq
              apply hne; simp [hox, heq]
          · rw [if_neg hfk]
      trans (∑ z : Fin n → X × Option X, if ((fun i => (z i).2), f (fun i => (z i).1)) = (o, k) then Pn.pmf z else 0)
      · refine Finset.sum_congr rfl fun _ _ => by congr
      rw [hLHS, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    -- Now sum negPLogP over (o, k) by grouping o by S = mask o!
    unfold condEntropy; rw [hF_eq]
    have hH_joint : shannonEntropy (Pn.map (fun z => (fun i => (z i).2, f (fun i => (z i).1)))) =
        (n : ℝ) * binaryEntropy q +
        ∑ S : Finset (Fin n), q ^ S.card * (1 - q) ^ (n - S.card) *
          shannonEntropy ((prodDist PX n).map (fun x => ((fun i : S => x i.1), f x))) := by
      unfold shannonEntropy; rw [Fintype.sum_prod_type]
      -- Group o by S = mask o: for each S, o with mask o = S is in bijection with g : ∀ i : S, X!
      have hgroup : ∀ o : Fin n → Option X,
          ∑ k : Fin K, negPLogP ((Pn.map (fun z => (fun i => (z i).2, f (fun i => (z i).1)))).pmf (o, k)) =
          q ^ (mask o).card * (1 - q) ^ (n - (mask o).card) *
            (∑ k : Fin K, negPLogP (((prodDist PX n).map (fun x => ((fun i : mask o => x i.1), f x))).pmf
              ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k))) +
          negPLogP (q ^ (mask o).card * (1 - q) ^ (n - (mask o).card)) *
            (∑ k : Fin K, ((prodDist PX n).map (fun x => ((fun i : mask o => x i.1), f x))).pmf
              ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k)) := fun o => by
        simp_rw [hjoint_pmf o]
        set w := q ^ (mask o).card * (1 - q) ^ (n - (mask o).card)
        have hw_nn : 0 ≤ w := mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
        have hmul : ∀ k : Fin K, negPLogP (w * ((prodDist PX n).map (fun x => ((fun i : mask o => x i.1), f x))).pmf
              ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k)) =
            w * negPLogP (((prodDist PX n).map (fun x => ((fun i : mask o => x i.1), f x))).pmf
              ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k)) +
            negPLogP w * ((prodDist PX n).map (fun x => ((fun i : mask o => x i.1), f x))).pmf
              ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k) := fun k => by
          set p := ((prodDist PX n).map (fun x => ((fun i : mask o => x i.1), f x))).pmf
            ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k)
          by_cases hw0 : w = 0
          · rw [hw0]; simp [negPLogP]
          · by_cases hp0 : p = 0
            · rw [hp0]; simp [negPLogP]
            · have hwp : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
              have hpp : 0 < p := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hp0)
              unfold negPLogP
              rw [if_neg (not_le.mpr (mul_pos hwp hpp)), if_neg (not_le.mpr hpp), if_neg (not_le.mpr hwp)]
              unfold log2; rw [Real.log_mul hwp.ne' hpp.ne', add_div]; ring
        simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [hgroup, Finset.sum_add_distrib]
      -- Partition sum over o by S = mask o using Finset.sum_fiberwise_of_maps_to
      have hpart1 : ∑ o : Fin n → Option X,
          q ^ (mask o).card * (1 - q) ^ (n - (mask o).card) *
            (∑ k : Fin K, negPLogP (((prodDist PX n).map (fun x => ((fun i : mask o => x i.1), f x))).pmf
              ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k))) =
          ∑ S : Finset (Fin n), q ^ S.card * (1 - q) ^ (n - S.card) *
            shannonEntropy ((prodDist PX n).map (fun x => ((fun i : S => x i.1), f x))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := mask) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun S _ => ?_
        unfold shannonEntropy; rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_bij (fun o ho => fun i : S => (o i.1).get (by
          have hm : mask o = S := (Finset.mem_filter.mp ho).2
          have hi : i.1 ∈ mask o := by rw [hm]; exact i.2
          exact (Finset.mem_filter.mp hi).2)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro o₁ ho₁ o₂ ho₂ heq
          have hm1 : mask o₁ = S := (Finset.mem_filter.mp ho₁).2
          have hm2 : mask o₂ = S := (Finset.mem_filter.mp ho₂).2
          funext i
          by_cases hi : i ∈ S
          · have h1 := congrFun heq ⟨i, hi⟩
            have hi1 : i ∈ mask o₁ := by rw [hm1]; exact hi
            have hi2 : i ∈ mask o₂ := by rw [hm2]; exact hi
            have hs1 : (o₁ i).isSome := (Finset.mem_filter.mp hi1).2
            have hs2 : (o₂ i).isSome := (Finset.mem_filter.mp hi2).2
            rw [← Option.some_get hs1, ← Option.some_get hs2]; exact congrArg some h1
          · have h1 : o₁ i = none := by
              have : i ∉ mask o₁ := hm1.symm ▸ hi; dsimp only [mask] at this; simp at this; exact this
            have h2 : o₂ i = none := by
              have : i ∉ mask o₂ := hm2.symm ▸ hi; dsimp only [mask] at this; simp at this; exact this
            rw [h1, h2]
        · intro g _
          let o : Fin n → Option X := fun i => if h : i ∈ S then some (g ⟨i, h⟩) else none
          have hmo : mask o = S := by
            ext i; simp only [mask, o, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with h <;> simp [h]
          refine ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmo⟩, ?_⟩
          funext ⟨i, hi⟩; simp [o, hi]
        · intro o ho
          have hm : mask o = S := (Finset.mem_filter.mp ho).2
          subst hm; rfl
      have hpart2 : ∑ o : Fin n → Option X,
          negPLogP (q ^ (mask o).card * (1 - q) ^ (n - (mask o).card)) *
            (∑ k : Fin K, ((prodDist PX n).map (fun x => ((fun i : mask o => x i.1), f x))).pmf
              ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k)) =
          (n : ℝ) * binaryEntropy q := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := mask) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        have hS_sum : ∀ S : Finset (Fin n),
            ∑ o ∈ Finset.univ.filter (fun o => mask o = S),
              negPLogP (q ^ (mask o).card * (1 - q) ^ (n - (mask o).card)) *
                (∑ k : Fin K, ((prodDist PX n).map (fun x => ((fun i : mask o => x i.1), f x))).pmf
                  ((fun i : mask o => (o i.1).get (Finset.mem_filter.mp i.2).2), k)) =
            negPLogP (q ^ S.card * (1 - q) ^ (n - S.card)) := fun S => by
          trans negPLogP (q ^ S.card * (1 - q) ^ (n - S.card)) *
              ∑ g : (∀ i : S, X), ∑ k : Fin K, ((prodDist PX n).map (fun x => ((fun i : S => x i.1), f x))).pmf (g, k)
          · rw [Finset.mul_sum]
            refine Finset.sum_bij (fun o ho => fun i : S => (o i.1).get (by
              have hm : mask o = S := (Finset.mem_filter.mp ho).2
              have hi : i.1 ∈ mask o := by rw [hm]; exact i.2
              exact (Finset.mem_filter.mp hi).2)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro o₁ ho₁ o₂ ho₂ heq
              have hm1 : mask o₁ = S := (Finset.mem_filter.mp ho₁).2
              have hm2 : mask o₂ = S := (Finset.mem_filter.mp ho₂).2
              funext i
              by_cases hi : i ∈ S
              · have h1 := congrFun heq ⟨i, hi⟩
                have hi1 : i ∈ mask o₁ := by rw [hm1]; exact hi
                have hi2 : i ∈ mask o₂ := by rw [hm2]; exact hi
                have hs1 : (o₁ i).isSome := (Finset.mem_filter.mp hi1).2
                have hs2 : (o₂ i).isSome := (Finset.mem_filter.mp hi2).2
                rw [← Option.some_get hs1, ← Option.some_get hs2]; exact congrArg some h1
              · have h1 : o₁ i = none := by
                  have : i ∉ mask o₁ := hm1.symm ▸ hi; dsimp only [mask] at this; simp at this; exact this
                have h2 : o₂ i = none := by
                  have : i ∉ mask o₂ := hm2.symm ▸ hi; dsimp only [mask] at this; simp at this; exact this
                rw [h1, h2]
            · intro g _
              let o : Fin n → Option X := fun i => if h : i ∈ S then some (g ⟨i, h⟩) else none
              have hmo : mask o = S := by
                ext i; simp only [mask, o, Finset.mem_filter, Finset.mem_univ, true_and]
                split_ifs with h <;> simp [h]
              refine ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmo⟩, ?_⟩
              funext ⟨i, hi⟩; simp [o, hi]
            · intro o ho; have hm : mask o = S := (Finset.mem_filter.mp ho).2; subst hm; rfl
          · rw [← Fintype.sum_prod_type, ProbDist.sum_one, mul_one]
        simp_rw [hS_sum]
        -- ∑ S, negPLogP (q^|S| (1-q)^(n-|S|)) = H(Bern(q)^n) = n h₂(q)!
        let Bq : ProbDist Bool :=
          { pmf := fun b => if b then q else 1 - q
            nonneg := fun b => by cases b <;> simp <;> linarith
            sum_one := by rw [Fintype.sum_bool]; simp }
        have hBq : shannonEntropy Bq = binaryEntropy q := by
          unfold shannonEntropy binaryEntropy; rw [Fintype.sum_bool]; simp [Bq]
        rw [← hBq, ← shannonEntropy_prodDist Bq n]
        unfold shannonEntropy
        refine Finset.sum_bij (fun S _ => fun i : Fin n => decide (i ∈ S)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro S₁ _ S₂ _ heq; ext i; have := congrFun heq i; simpa using this
        · intro b _; refine ⟨Finset.univ.filter (fun i => b i = true), Finset.mem_univ _, ?_⟩
          funext i; simp
        · intro S _; congr 1; dsimp only [prodDist, Bq]
          rw [← Finset.prod_mul_prod_compl S]
          refine congrArg₂ (· * ·)
            (by symm; trans ∏ _i ∈ S, q
                · refine Finset.prod_congr rfl fun i hi => by simp [hi]
                · rw [Finset.prod_const])
            (by symm; trans ∏ _i ∈ Sᶜ, (1 - q)
                · refine Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
                · rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin])
      rw [hpart1, hpart2, add_comm]; rfl
    rw [hH_joint]
    -- Subtract H(F) = ∑_S q^|S| (1-q)^(n-|S|) H(F)!
    have hsum_w : ∑ S : Finset (Fin n), q ^ S.card * (1 - q) ^ (n - S.card) = 1 := by
      have h : ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, q ^ S.card * (1 - q) ^ (n - S.card) =
          ∑ k ∈ Finset.range ((Finset.univ : Finset (Fin n)).card + 1),
            (Finset.univ : Finset (Fin n)).card.choose k • (q ^ k * (1 - q) ^ (n - k)) :=
        Finset.sum_powerset_apply_card (fun k => q ^ k * (1 - q) ^ (n - k))
      rw [Finset.card_univ, Fintype.card_fin] at h
      calc ∑ S : Finset (Fin n), q ^ S.card * (1 - q) ^ (n - S.card)
          = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, q ^ S.card * (1 - q) ^ (n - S.card) := by
            refine Finset.sum_congr (by ext S; simp) (fun _ _ => rfl)
        _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (q ^ k * (1 - q) ^ (n - k)) := by
            rw [h]; refine Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]
        _ = (q + (1 - q)) ^ n := by rw [add_pow]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = 1 := by ring_nf
    have hHF_eq : shannonEntropy ((prodDist PX n).map f) =
        ∑ S : Finset (Fin n), q ^ S.card * (1 - q) ^ (n - S.card) *
          shannonEntropy ((prodDist PX n).map (fun x => ((fun i : S => x i.1), f x))).snd := by
      have hsnd : ∀ S : Finset (Fin n),
          ((prodDist PX n).map (fun x => ((fun i : S => x i.1), f x))).snd = (prodDist PX n).map f := fun S => by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      simp_rw [hsnd, ← Finset.sum_mul, hsum_w, one_mul]
    rw [hHF_eq]; unfold subsetCondEntropy condEntropy
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  -- Combine H(E_q^n) - H(E_q^n | F) = I(F; E_q^n)
  rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
  have hsw : (Pn.map (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap =
      Pn.map (fun z => (fun i => (z i).2, f (fun i => (z i).1))) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have hfst : (Pn.map (fun z => (fun i => (z i).2, f (fun i => (z i).1)))).fst =
      Pn.map (fun z => fun i => (z i).2) := by
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hsw, hfst, hH_Eq, hH_cond]
  unfold erasureProfile erasureCondPoly
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  field_simp [hn_ne]; ring

/-! ### Corollary 2 (`cor:common-stat`): Erasures of a common deterministic statistic -/

/-- Basis vertex for Corollary 2 at parameter `r ∈ [0, 1]`. -/
def commonStatVertex (HS : ℝ) (q : Fin 3 → ℝ) (r : ℝ) : Fin 4 → ℝ :=
  Fin.cases (r * HS) (fun j => binaryEntropy (q j) + HS * min (q j) r)

/-- Any concave function `g : [0, 1] → ℝ` with `g(0) = 0` and secant slopes in `[0, 1]` evaluated
    on `{0, q 0, q 1, q 2, 1}` is a convex combination of the five basis profiles `t ↦ min t r`. -/
private lemma concave_unit_slope_convex_comb (q : Fin 3 → ℝ) (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    (g : ℝ → ℝ) (hg0 : g 0 = 0)
    (hslope : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → 0 ≤ (g y - g x) / (y - x) ∧ (g y - g x) / (y - x) ≤ 1)
    (hanti : ∀ x y z : ℝ, 0 ≤ x → x < y → y < z → z ≤ 1 →
      (g z - g y) / (z - y) ≤ (g y - g x) / (y - x)) :
    ∃ (w : Fin 5 → ℝ) (r : Fin 5 → ℝ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ k, r k = 0 ∨ r k = q 0 ∨ r k = q 1 ∨ r k = q 2 ∨ r k = 1) ∧
      g 1 = ∑ k, w k * r k ∧
      ∀ j : Fin 3, g (q j) = ∑ k, w k * min (q j) (r k) := by
  -- Sort the 5 points ![0, q 0, q 1, q 2, 1] into nondecreasing order r : Fin 5 → ℝ!
  let raw : Fin 5 → ℝ := ![0, q 0, q 1, q 2, 1]
  let σ := Tuple.sort raw
  let r : Fin 5 → ℝ := raw ∘ σ
  have hr_mono : Monotone r := Tuple.monotone_sort raw
  have hr_mem : ∀ k : Fin 5, r k = 0 ∨ r k = q 0 ∨ r k = q 1 ∨ r k = q 2 ∨ r k = 1 := fun k => by
    generalize hm : σ k = m; fin_cases m <;> simp [r, raw, hm]
  have hr_bds : ∀ k : Fin 5, 0 ≤ r k ∧ r k ≤ 1 := fun k => by
    rcases hr_mem k with h | h | h | h | h <;> rw [h]
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hq 0
    · exact hq 1
    · exact hq 2
    · exact ⟨zero_le_one, le_rfl⟩
  have hr0 : r 0 = 0 := by
    apply le_antisymm _ (hr_bds 0).1
    have := hr_mono (Fin.zero_le (σ.symm 0))
    simpa [r, raw] using this
  have hr4 : r 4 = 1 := by
    apply le_antisymm (hr_bds 4).2
    have := hr_mono (Fin.le_last (σ.symm 4))
    simpa [r, raw] using this
  -- Define slopes s : Fin 4 → ℝ inductively from right to left (if r (k+1) = r k, inherit previous slope)!
  -- Even cleaner: define s_raw k = if r k.succ = r k.castSucc then 1 else (g (r k.succ) - g (r k.castSucc)) / (r k.succ - r k.castSucc)
  -- Wait: if r k.succ = r k.castSucc, we want s k to lie between s (k-1) and s (k+1)!
  -- Define s k := inf over all m ≤ k with r m.succ > r m.castSucc of slope(m) (or 1 if none)!
  let slope : Fin 4 → ℝ := fun k =>
    if h : r k.castSucc < r k.succ then (g (r k.succ) - g (r k.castSucc)) / (r k.succ - r k.castSucc) else 0
  let s : Fin 4 → ℝ := fun k =>
    if h : ∃ m : Fin 4, m ≤ k ∧ r m.castSucc < r m.succ then
      ((Finset.univ.filter (fun m : Fin 4 => m ≤ k ∧ r m.castSucc < r m.succ)).inf'
        (by obtain ⟨m, hm⟩ := h; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩) slope)
    else 1
  -- Check: 0 ≤ s k ≤ 1, s is antitone, and whenever r k.castSucc < r k.succ, s k = slope k!
  have hslope_anti : ∀ m₁ m₂ : Fin 4, m₁ ≤ m₂ → r m₁.castSucc < r m₁.succ → r m₂.castSucc < r m₂.succ →
      slope m₂ ≤ slope m₁ := fun m₁ m₂ hle h1 h2 => by
    dsimp only [slope]; rw [dif_pos h1, dif_pos h2]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hmid : r m₁.succ ≤ r m₂.castSucc := hr_mono (by exact Fin.succ_le_castSucc_iff.mpr hlt)
      rcases eq_or_lt_of_le hmid with heq | hlt2
      · rw [← heq]; exact hanti _ _ _ (hr_bds _).1 h1 (heq ▸ h2) (hr_bds _).2
      · have h12 := hanti _ _ _ (hr_bds _).1 h1 hlt2 (hr_bds _).2
        have h23 := hanti _ _ _ (hr_bds _).1 hlt2 h2 (hr_bds _).2
        exact le_trans h23 h12
  have hs_eq : ∀ k : Fin 4, r k.castSucc < r k.succ → s k = slope k := fun k hk => by
    dsimp only [s]; rw [dif_pos ⟨k, le_rfl, hk⟩]
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hk⟩)
    · rw [Finset.le_inf'_iff]; intro m hm
      obtain ⟨hmk, hmlt⟩ := (Finset.mem_filter.mp hm).2
      exact hslope_anti m k hmk hmlt hk
  have hs_bds : ∀ k : Fin 4, 0 ≤ s k ∧ s k ≤ 1 := fun k => by
    dsimp only [s]; split_ifs with h
    · constructor
      · rw [Finset.le_inf'_iff]; intro m hm
        have hmlt := (Finset.mem_filter.mp hm).2.2
        dsimp only [slope]; rw [dif_pos hmlt]
        exact (hslope _ _ (hr_bds _).1 hmlt (hr_bds _).2).1
      · obtain ⟨m, hmk, hmlt⟩ := h
        refine le_trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk, hmlt⟩)) ?_
        dsimp only [slope]; rw [dif_pos hmlt]
        exact (hslope _ _ (hr_bds _).1 hmlt (hr_bds _).2).2
    · exact ⟨zero_le_one, le_rfl⟩
  have hs_anti : Antitone s := fun k₁ k₂ hle => by
    dsimp only [s]
    by_cases h2 : ∃ m : Fin 4, m ≤ k₂ ∧ r m.castSucc < r m.succ <;>
    by_cases h1 : ∃ m : Fin 4, m ≤ k₁ ∧ r m.castSucc < r m.succ <;>
    simp only [h2, h1, ↓reduceDIte]
    · rw [Finset.le_inf'_iff]; intro m hm
      obtain ⟨hmk1, hmlt⟩ := (Finset.mem_filter.mp hm).2
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hmk1 hle, hmlt⟩)
    · obtain ⟨m, hmk2, hmlt⟩ := h2
      refine le_trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk2, hmlt⟩)) ?_
      dsimp only [slope]; rw [dif_pos hmlt]
      exact (hslope _ _ (hr_bds _).1 hmlt (hr_bds _).2).2
    · exfalso; obtain ⟨m, hmk1, hmlt⟩ := h1; exact h2 ⟨m, le_trans hmk1 hle, hmlt⟩
    · exact le_rfl
  -- Define weights w : Fin 5 → ℝ: w 0 = 1 - s 0, w 1 = s 0 - s 1, w 2 = s 1 - s 2, w 3 = s 2 - s 3, w 4 = s 3!
  let w : Fin 5 → ℝ := ![1 - s 0, s 0 - s 1, s 1 - s 2, s 2 - s 3, s 3]
  have hw_nn : ∀ k : Fin 5, 0 ≤ w k := fun k => by
    fin_cases k
    · simp [w]; linarith [(hs_bds 0).2]
    · simp [w]; linarith [hs_anti (by decide : (0 : Fin 4) ≤ 1)]
    · simp [w]; linarith [hs_anti (by decide : (1 : Fin 4) ≤ 2)]
    · simp [w]; linarith [hs_anti (by decide : (2 : Fin 4) ≤ 3)]
    · simp [w]; exact (hs_bds 3).1
  have hw_sum : ∑ k : Fin 5, w k = 1 := by
    rw [Fin.sum_univ_five]; simp [w]
  -- Telescoping identity: for every m : Fin 5, g (r m) = ∑ k, w k * min (r m) (r k)!
  have hstep : ∀ k : Fin 4, s k * (r k.succ - r k.castSucc) = g (r k.succ) - g (r k.castSucc) := fun k => by
    rcases eq_or_lt_of_le (hr_mono (Fin.castSucc_le_succ k)) with heq | hlt
    · rw [heq, sub_self, mul_zero, sub_self]
    · rw [hs_eq k hlt]; dsimp only [slope]; rw [dif_pos hlt]
      exact div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  have htele : ∀ m : Fin 5, g (r m) = ∑ k : Fin 5, w k * min (r m) (r k) := fun m => by
    rw [Fin.sum_univ_five]
    have h01 : r 0 ≤ r 1 := hr_mono (by decide)
    have h12 : r 1 ≤ r 2 := hr_mono (by decide)
    have h23 : r 2 ≤ r 3 := hr_mono (by decide)
    have h34 : r 3 ≤ r 4 := hr_mono (by decide)
    have hs0 : s 0 * (r 1 - r 0) = g (r 1) - g (r 0) := hstep 0
    have hs1 : s 1 * (r 2 - r 1) = g (r 2) - g (r 1) := hstep 1
    have hs2 : s 2 * (r 3 - r 2) = g (r 3) - g (r 2) := hstep 2
    have hs3 : s 3 * (r 4 - r 3) = g (r 4) - g (r 3) := hstep 3
    rw [hr0, hg0] at hs0
    have h0_le : ∀ k : Fin 5, 0 ≤ r k := fun k => (hr_bds k).1
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by fin_cases m <;> simp
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl
    · simp [w, hr0, hg0, min_eq_left (h0_le 1), min_eq_left (h0_le 2), min_eq_left (h0_le 3), min_eq_left (h0_le 4)]
    · simp [w, hr0, min_eq_right (h0_le 1), min_eq_left h12, min_eq_left (le_trans h12 h23),
        min_eq_left (le_trans h12 (le_trans h23 h34))]; linarith
    · simp [w, hr0, min_eq_right (h0_le 2), min_eq_right h12, min_eq_left h23,
        min_eq_left (le_trans h23 h34)]; linarith
    · simp [w, hr0, min_eq_right (h0_le 3), min_eq_right (le_trans h12 h23),
        min_eq_right h23, min_eq_left h34]; linarith
    · simp [w, hr0, min_eq_right (h0_le 4), min_eq_right (le_trans h12 (le_trans h23 h34)),
        min_eq_right (le_trans h23 h34), min_eq_right h34]; linarith
  refine ⟨w, r, hw_nn, hw_sum, hr_mem, ?_, ?_⟩
  · have h := htele 4; rw [hr4] at h
    rw [h]; refine Finset.sum_congr rfl fun k _ => ?_; rw [min_eq_right (hr_bds k).2]
  · intro j
    have hidx : ∃ m : Fin 5, r m = q j := by
      fin_cases j
      · exact ⟨σ.symm 1, by simp [r, raw]⟩
      · exact ⟨σ.symm 2, by simp [r, raw]⟩
      · exact ⟨σ.symm 3, by simp [r, raw]⟩
    rcases hidx with ⟨m, hm⟩
    rw [← hm]; exact htele m

/-- **Corollary 2 (`cor:common-stat`)**:
    When each `Y_j` is an independent `q_j`-erasure of a common deterministic statistic `S = d(X)`,
    `kSourceRegion P` is the Minkowski sum of `[0, H(X | S)] e₀` and the convex hull of the five
    vertices `commonStatVertex H(S) q r` for `r ∈ {0, q 0, q 1, q 2, 1}`. -/
theorem common_stat_erasure_region {X S : Type} [Fintype X] [Fintype S] [DecidableEq S]
    (PX : ProbDist X) (d : X → S) (q : Fin 3 → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (P : ProbDist (X × (∀ j : Fin 3, Option S)))
    (hmargX : P.fst = PX)
    (hmargY : ∀ j : Fin 3, P.map (fun t => (t.1, t.2 j)) =
      jointOfChannel PX (fun x => erasureChannelGen (q j) (hq0 j) (hq1 j) (d x))) :
    let PS := PX.map d
    let HS := shannonEntropy PS
    let HXgS := condEntropy (PX.map (fun x => (x, d x)))
    let V : Set (Fin 4 → ℝ) :=
      { commonStatVertex HS q 0, commonStatVertex HS q (q 0), commonStatVertex HS q (q 1),
        commonStatVertex HS q (q 2), commonStatVertex HS q 1 }
    kSourceRegion P =
      { u : Fin 4 → ℝ | ∃ v ∈ convexHull ℝ V, ∃ t : ℝ, 0 ≤ t ∧ t ≤ HXgS ∧
          u = v + t • (Fin.cases (1 : ℝ) (fun _ => (0 : ℝ))) } := by
  intro PS HS HXgS V
  -- Construct the base source P_S on S with independent erasures E_{q_j}(S)
  let W_S : Channel S (∀ j : Fin 3, Option S) := fun s =>
    { pmf := fun ys => ∏ j : Fin 3, (erasureChannelGen (q j) (hq0 j) (hq1 j) s).pmf (ys j)
      nonneg := fun ys => Finset.prod_nonneg fun j _ => (erasureChannelGen _ _ _ _).nonneg _
      sum_one := by
        rw [← Fintype.prod_sum (fun (j : Fin 3) (o : Option S) => (erasureChannelGen (q j) (hq0 j) (hq1 j) s).pmf o)]
        exact Finset.prod_eq_one fun j _ => (erasureChannelGen _ _ _ _).sum_one }
  let P_S : ProbDist (S × (∀ j : Fin 3, Option S)) := jointOfChannel PS W_S
  have hPS_fst : P_S.fst = PS := jointOfChannel_fst PS W_S
  have hPS_marg : ∀ j : Fin 3, P_S.map (fun t => (t.1, t.2 j)) =
      jointOfChannel PS (erasureChannelGen (q j) (hq0 j) (hq1 j)) := fun j => by
    apply ProbDist.ext_pmf; funext ⟨s, o⟩
    dsimp only [ProbDist.map, P_S, jointOfChannel, W_S]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
    · dsimp only
      have hrew : ∑ ys : ∀ j : Fin 3, Option S,
          (if (s, ys j) = (s, o) then PS.pmf s * ∏ k : Fin 3, (erasureChannelGen (q k) (hq0 k) (hq1 k) s).pmf (ys k) else 0) =
          PS.pmf s * ∑ ys : ∀ j : Fin 3, Option S,
            ∏ k : Fin 3, (if k = j then (if ys k = o then (erasureChannelGen (q k) (hq0 k) (hq1 k) s).pmf (ys k) else 0)
              else (erasureChannelGen (q k) (hq0 k) (hq1 k) s).pmf (ys k)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
        by_cases h : ys j = o
        · simp only [Prod.mk.injEq, true_and, h, ↓reduceIte]; congr 1
          refine Finset.prod_congr rfl fun k _ => ?_
          by_cases hkj : k = j
          · subst hkj; simp [h]
          · simp [hkj]
        · simp only [Prod.mk.injEq, true_and, h, ↓reduceIte]; symm
          exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h]))
      trans (∑ ys : ∀ j : Fin 3, Option S,
        if (s, ys j) = (s, o) then PS.pmf s * ∏ k : Fin 3, (erasureChannelGen (q k) (hq0 k) (hq1 k) s).pmf (ys k) else 0)
      · refine Finset.sum_congr rfl fun ys _ => by congr
      rw [hrew, ← Fintype.prod_sum (fun (k : Fin 3) (ok : Option S) =>
        if k = j then (if ok = o then (erasureChannelGen (q k) (hq0 k) (hq1 k) s).pmf ok else 0)
        else (erasureChannelGen (q k) (hq0 k) (hq1 k) s).pmf ok)]
      rw [Finset.prod_eq_single j]
      · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      · intro k _ hne; simp only [if_neg hne]; exact (erasureChannelGen _ _ _ _).sum_one
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Reduce P to P_S via Proposition 1(a) (source_refinement_exact) + kSourceRegion_eq_of_marginals!
  let P_ref : ProbDist (X × (∀ j : Fin 3, Option S)) := jointOfChannel PX (fun x => W_S (d x))
  have hP_eq_ref : kSourceRegion P = kSourceRegion P_ref := by
    refine kSourceRegion_eq_of_marginals P P_ref ?_ ?_
    · rw [hmargX]; exact (jointOfChannel_fst PX _).symm
    · intro j; rw [hmargY j]
      apply ProbDist.ext_pmf; funext ⟨x, o⟩
      dsimp only [ProbDist.map, P_ref, jointOfChannel, W_S]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · classical
        dsimp only
        have hrew : ∑ ys : ∀ j : Fin 3, Option S,
            (if (x, ys j) = (x, o) then PX.pmf x * ∏ k : Fin 3, (erasureChannelGen (q k) (hq0 k) (hq1 k) (d x)).pmf (ys k) else 0) =
            PX.pmf x * ∑ ys : ∀ j : Fin 3, Option S,
              ∏ k : Fin 3, (if k = j then (if ys k = o then (erasureChannelGen (q k) (hq0 k) (hq1 k) (d x)).pmf (ys k) else 0)
                else (erasureChannelGen (q k) (hq0 k) (hq1 k) (d x)).pmf (ys k)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
          by_cases h : ys j = o
          · simp only [Prod.mk.injEq, true_and, h, ↓reduceIte]; congr 1
            refine Finset.prod_congr rfl fun k _ => ?_
            by_cases hkj : k = j
            · subst hkj; simp [h]
            · simp [hkj]
          · simp only [Prod.mk.injEq, true_and, h, ↓reduceIte]; symm
            exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h]))
        symm
        trans (∑ ys : ∀ j : Fin 3, Option S,
          if (x, ys j) = (x, o) then PX.pmf x * ∏ k : Fin 3, (erasureChannelGen (q k) (hq0 k) (hq1 k) (d x)).pmf (ys k) else 0)
        · refine Finset.sum_congr rfl fun ys _ => by congr
        rw [hrew, ← Fintype.prod_sum (fun (k : Fin 3) (ok : Option S) =>
          if k = j then (if ok = o then (erasureChannelGen (q k) (hq0 k) (hq1 k) (d x)).pmf ok else 0)
          else (erasureChannelGen (q k) (hq0 k) (hq1 k) (d x)).pmf ok)]
        rw [Finset.prod_eq_single j]
        · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
        · intro k _ hne; simp only [if_neg hne]; exact (erasureChannelGen _ _ _ _).sum_one
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Note P_S = P_ref.map (fun t => (d t.1, t.2)) and Y ⊥ X | d(X) under P_ref!
  have hPS_map : P_S = P_ref.map (fun t => (d t.1, t.2)) := by
    apply ProbDist.ext_pmf; funext ⟨s, ys⟩
    dsimp only [P_S, P_ref, PS, ProbDist.map, jointOfChannel]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single ys]
    · by_cases h : d x = s <;> simp [h]
    · intro ys' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmarkov_ref : IsMarkovChain (P_ref.map (fun t => (t.1, d t.1, t.2))) := by
    classical
    unfold IsMarkovChain
    rw [InfoTheory.Bridge.map_comp_eq]
    let Q := P_ref.map (fun t => (t.1, t.2, d t.1))
    change condMutualInfo Q = 0
    rw [InfoTheory.Bridge.condMutualInfo_eq_zero_iff]
    apply ProbDist.ext_pmf; funext ⟨x, ys, s⟩
    have hcd : (InfoTheory.Bridge.condIndepDist Q).pmf (x, ys, s) =
        if (Q.map (fun t => t.2.2)).pmf s = 0 then 0
        else (Q.map fun t => (t.1, t.2.2)).pmf (x, s) * (Q.map fun t => (t.2.1, t.2.2)).pmf (ys, s) /
          (Q.map (fun t => t.2.2)).pmf s := rfl
    rw [hcd]
    have hQ_pmf : Q.pmf (x, ys, s) = if d x = s then PX.pmf x * (W_S (d x)).pmf ys else 0 := by
      dsimp only [Q, ProbDist.map, P_ref, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · dsimp only
        rw [Finset.sum_eq_single ys]
        · by_cases h : d x = s <;> simp [h]
        · intro ys' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQ_xs : (Q.map fun t => (t.1, t.2.2)).pmf (x, s) = if d x = s then PX.pmf x else 0 := by
      dsimp only [Q]; rw [InfoTheory.Bridge.map_comp_eq]
      dsimp only [ProbDist.map, P_ref, jointOfChannel, Function.comp_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · dsimp only
        by_cases h : d x = s
        · simp only [h, ↓reduceIte, ← Finset.mul_sum, (W_S s).sum_one, mul_one]
        · simp only [h, ↓reduceIte, Prod.mk.injEq, true_and, Finset.sum_const_zero]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQ_snd : Q.map (fun t => (t.2.1, t.2.2)) = P_S.map Prod.swap := by
      rw [hPS_map]; dsimp only [Q]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
    have hQ_ss : Q.map (fun t => t.2.2) = PS := by
      have : (Q.map (fun t => (t.2.1, t.2.2))).snd = Q.map (fun t => t.2.2) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [← this, hQ_snd, snd_eq_map, InfoTheory.Bridge.map_comp_eq]
      change P_S.map Prod.fst = PS; rw [← fst_eq_map, hPS_fst]
    have hQ_ys : (Q.map (fun t => (t.2.1, t.2.2))).pmf (ys, s) = PS.pmf s * (W_S s).pmf ys := by
      rw [hQ_snd]; dsimp only [ProbDist.map, P_S, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · dsimp only; rw [Finset.sum_eq_single ys]
        · simp
        · intro ys' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQ_pmf, hQ_xs, hQ_ys, hQ_ss]
    by_cases hdx : d x = s
    · subst hdx
      simp only [↓reduceIte]
      by_cases hPS0 : PS.pmf (d x) = 0
      · simp only [hPS0, ↓reduceIte]
        have hPX0 : PX.pmf x = 0 := by
          have hle : PX.pmf x ≤ PS.pmf (d x) := by
            dsimp only [PS, ProbDist.map]
            exact Finset.single_le_sum (fun x' _ => by split_ifs <;> [exact PX.nonneg x'; exact le_rfl])
              (Finset.mem_univ x) |> le_trans (by simp)
          linarith [PX.nonneg x]
        rw [hPX0, zero_mul]
      · simp only [hPS0, ↓reduceIte]; field_simp [hPS0]
    · simp only [hdx, ↓reduceIte, zero_mul, zero_div, ite_self]
  have href := source_refinement_exact P_ref d hmarkov_ref
  rw [hP_eq_ref, href.1, ← hPS_map]
  have hcond_eq : condEntropy (P_ref.map (fun t => (t.1, d t.1))) = HXgS := by
    have hm : P_ref.map (fun t => (t.1, d t.1)) = PX.map (fun x => (x, d x)) := by
      have : P_ref.fst = PX := jointOfChannel_fst PX _
      rw [← this, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm]
  rw [hcond_eq]
  -- Now it suffices to prove: kSourceRegion P_S = convexHull ℝ V!
  suffices hS_eq : kSourceRegion P_S = convexHull ℝ V by
    rw [hS_eq]
    have he0 : (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) = fun i => Fin.cases 1 (fun _ => 0) i := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    ext u; simp only [Set.mem_setOf_eq, Set.mem_Icc, he0]
    constructor
    · rintro ⟨v, hv, t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨v, hv, t, ht0, ht1, rfl⟩
    · rintro ⟨v, hv, t, ht0, ht1, rfl⟩; exact ⟨v, hv, t, ⟨ht0, ht1⟩, rfl⟩
  -- (⊆) Show every kSourceTuple P_S n K f ∈ convexHull ℝ V, and convexHull ℝ V is compact (hence closed)!
  have hV_fin : V.Finite := by
    dsimp only [V]; exact Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))))
  have hconv_closed : IsClosed (convexHull ℝ V) := (hV_fin.isCompact_convexHull ℝ).isClosed
  have hsub : kSourceRegion P_S ⊆ convexHull ℝ V := by
    refine closure_minimal ?_ hconv_closed
    rintro v ⟨n, K, f, hn, hK, rfl⟩
    by_cases hHS : HS = 0
    · -- Trivial case HS = 0: every tuple equals commonStatVertex 0 q 0 ∈ V!
      have hv_eq : kSourceTuple P_S n K f = commonStatVertex HS q 0 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp only [kSourceTuple, commonStatVertex, Fin.cases_zero, hHS, mul_zero]
          apply le_antisymm _ (div_nonneg (condEntropy_nonneg _) hn_pos.le)
          have hle := condEntropy_le_shannonEntropy ((prodDist P_S n).map (fun z => (fun i => (z i).1, f (fun i => (z i).1))))
          have hfst : ((prodDist P_S n).map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))).fst = prodDist PS n := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, ← hPS_fst, fst_eq_map, ← prodDist_map P_S Prod.fst n]; rfl
          rw [hfst, shannonEntropy_prodDist] at hle
          have : shannonEntropy PS = 0 := hHS
          rw [this, mul_zero] at hle; exact div_nonpos_of_nonpos_of_nonneg hle hn_pos.le
        · -- coord j.succ = H(Y_j^n | F) / n = H(Y_j) - I(F; Y_j^n) / n = h₂(q j) since HS = 0!
          have hHY : sourceHY P_S j = binaryEntropy (q j) := by
            unfold sourceHY
            have hm : P_S.map (fun t => t.2 j) = pushforward PS (erasureChannelGen (q j) (hq0 j) (hq1 j)) := by
              rw [← jointOfChannel_snd PS (erasureChannelGen (q j) (hq0 j) (hq1 j)), snd_eq_map, ← hPS_marg j, InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hm, shannonEntropy_pushforward_erasure]
            have hHS' : shannonEntropy PS = 0 := hHS
            rw [hHS', mul_zero, add_zero]
          have hHYX : sourceHYGivenX P_S j = binaryEntropy (q j) := by
            unfold sourceHYGivenX
            have hm : P_S.map (fun t => (t.2 j, t.1)) = (jointOfChannel PS (erasureChannelGen (q j) (hq0 j) (hq1 j))).map Prod.swap := by
              rw [← hPS_marg j, InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hm, condEntropy_erasure_given_X]
          have hb := kSourceRegion_universal_bounds P_S (subset_closure ⟨n, K, f, hn, hK, rfl⟩)
          have h1 := (hb.2.1 j).1; have h2 := (hb.2.1 j).2
          rw [hHYX] at h1; rw [hHY] at h2
          simp only [commonStatVertex, Fin.cases_succ, hHS, zero_mul, add_zero]
          exact le_antisymm h2 h1
      rw [hv_eq]; exact subset_convexHull ℝ V (by simp [V])
    · have hHS_pos : 0 < HS := lt_of_le_of_ne (InfoTheory.Bridge.shannonEntropy_nonneg PS) (Ne.symm hHS)
      -- Define g(t) := t - erasureProfile PS n K f t / HS!
      let g : ℝ → ℝ := fun t => t - erasureProfile PS n K f t / HS
      obtain ⟨hG0, hG1, hGderiv, hGconv⟩ := erasureProfile_properties PS hn f
      have hg0 : g 0 = 0 := by dsimp only [g]; rw [hG0, zero_div, sub_zero]
      have hG_mvt : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 →
          0 ≤ (erasureProfile PS n K f y - erasureProfile PS n K f x) / (y - x) ∧
          (erasureProfile PS n K f y - erasureProfile PS n K f x) / (y - x) ≤ HS := fun x y hx hxy hy => by
        let G' : ℝ → ℝ := fun t => if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hGderiv t ht).choose else 0
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (erasureProfile PS n K f) G' hxy
          (fun t ht => (hGderiv t ⟨le_trans hx ht.1, le_trans ht.2 hy⟩).choose_spec.1.continuousAt.continuousWithinAt)
          (fun t ht => by
            have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hx ht.1.le, le_trans ht.2.le hy⟩
            simpa only [G', dif_pos ht01] using (hGderiv t ht01).choose_spec.1)
        have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hx hc.1.le, le_trans hc.2.le hy⟩
        rw [← hceq]; simp only [G', dif_pos hc01]
        exact ⟨(hGderiv c hc01).choose_spec.2.1, (hGderiv c hc01).choose_spec.2.2⟩
      have hslope : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 →
          0 ≤ (g y - g x) / (y - x) ∧ (g y - g x) / (y - x) ≤ 1 := fun x y hx hxy hy => by
        have h1 := hG_mvt x y hx hxy hy
        have hrew : (g y - g x) / (y - x) = 1 - ((erasureProfile PS n K f y - erasureProfile PS n K f x) / (y - x)) / HS := by
          dsimp only [g]; field_simp [(sub_pos.mpr hxy).ne', hHS_pos.ne']; ring
        rw [hrew]
        exact ⟨by rw [sub_nonneg, div_le_one hHS_pos]; exact h1.2,
          by linarith [div_nonneg h1.1 hHS_pos.le]⟩
      have hanti : ∀ x y z : ℝ, 0 ≤ x → x < y → y < z → z ≤ 1 →
          (g z - g y) / (z - y) ≤ (g y - g x) / (y - x) := fun x y z hx hxy hyz hz => by
        have hG_mono : (erasureProfile PS n K f y - erasureProfile PS n K f x) / (y - x) ≤
            (erasureProfile PS n K f z - erasureProfile PS n K f y) / (z - y) := by
          have ha : (erasureProfile PS n K f y - erasureProfile PS n K f x) / (y - x) ≤
              (erasureProfile PS n K f z - erasureProfile PS n K f x) / (z - x) :=
            hGconv.secant_mono ⟨hx, le_trans hxy.le (le_trans hyz.le hz)⟩
              ⟨le_trans hx hxy.le, le_trans hyz.le hz⟩ ⟨le_trans hx (le_trans hxy.le hyz.le), hz⟩
              hxy.ne' (lt_trans hxy hyz).ne' hyz.le
          have hb : (erasureProfile PS n K f z - erasureProfile PS n K f x) / (z - x) ≤
              (erasureProfile PS n K f z - erasureProfile PS n K f y) / (z - y) := by
            have := hGconv.secant_mono ⟨le_trans hx (le_trans hxy.le hyz.le), hz⟩
              ⟨hx, le_trans hxy.le (le_trans hyz.le hz)⟩ ⟨le_trans hx hxy.le, le_trans hyz.le hz⟩
              (lt_trans hxy hyz).ne hyz.ne hxy.le
            have e1 : (erasureProfile PS n K f x - erasureProfile PS n K f z) / (x - z) =
                (erasureProfile PS n K f z - erasureProfile PS n K f x) / (z - x) := by
              rw [← neg_sub (erasureProfile PS n K f z), ← neg_sub z x, neg_div_neg_eq]
            have e2 : (erasureProfile PS n K f y - erasureProfile PS n K f z) / (y - z) =
                (erasureProfile PS n K f z - erasureProfile PS n K f y) / (z - y) := by
              rw [← neg_sub (erasureProfile PS n K f z), ← neg_sub z y, neg_div_neg_eq]
            linarith
          exact le_trans ha hb
        have r1 : (g y - g x) / (y - x) = 1 - ((erasureProfile PS n K f y - erasureProfile PS n K f x) / (y - x)) / HS := by
          dsimp only [g]; field_simp [(sub_pos.mpr hxy).ne', hHS_pos.ne']; ring
        have r2 : (g z - g y) / (z - y) = 1 - ((erasureProfile PS n K f z - erasureProfile PS n K f y) / (z - y)) / HS := by
          dsimp only [g]; field_simp [(sub_pos.mpr hyz).ne', hHS_pos.ne']; ring
        rw [r1, r2]; linarith [div_le_div_of_nonneg_right hG_mono hHS_pos.le]
      obtain ⟨w, r, hw_nn, hw_sum, hr_mem, hg1_eq, hgj_eq⟩ :=
        concave_unit_slope_convex_comb q (fun j => ⟨hq0 j, hq1 j⟩) g hg0 hslope hanti
      -- Express kSourceTuple P_S n K f = ∑ k : Fin 5, w k • commonStatVertex HS q (r k)!
      have htup_eq : kSourceTuple P_S n K f = ∑ k : Fin 5, w k • commonStatVertex HS q (r k) := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · -- coord 0: H(S^n | F) / n = HS * g 1 = ∑ k, w k * (r k * HS)
          simp only [kSourceTuple, Fin.cases_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, commonStatVertex]
          have hm : (prodDist P_S n).map (fun z => (fun i => (z i).1, f (fun i => (z i).1))) =
              (prodDist PS n).map (fun s => (s, f s)) := by
            have h1 : (prodDist P_S n).map (fun z i => (z i).1) = prodDist PS n := by
              rw [← hPS_fst, fst_eq_map, prodDist_map P_S Prod.fst n]
            rw [← h1, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hm]
          have h0 : condEntropy ((prodDist PS n).map (fun s => (s, f s))) / (n : ℝ) = HS * g 1 := by
            dsimp only [g]; rw [hG1]; field_simp [hHS_pos.ne']; ring
          rw [h0, hg1_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        · -- coord j.succ: H(Y_j^n | F) / n = h₂(q j) + HS * g (q j)
          simp only [kSourceTuple, Fin.cases_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, commonStatVertex]
          have hmi := erasureProfile_eq_mutualInfo PS hn f (q j) (hq0 j) (hq1 j)
          have hpair : (prodDist P_S n).map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1))) =
              ((prodDist (jointOfChannel PS (erasureChannelGen (q j) (hq0 j) (hq1 j))) n).map
                (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap := by
            rw [InfoTheory.Bridge.map_comp_eq]
            have h1 : (prodDist P_S n).map (fun z i => ((z i).1, (z i).2 j)) =
                prodDist (jointOfChannel PS (erasureChannelGen (q j) (hq0 j) (hq1 j))) n := by
              rw [← hPS_marg j, prodDist_map P_S (fun t => (t.1, t.2 j)) n]
            rw [← h1, InfoTheory.Bridge.map_comp_eq]; rfl
          have hHY : shannonEntropy (((prodDist (jointOfChannel PS (erasureChannelGen (q j) (hq0 j) (hq1 j))) n).map
              (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap).fst =
              (n : ℝ) * (binaryEntropy (q j) + q j * HS) := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
            have h1 : (prodDist (jointOfChannel PS (erasureChannelGen (q j) (hq0 j) (hq1 j))) n).map (fun z i => (z i).2) =
                prodDist (pushforward PS (erasureChannelGen (q j) (hq0 j) (hq1 j))) n := by
              rw [← jointOfChannel_snd PS (erasureChannelGen (q j) (hq0 j) (hq1 j)), snd_eq_map,
                prodDist_map _ Prod.snd n]
            change shannonEntropy ((prodDist (jointOfChannel PS (erasureChannelGen (q j) (hq0 j) (hq1 j))) n).map (fun z i => (z i).2)) = _
            rw [h1, shannonEntropy_prodDist, shannonEntropy_pushforward_erasure]
          rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond', hHY] at hmi
          have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
          have hcoord : condEntropy ((prodDist P_S n).map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1)))) / (n : ℝ) =
              binaryEntropy (q j) + HS * g (q j) := by
            rw [hpair]; dsimp only [g]
            have hdiv : ((n : ℝ) * (binaryEntropy (q j) + q j * HS) -
                condEntropy (((prodDist (jointOfChannel PS (erasureChannelGen (q j) (hq0 j) (hq1 j))) n).map
                  (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap)) / (n : ℝ) =
                binaryEntropy (q j) + q j * HS -
                condEntropy (((prodDist (jointOfChannel PS (erasureChannelGen (q j) (hq0 j) (hq1 j))) n).map
                  (fun z => (f (fun i => (z i).1), fun i => (z i).2))).map Prod.swap) / (n : ℝ) := by
              field_simp [hn_ne]
            rw [hdiv] at hmi; field_simp [hHS_pos.ne'] at hmi ⊢; linarith
          rw [hcoord, hgj_eq j]
          calc binaryEntropy (q j) + HS * ∑ k : Fin 5, w k * min (q j) (r k)
              = (∑ k : Fin 5, w k) * binaryEntropy (q j) + HS * ∑ k : Fin 5, w k * min (q j) (r k) := by rw [hw_sum, one_mul]
            _ = ∑ k : Fin 5, w k * (binaryEntropy (q j) + HS * min (q j) (r k)) := by
                rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => by ring
      rw [htup_eq]
      refine (convex_convexHull ℝ V).sum_mem (fun k _ => hw_nn k) hw_sum fun k _ => ?_
      refine subset_convexHull ℝ V ?_
      rcases hr_mem k with h | h | h | h | h <;> rw [h] <;> simp [V]
  -- (⊇) Each of the 5 vertices is attained in kSourceRegion P_S via binningClamp on the F = const point!
  have hsup : convexHull ℝ V ⊆ kSourceRegion P_S := by
    refine convexHull_min ?_ (kSourceRegion_convex P_S)
    have hconst_mem : Fin.cases HS (fun j => binaryEntropy (q j) + q j * HS) ∈ kSourceRegion P_S := by
      -- Constant encoder f = 0 at n = 1, K = 1
      refine subset_closure ⟨1, 1, fun _ => 0, le_rfl, le_rfl, ?_⟩
      ext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp only [kSourceTuple, Fin.cases_zero, Nat.cast_one, div_one]
        have h1 : condEntropy ((prodDist P_S 1).map (fun z => (fun i => (z i).1, (0 : Fin 1)))) = sourceHX P_S := by
          let e1 : Fin 1 ≃ Unit := { toFun := fun _ => (), invFun := fun _ => 0, left_inv := fun x => Subsingleton.elim _ _, right_inv := fun _ => rfl }
          have hc := condEntropy_unit ((prodDist P_S 1).map (fun z => (fun i => (z i).1, ())))
          have h2 := condEntropy_map_prodCongr ((prodDist P_S 1).map (fun z => (fun i => (z i).1, (0 : Fin 1))))
            (Equiv.refl _) e1
          rw [InfoTheory.Bridge.map_comp_eq] at h2; rw [← h2]
          have hm : (prodDist P_S 1).map ((fun ab => ((Equiv.refl (Fin 1 → S)) ab.1, e1 ab.2)) ∘ fun z => (fun i => (z i).1, (0 : Fin 1))) =
              (prodDist P_S 1).map (fun z => (fun i => (z i).1, ())) := rfl
          rw [hm, hc, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
          have hp : (prodDist P_S 1).map (fun z i => (z i).1) = prodDist PS 1 := by
            rw [← hPS_fst, fst_eq_map, ← prodDist_map P_S Prod.fst 1]
          change shannonEntropy ((prodDist P_S 1).map (fun z i => (z i).1)) = _
          rw [hp, shannonEntropy_prodDist, Nat.cast_one, one_mul]; unfold sourceHX; rw [hPS_fst]
        rw [h1]; unfold sourceHX; rw [hPS_fst]
      · simp only [kSourceTuple, Fin.cases_succ, Nat.cast_one, div_one]
        let e1 : Fin 1 ≃ Unit := { toFun := fun _ => (), invFun := fun _ => 0, left_inv := fun x => Subsingleton.elim _ _, right_inv := fun _ => rfl }
        have h2 := condEntropy_map_prodCongr ((prodDist P_S 1).map (fun z => (fun i => (z i).2 j, (0 : Fin 1))))
          (Equiv.refl _) e1
        rw [InfoTheory.Bridge.map_comp_eq] at h2; rw [← h2]
        have hm : (prodDist P_S 1).map ((fun ab => ((Equiv.refl (Fin 1 → Option S)) ab.1, e1 ab.2)) ∘ fun z => (fun i => (z i).2 j, (0 : Fin 1))) =
            (prodDist P_S 1).map (fun z => (fun i => (z i).2 j, ())) := rfl
        rw [hm, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have hp : (prodDist P_S 1).map (fun z i => (z i).2 j) = prodDist (pushforward PS (erasureChannelGen (q j) (hq0 j) (hq1 j))) 1 := by
          have : P_S.map (fun t => t.2 j) = pushforward PS (erasureChannelGen (q j) (hq0 j) (hq1 j)) := by
            rw [← jointOfChannel_snd PS (erasureChannelGen (q j) (hq0 j) (hq1 j)), snd_eq_map, ← hPS_marg j, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [← this, ← prodDist_map P_S (fun t => t.2 j) 1]
        change _ = shannonEntropy ((prodDist P_S 1).map (fun z i => (z i).2 j))
        rw [hp, shannonEntropy_prodDist, Nat.cast_one, one_mul, shannonEntropy_pushforward_erasure]
    have hvert_mem : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → commonStatVertex HS q r ∈ kSourceRegion P_S := fun r hr0 hr1 => by
      have hbc := binningClamp_mem_kSourceRegion P_S hconst_mem (mul_nonneg hr0 (InfoTheory.Bridge.shannonEntropy_nonneg PS))
        (by simp only [Fin.cases_zero]; nlinarith [InfoTheory.Bridge.shannonEntropy_nonneg PS])
      convert hbc using 1
      ext i; refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp only [commonStatVertex, binningClamp, Fin.cases_succ]
        have hHYX : sourceHYGivenX P_S j = binaryEntropy (q j) := by
          unfold sourceHYGivenX
          have hm : P_S.map (fun t => (t.2 j, t.1)) = (jointOfChannel PS (erasureChannelGen (q j) (hq0 j) (hq1 j))).map Prod.swap := by
            rw [← hPS_marg j, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hm, condEntropy_erasure_given_X]
        rw [hHYX, ← add_min, mul_min_of_nonneg _ _ (InfoTheory.Bridge.shannonEntropy_nonneg PS)]
        simp [HS, mul_comm]
    rintro v hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact hvert_mem 0 le_rfl zero_le_one
    · exact hvert_mem (q 0) (hq0 0) (hq1 0)
    · exact hvert_mem (q 1) (hq0 1) (hq1 1)
    · exact hvert_mem (q 2) (hq0 2) (hq1 2)
    · exact hvert_mem 1 zero_le_one le_rfl
  exact Set.Subset.antisymm hsub hsup

end InfoTheory.PaperProofs.FourSourceEntropyBinning
