import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTNeumannPaths
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordPath
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Path weights for finite ordered products of the tilted DST factors.
Each level retains its own word, including the empty word. -/

noncomputable section

open Finset Matrix

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem dstPathProduct_nonneg {s : ℕ} (M : PosMarkov s) (i : Fin s)
    (w : List (Fin s)) : 0 ≤ transitionPathProduct M i w := by
  rw [← List.ofFn_get w, ← markovSuffixPMF_real_eq_pathProduct]
  exact ENNReal.toReal_nonneg

/-- The contribution of one word to a specified entry of a tilted inverse. -/
def dstTiltedBlockWeight {s : ℕ} (M : PosMarkov s) (a : ℝ) (i j : Fin s)
    (w : List (Fin s)) : ℝ :=
  if w.getLastD i = j then transitionPathProduct M i w ^ a else 0

theorem dstTiltedBlockWeight_nonneg {s : ℕ} (M : PosMarkov s) (a : ℝ) (i j : Fin s)
    (w : List (Fin s)) : 0 ≤ dstTiltedBlockWeight M a i j w := by
  unfold dstTiltedBlockWeight
  split
  · exact Real.rpow_nonneg (dstPathProduct_nonneg M i w) _
  · exact le_rfl

set_option maxHeartbeats 400000 in
private theorem hasSum_list_of_level_sums {α : Type*} [Fintype α] (W : List α → ℝ)
    (hW : ∀ w, 0 ≤ W w) {A : ℝ}
    (hLevels : HasSum (fun n : ℕ => ∑ w : Fin n → α, W (List.ofFn w)) A) : HasSum W A := by
  let G (u : Σ n, Fin n → α) := W (List.ofFn u.2)
  have hLevel (n : ℕ) : (∑' w : Fin n → α, G ⟨n, w⟩) = ∑ w : Fin n → α, W (List.ofFn w) :=
    tsum_fintype (fun w : Fin n → α => W (List.ofFn w))
  have hSlice (n : ℕ) : Summable (fun w : Fin n → α => G ⟨n, w⟩) :=
    (hasSum_fintype (fun w : Fin n → α => G ⟨n, w⟩)).summable
  have hOuter : HasSum (fun n : ℕ => ∑' w : Fin n → α, G ⟨n, w⟩) A := by
    simpa only [hLevel] using hLevels
  have hG : Summable G := (summable_sigma_of_nonneg (f := G) (fun u => hW (List.ofFn u.2))).2
    ⟨hSlice, hOuter.summable⟩
  have hTotal : (∑' u, G u) = A := (hG.tsum_sigma' hSlice).trans hOuter.tsum_eq
  let e : (Σ n, Fin n → α) ≃ List α := List.equivSigmaTuple.symm
  have hSum : HasSum (W ∘ e) A := by
    change HasSum G A
    rw [← hTotal]
    exact hG.hasSum
  exact e.hasSum_iff.mp hSum

/-- The inverse has a single absolutely convergent sum over all words. -/
theorem dstTiltedBlockWeight_hasSum {s : ℕ} (M : PosMarkov s) {a : ℝ} (ha : 1 < a)
    (i j : Fin s) : HasSum (dstTiltedBlockWeight M a i j)
      (PosMarkov.neumannInv (tiltedEdgeMat M a) i j) :=
  hasSum_list_of_level_sums (dstTiltedBlockWeight M a i j)
    (dstTiltedBlockWeight_nonneg M a i j) (tiltedNeumannInv_paths M ha i j)

/-- A finite sequence of ordered Neumann factors assigns one word to each level. -/
def DSTLevelWords (s : ℕ) : List ℝ → Type
  | [] => Unit
  | _ :: levels => List (Fin s) × DSTLevelWords s levels

/-- The endpoint obtained by following each level word in order. -/
def dstLevelWordsEnd {s : ℕ} : {levels : List ℝ} → Fin s → DSTLevelWords s levels → Fin s
  | [], i, _ => i
  | _ :: _, i, p => dstLevelWordsEnd (p.1.getLastD i) p.2

/-- The product of the tilted probabilities through all levels. -/
def dstLevelWordsWeight {s : ℕ} (M : PosMarkov s) :
    {levels : List ℝ} → Fin s → DSTLevelWords s levels → ℝ
  | [], _, _ => 1
  | a :: _, i, p => transitionPathProduct M i p.1 ^ a *
      dstLevelWordsWeight M (p.1.getLastD i) p.2

/-- The ordered inverse product for a finite list of exponents. -/
def dstLevelInverseProduct {s : ℕ} (M : PosMarkov s) (levels : List ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  (levels.map fun a => PosMarkov.neumannInv (tiltedEdgeMat M a)).prod

/-- Graded word weights are nonnegative for every real exponent sequence. -/
theorem dstLevelWordsWeight_nonneg {s : ℕ} (M : PosMarkov s) :
    ∀ (levels : List ℝ) (i : Fin s) (p : DSTLevelWords s levels), 0 ≤ dstLevelWordsWeight M i p := by
  intro levels
  induction levels with
  | nil => intro i p; exact zero_le_one
  | cons a levels ih =>
    intro i p
    exact mul_nonneg (Real.rpow_nonneg (dstPathProduct_nonneg M i p.1) _) (ih _ p.2)

private theorem nonnegative_path_pair_hasSum {α β : Type*} {f : α → ℝ} {g : β → ℝ} {A B : ℝ}
    (hf : HasSum f A) (hg : HasSum g B) (hf₀ : ∀ w, 0 ≤ f w) (hg₀ : ∀ w, 0 ≤ g w) :
    HasSum (fun p : α × β => f p.1 * g p.2) (A * B) := by
  apply hf.mul hg
  apply (summable_prod_of_nonneg (fun p => mul_nonneg (hf₀ p.1) (hg₀ p.2))).2
  refine ⟨fun w => hg.summable.mul_left (f w), ?_⟩
  simp only [tsum_mul_left, hg.tsum_eq]
  exact hf.summable.mul_right B

/-- Each entry of the finite ordered product is the sum over all tuples
of level words with that endpoint. -/
theorem dstLevelWords_hasSum {s : ℕ} (M : PosMarkov s) (levels : List ℝ)
    (hLevels : ∀ a ∈ levels, 1 < a) (i j : Fin s) :
    HasSum (fun p : DSTLevelWords s levels => if dstLevelWordsEnd i p = j then
      dstLevelWordsWeight M i p else 0) (dstLevelInverseProduct M levels i j) := by
  classical
  induction levels generalizing i with
  | nil =>
    change HasSum (fun _ : Unit => if i = j then (1 : ℝ) else 0) ((1 : Matrix (Fin s) (Fin s) ℝ) i j)
    rw [Matrix.one_apply]
    simpa only [Finset.sum_const, card_univ, Fintype.card_unit, one_nsmul] using
      (hasSum_fintype (fun _ : Unit => if i = j then (1 : ℝ) else 0))
  | cons a levels ih =>
    let F (r : Fin s) (p : List (Fin s) × DSTLevelWords s levels) :=
      dstTiltedBlockWeight M a i r p.1 * (if dstLevelWordsEnd r p.2 = j then
        dstLevelWordsWeight M r p.2 else 0)
    have hF (r : Fin s) : HasSum (F r) (PosMarkov.neumannInv (tiltedEdgeMat M a) i r *
        dstLevelInverseProduct M levels r j) := by
      apply nonnegative_path_pair_hasSum (dstTiltedBlockWeight_hasSum M (hLevels a (by simp)) i r)
        (ih (fun b hb => hLevels b (List.mem_cons_of_mem _ hb)) r)
        (dstTiltedBlockWeight_nonneg M a i r)
      intro p
      split
      · exact dstLevelWordsWeight_nonneg M levels r p
      · exact le_rfl
    have h := hasSum_sum (s := (Finset.univ : Finset (Fin s))) (fun r _ => hF r)
    change HasSum (fun p : List (Fin s) × DSTLevelWords s levels =>
      if dstLevelWordsEnd (p.1.getLastD i) p.2 = j then
        transitionPathProduct M i p.1 ^ a * dstLevelWordsWeight M (p.1.getLastD i) p.2 else 0) _
    rw [dstLevelInverseProduct, List.map_cons, List.prod_cons, Matrix.mul_apply]
    apply h.congr_fun
    intro p
    rw [Finset.sum_eq_single (p.1.getLastD i)]
    · simp only [F, dstTiltedBlockWeight, ite_true, mul_ite, mul_zero]
    · intro r _ hr
      simp only [F, dstTiltedBlockWeight, ite_eq_right (Ne.symm hr), zero_mul]
    · simp

end InfoTheory.PaperProofs.MarkovLz78Oscillations
