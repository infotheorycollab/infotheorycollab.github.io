import InfoTheory.Known.Entropy
import InfoTheory.Known.Operational

/-! Entropy cost of revealing one more input symbol on a fixed BEC mask.
The mask is known. Padding the unobserved coordinates with false does not
alter conditional entropy for this fixed mask. Entropies are in nats. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known InfoTheory.Known.Operational
noncomputable section

def deficit (u : ℝ) := Real.log 2 - Real.binEntropy ((1-u)/2)

def meanSign (P : ProbDist Bool) := 1 - 2*P.pmf true

theorem bool_deficit (P : ProbDist Bool) :
    deficit (meanSign P) = Real.log 2 - Real.log 2 * shannonEntropy P ∧
    (meanSign P)^2/2 ≤ deficit (meanSign P) ∧ deficit (meanSign P) ≤ 1 := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := P.nonneg true
  have hu := pmf_le_one P true
  have he : P = ProbDist.bernoulli (P.pmf true) hp hu := by
    have hs := P.sum_one
    simp only [Fintype.sum_bool] at hs
    apply probDist_eq_of_pmf
    intro b
    cases b <;> simp [ProbDist.bernoulli] <;> linarith
  have hH : shannonEntropy P = Real.binEntropy (P.pmf true)/Real.log 2 :=
    (congrArg shannonEntropy he).trans
      ((shannonEntropy_bernoulli _ hp hu).trans (binaryEntropy_eq_binEntropy hp hu))
  have hD : deficit (meanSign P) = Real.log 2 - Real.log 2 * shannonEntropy P := by
    unfold deficit meanSign
    rw [show (1-(1-2*P.pmf true))/2 = P.pmf true by ring, hH,
      mul_div_cancel₀ _ hL.ne']
  refine ⟨hD, ?_, ?_⟩
  · have hk := pinsker_bool P ProbDist.uniform (absCont_uniform P)
    rw [klDivergence_uniform, Fintype.card_bool, Nat.cast_ofNat,
      show log2 2 = 1 from div_self hL.ne'] at hk
    rw [hD]
    simp only [ProbDist.uniform, Fintype.card_bool, Nat.cast_ofNat] at hk
    unfold meanSign
    linarith only [hk]
  · rw [hD, hH, mul_div_cancel₀ _ hL.ne']
    linarith [Real.binEntropy_nonneg hp hu, Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]

variable {α : Type*} [Fintype α] (P : ProbDist α) (X : ℕ → α → Bool)

def observed (n : ℕ) (M : Finset ℕ) (a : α) (i : Fin n) :=
  if i.val ∈ M then X i.val a else false

def obsH (n : ℕ) (M : Finset ℕ) := Real.log 2 * shannonEntropy (P.map (observed X n M))

theorem obsH_empty (n : ℕ) : obsH P X n ∅ = 0 := by
  have he : observed X n ∅ = fun _ _ => false := by funext a i; simp [observed]
  rw [obsH, he, shannonEntropy_map_const, mul_zero]

/-- hrec reconstructs the fresh symbol from the previous observations and
a single auxiliary bit U. -/
theorem obsH_insert {n i : ℕ} (M : Finset ℕ) (U : α → Bool)
    (decode : (Fin n → Bool) → Bool → Bool)
    (hrec : ∀ a, decode (observed X n M a) (U a) = X i a) :
    deficit (meanSign (P.map U)) ≤ Real.log 2 + obsH P X n M - obsH P X n (insert i M) := by
  let joint := fun a => (observed X n M a, U a)
  let read := fun (z : (Fin n → Bool) × Bool) (j : Fin n) =>
    if j.val = i then decode z.1 z.2 else z.1 j
  have he : read ∘ joint = observed X n (insert i M) := by
    funext a j
    by_cases h : j.val = i
    · simp only [Function.comp_apply, read, joint, if_pos h, hrec]
      simp [observed, h]
    · simp [read, joint, observed, h]
  have h := (shannonEntropy_map_le read (P.map joint)).trans (shannonEntropy_subadd _)
  rw [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq, map_comp_eq, map_comp_eq, he] at h
  change shannonEntropy _ ≤ shannonEntropy (P.map (observed X n M)) + shannonEntropy (P.map U) at h
  rw [(bool_deficit _).1]
  unfold obsH
  linarith only [mul_le_mul_of_nonneg_left h (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]

theorem obsH_pair {n i j : ℕ} (hj : j < n) (M : Finset ℕ) (hm : j ∈ M) :
    deficit (meanSign (P.map (fun a => X i a ^^ X j a))) ≤
      Real.log 2 + obsH P X n M - obsH P X n (insert i M) := by
  apply obsH_insert P X M _ (fun y b => b ^^ y ⟨j,hj⟩)
  intro a
  cases h1 : X i a <;> cases h2 : X j a <;> simp [observed, hm, h1, h2]

end
run_cmd do
  for result in #[``bool_deficit, ``obsH_empty, ``obsH_insert, ``obsH_pair] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
