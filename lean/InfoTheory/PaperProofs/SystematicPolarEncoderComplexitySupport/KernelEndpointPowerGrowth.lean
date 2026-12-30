import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelBranchConcentration
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn

/-! Endpoint amplification on arbitrary finite kernel paths, including at zero. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem kernelBranchCount_eq_list_count {l n : ℕ} (b : Fin l) (w : Fin n → Fin l) :
    kernelBranchCount b w = (List.ofFn w).count b := by
  induction n with
  | zero => simp [kernelBranchCount]
  | succ n ih =>
    obtain ⟨⟨c, u⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Fin l)).surjective w
    change kernelBranchCount b (Fin.cons c u) = (List.ofFn (Fin.cons c u)).count b
    rw [kernelBranchCount_cons, List.ofFn_cons, ih]
    by_cases h : c = b <;> simp [h, Nat.add_comm]

/-- Evaluate the scalar synthetic recursion along a finite kernel word. -/
noncomputable def kernelScalarPath {l n : ℕ} (T : Fin l → ℝ → ℝ) (z : ℝ) (w : Fin n → Fin l) : ℝ :=
  (List.ofFn w).foldl (fun x i => T i x) z

theorem kernelScalarPath_list_unit {l : ℕ} (T : Fin l → ℝ → ℝ)
    (hT : ∀ i z, z ∈ Set.Icc (0 : ℝ) 1 → T i z ∈ Set.Icc (0 : ℝ) 1)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (w : List (Fin l)) :
    w.foldl (fun x i => T i x) z ∈ Set.Icc (0 : ℝ) 1 := by
  induction w generalizing z with
  | nil => exact hz
  | cons i w ih => exact ih (hT i z hz)

/-- Repeated linear endpoint losses contribute at most a power of K. -/
theorem kernelScalarPath_linear_growth {l n : ℕ} (T : Fin l → ℝ → ℝ) {K z : ℝ}
    (hK : 0 ≤ K) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hT : ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 → T i x ∈ Set.Icc (0 : ℝ) 1)
    (hLoss : ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 → T i x ≤ K * x) (w : Fin n → Fin l) :
    kernelScalarPath T z w ≤ K ^ n * z := by
  have hGrow (v : List (Fin l)) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      v.foldl (fun y i => T i y) x ≤ K ^ v.length * x := by
    induction v generalizing x with
    | nil => simp
    | cons i v ih =>
      rw [List.foldl_cons, List.length_cons, pow_succ]
      exact (ih (T i x) (hT i x hx)).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hLoss i x hx) (pow_nonneg hK _))
  simpa only [kernelScalarPath, List.length_ofFn] using hGrow (List.ofFn w) z hz

/-- At each favorable branch the scaled endpoint squares. All other branches
    lose at most one factor K, which can be charged to the initial endpoint. -/
theorem kernelScalarPath_scaled_growth {l n : ℕ} (T : Fin l → ℝ → ℝ) (b : Fin l)
    {A K z : ℝ} (hA : 0 ≤ A) (hK : 1 ≤ K) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hT : ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 → T i x ∈ Set.Icc (0 : ℝ) 1)
    (hFavor : ∀ x ∈ Set.Icc (0 : ℝ) 1, A * T b x ≤ (A * x) ^ 2)
    (hLoss : ∀ i x, x ∈ Set.Icc (0 : ℝ) 1 → T i x ≤ K * x) (w : Fin n → Fin l) :
    A * kernelScalarPath T z w ≤ (K ^ n * (A * z)) ^ (2 ^ kernelBranchCount b w : ℕ) := by
  have hK₀ := zero_le_one.trans hK
  have hGrow (v : List (Fin l)) : A * v.foldl (fun x i => T i x) z ≤
      (K ^ v.length * (A * z)) ^ (2 ^ v.count b : ℕ) := by
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v i ih =>
      let x := v.foldl (fun x i => T i x) z
      let B := K ^ v.length * (A * z)
      let q := (2 : ℕ) ^ v.count b
      have hx : x ∈ Set.Icc (0 : ℝ) 1 := kernelScalarPath_list_unit T hT hz v
      have hB : 0 ≤ B := mul_nonneg (pow_nonneg hK₀ _) (mul_nonneg hA hz.1)
      have hBase : K ^ (v.length + 1) * (A * z) = K * B := by
        rw [pow_succ]
        dsimp [B]
        ring
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, hBase]
      change A * T i x ≤ _
      by_cases hi : i = b
      · subst i
        rw [List.count_append, List.count_singleton_self, pow_succ]
        calc
          _ ≤ (A * x) ^ 2 := hFavor x hx
          _ ≤ (B ^ q) ^ 2 := pow_le_pow_left₀ (mul_nonneg hA hx.1) ih _
          _ = B ^ (q * 2) := (pow_mul B q 2).symm
          _ ≤ (K * B) ^ (q * 2) :=
            pow_le_pow_left₀ hB (le_mul_of_one_le_left hB hK) _
      · rw [List.count_append, List.count_cons_of_ne hi, List.count_nil, add_zero]
        have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by dsimp [q]; positivity)
        have hKpow : K ≤ K ^ q := by simpa using pow_le_pow_right₀ hK hq
        calc
          _ ≤ A * (K * x) := mul_le_mul_of_nonneg_left (hLoss i x hx) hA
          _ = K * (A * x) := by ring
          _ ≤ K * B ^ q := mul_le_mul_of_nonneg_left ih hK₀
          _ ≤ K ^ q * B ^ q := mul_le_mul_of_nonneg_right hKpow (pow_nonneg hB _)
          _ = _ := (mul_pow K B q).symm
  simpa only [kernelScalarPath, kernelBranchCount_eq_list_count, List.length_ofFn] using hGrow (List.ofFn w)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
