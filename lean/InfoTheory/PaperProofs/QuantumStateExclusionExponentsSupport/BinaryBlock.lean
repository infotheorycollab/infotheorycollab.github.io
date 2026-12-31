module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Block

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {B : Op J} {n : ℕ} {s R C : ℝ}

def sandwichProfile (A B : Op J) (s : ℝ) : ℝ :=
  let W := B ^ ((1-s)/(2*s));
  -log (((W * A * W) ^ s).trace.re)

def binaryTilt (s : ℝ) (i : Bool) := if i then s else 1-s

def fixedRates (A B : Op J) (s : ℝ) :=
  {R : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ (Y : Type) (i : Fintype Y), letI := i;
    ∃ M ∈ fullPOVM Y (Fin n → J),
    blockCoeff (pair A B) n (binaryTilt s) M ≤ exp (-n*R)}

theorem fixed_swap (A B : Op J) (s : ℝ) : fixedRates A B s ⊆ fixedRates B A (1-s) := by
  rintro R ⟨n,hn,Y,i,M,hM,he⟩
  let := i
  refine ⟨n,hn,Y,i,M,hM,le_trans (le_of_eq ?_) he⟩
  refine sum_congr rfl fun y _ => ?_
  simp only [overlapCoeff,Bool.forall_bool,average,Fintype.sum_bool,binaryTilt,pair,
    Function.comp_apply,ite_true,ite_false,Bool.false_eq_true,sub_sub_cancel]
  simp only [and_comm,add_comm]

theorem block_to_fixed (h : R ∈ regularizedRates (pair A B)) :
    ∃ s ∈ Set.Icc (1/2:ℝ) 1, R ∈ fixedRates A B s ∨ R ∈ fixedRates B A s := by
  obtain ⟨n,hn,Y,i,M,hM,r,hr,hb⟩ := h
  let := i
  have hh := hr.2
  rw [Fintype.sum_bool] at hh
  have he : r = binaryTilt (r true) := by
    funext x
    cases x
    · change r false = 1-r true; linarith
    · rfl
  have hk : R ∈ fixedRates A B (r true) := ⟨n,hn,Y,i,M,hM,by rwa [he] at hb⟩
  rcases le_total (1/2:ℝ) (r true) with h|h
  · exact ⟨_,⟨h,by linarith [hr.1 false]⟩,Or.inl hk⟩
  exact ⟨_,⟨by linarith,by linarith [hr.1 true]⟩,Or.inr (fixed_swap A B _ hk)⟩

theorem fixed_to_block (hs : s ∈ Set.Icc (1/2:ℝ) 1) (h : R ∈ fixedRates A B s) :
    R ∈ regularizedRates (pair A B) := by
  obtain ⟨n,hn,Y,i,M,hM,hb⟩ := h
  let := i
  refine ⟨n,hn,Y,i,M,hM,binaryTilt s,⟨?_,?_⟩,hb⟩
  · intro x; cases x <;> simp [binaryTilt] <;> linarith [hs.1,hs.2]
  · simp [binaryTilt]

theorem fixed_back (hs : s ∈ Set.Icc (1/2:ℝ) 1) (h : R ∈ fixedRates B A s) :
    R ∈ regularizedRates (pair A B) := by
  obtain ⟨n,hn,Y,i,M,hM,hb⟩ := fixed_swap _ _ _ h
  let := i
  refine ⟨n,hn,Y,i,M,hM,binaryTilt (1-s),⟨?_,?_⟩,hb⟩
  · intro x; cases x <;> simp [binaryTilt] <;> linarith [hs.1,hs.2]
  · simp [binaryTilt]

/-- The two fixed-order suprema use the published regularized measured
Rényi identity. Strict comparison at fixed order is the separate
published equality criterion. The remaining step is a compact maximum
after exchanging the two optimizations. -/
theorem binary_regularization
    (hAB : ∀ s ∈ Set.Icc (1/2:ℝ) 1, IsLUB (fixedRates A B s) (sandwichProfile A B s))
    (hBA : ∀ s ∈ Set.Icc (1/2:ℝ) 1, IsLUB (fixedRates B A s) (sandwichProfile B A s))
    (hc : ContinuousOn (fun s => max (sandwichProfile A B s) (sandwichProfile B A s))
      (Set.Icc (1/2:ℝ) 1))
    (h : ∀ s ∈ Set.Icc (1/2:ℝ) 1, sandwichProfile A B s < C ∧ sandwichProfile B A s < C) :
    ∃ E, IsLUB (regularizedRates (pair A B)) E ∧ E < C ∧
      IsGreatest ((fun s => max (sandwichProfile A B s) (sandwichProfile B A s)) ''
        Set.Icc (1/2:ℝ) 1) E := by
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (1/2:ℝ) ≤ 1 by norm_num)) hc
  refine ⟨_,⟨?_,?_⟩,max_lt (h t ht).1 (h t ht).2,⟨⟨t,ht,rfl⟩,?_⟩⟩
  · intro r hr
    obtain ⟨u,hu,he⟩ := block_to_fixed hr
    apply le_trans _ (hm hu)
    rcases he with he|he
    · exact ((hAB u hu).1 he).trans (le_max_left _ _)
    · exact ((hBA u hu).1 he).trans (le_max_right _ _)
  · intro r hr
    exact max_le ((hAB t ht).2 (fun _ hu => hr (fixed_to_block ht hu)))
      ((hBA t ht).2 (fun _ hu => hr (fixed_back ht hu)))
  · rintro _ ⟨u,hu,rfl⟩
    exact hm hu

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
