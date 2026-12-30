import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectWitnessOne

/-! The third separation witness: a common fair bit plus a doubly symmetric pair. -/
namespace InfoTheory.PaperProofs.Dmbc.Examples
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
attribute [local instance 2000] boolFn
noncomputable section

def p₃ := ProbDist.bernoulli (1/4) (by norm_num) (by norm_num)

def duplicate (x : Bool × Bool × Bool) (i : Bool) := (x.1,bits x.2 i)

lemma duplicate_inj : Function.Injective duplicate := by
  intro a b h
  have hx := congrArg Prod.fst (congrFun h false)
  have hy (i : Bool) := congrArg Prod.snd (congrFun h i)
  exact Prod.ext hx (bits_inj (funext hy))

def q₃ := ((ProbDist.uniform (α := Bool)).prod (binaryPair true)).map duplicate
def law₃ : Law (Bool × Bool) := extend p₃ (fun _ => q₃)
def sharedBit (x : Bundle Bool (fun _ : Bool => Bool × Bool)) := (x.2 false).1

lemma q₃_entropy : shannonEntropy q₃ = 2 + binaryEntropy (1/4) := by
  rw [q₃, Known.Operational.shannonEntropy_map_of_injective _ duplicate_inj, shannonEntropy_prod,
      Known.shannonEntropy_uniform,binaryPair,Witness.dsbs_entropy]
  simp [log_two]
  ring

lemma q₃_marg (i : Bool) : q₃.map (fun x => x i) = ProbDist.uniform := by
  rw [q₃,map_comp_eq]
  apply Known.Operational.probDist_eq_of_pmf
  rintro ⟨a,b⟩
  cases i <;> cases a <;> cases b <;>
    norm_num [ProbDist.map, Fintype.sum_prod_type, ProbDist.prod, ProbDist.uniform,
      duplicate, bits, binaryPair, Witness.dsbs]

lemma entropy₃ (i : Bool) : Pair.entropy law₃ proj i = 2 := by
  have h : log2 4 = 2 := by
    have e := log2_mul_pos (show (0:ℝ) < 2 by norm_num) (show (0:ℝ) < 2 by norm_num)
    norm_num [log_two] at e
    exact e
  simpa [h,law₃] using marg_uniform p₃ (fun _ => q₃) (fun i _ => q₃_marg i) i

lemma info₃ : Pair.J law₃ proj = 2 - binaryEntropy (1/4) := by
  rw [Pair.J_eq,entropy₃,entropy₃,law₃,hc_full]
  simp_rw [q₃_entropy, ← sum_mul, p₃.sum_one]
  ring

lemma commonPart₃ : Pair.CommonPart law₃ proj sharedBit := by
  intro i
  refine ⟨fun x _ => x.1,?_⟩
  rintro ⟨z,x⟩ hx
  by_contra h
  apply hx
  rw [law₃, extend_pmf,q₃]
  apply mul_eq_zero_of_right
  simp only [ProbDist.map]
  apply sum_eq_zero
  intro y _
  split
  next e =>
    subst x
    exact (h rfl).elim
  next => rfl

lemma shared_entropy : Pair.κ law₃ sharedBit = 1 := by
  have h : q₃.map (fun x => (x false).1) = (ProbDist.uniform : ProbDist Bool) := by
    rw [q₃,map_comp_eq]
    change ((ProbDist.uniform (α := Bool)).prod (binaryPair true)).map Prod.fst = _
    rw [Known.Operational.map_fst_eq_fst]
    exact extend_fst _ (fun _ => binaryPair true)
  have e := hc_extend p₃ (fun _ => q₃) (fun _ x => (x false).1)
  simp_rw [h,Known.shannonEntropy_uniform,← sum_mul,p₃.sum_one,one_mul] at e
  change Hc (extend p₃ (fun _ => q₃)) (fun a => (a.2 false).1) Prod.fst = 1
  simpa [log_two] using e

theorem rectangle_witness (hc : 0 < 1 - binaryEntropy (1/4))
    (hh : 0 < binaryEntropy (1/4)) :
    baseline law₃ = 0 ∧ common law₃ = 1 - binaryEntropy (1/4) ∧
    Pair.CommonPart law₃ proj sharedBit ∧ Pair.κ law₃ sharedBit = 1 ∧
    common law₃ < Pair.κ law₃ sharedBit ∧ Pair.κ law₃ sharedBit < Pair.J law₃ proj ∧
    region (baseline law₃) (common law₃) (auxSet law₃) =
      {R | (∀ i, 0 ≤ R i) ∧ ∀ i, R i ≤ common law₃} ∧
    sumCap (region (baseline law₃) (common law₃) (auxSet law₃)) = 2 * common law₃ ∧
    2 * common law₃ = common law₃ + Pair.J law₃ proj - 1 := by
  have hB : baseline law₃ = 0 := baseline_zero law₃ (fun i => by
    rw [entropy₃]
    have e := log2_mul_pos (show (0:ℝ) < 2 by norm_num) (show (0:ℝ) < 2 by norm_num)
    norm_num [log_two] at e ⊢
    exact e.symm)
  have hC : common law₃ = 1 - binaryEntropy (1/4) := common_bit _ _ _ _
  have ht : common law₃ < Pair.κ law₃ sharedBit := by rw [shared_entropy,hC]; linarith
  refine ⟨hB,hC,commonPart₃,shared_entropy,ht,?_,?_,?_,?_⟩
  · rw [shared_entropy,info₃]
    linarith
  · have h := Pair.rectangle law₃ proj (baseline law₃) (common law₃) sharedBit
      recover commonPart₃ (common_nonneg _) ht.le
    rw [h,hB]
    simp [Pair.rect]
  · rw [Pair.rect_sum law₃ proj (baseline law₃) (common law₃) sharedBit recover
      commonPart₃ (baseline_nonneg _) (common_nonneg _) ht.le,hB]
    simp
  · rw [hC,info₃]
    ring

end
end InfoTheory.PaperProofs.Dmbc.Examples
