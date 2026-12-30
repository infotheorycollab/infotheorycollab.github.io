import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectWitnessBase
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardWitness

/-! The first separation witness, including both posterior entropies. -/
namespace InfoTheory.PaperProofs.Dmbc.Examples
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
attribute [local instance 2000] boolFn
noncomputable section

def p₁ := ProbDist.bernoulli (1/8) (by norm_num) (by norm_num)
def binaryPair (z : Bool) :=
  Witness.dsbs (if z then 1/4 else 1/2) (by cases z <;> norm_num) (by cases z <;> norm_num)
def q₁ (z : Bool) := (binaryPair z).map bits
def law₁ : Law Bool := extend p₁ q₁

lemma q₁_marg (i z : Bool) : (q₁ z).map (fun x => x i) = ProbDist.uniform := by
  rw [q₁,map_comp_eq]
  convert Witness.dsbs_marg (if z then 1/4 else 1/2)
    (by cases z <;> norm_num) (by cases z <;> norm_num) i using 1
  cases i <;> rfl

lemma atom₁ (z : Bool) (x : Bool → Bool) :
    law₁.pmf (z,x) = p₁.pmf z * (binaryPair z).pmf (x false,x true) := by
  rw [law₁,extend_pmf,q₁]
  congr 1
  have he : ∀ y : Bool × Bool, bits y = x ↔ y = (x false,x true) := by
    intro y
    rw [← bits_inj.eq_iff (a := y) (b := (x false,x true))]
    have ee : bits (x false,x true) = x := by funext i; cases i <;> rfl
    rw [ee]
  simp [ProbDist.map,he]

lemma positive₁ (w : Bundle Bool (fun _ : Bool => Bool)) : 0 < law₁.pmf w := by
  rcases w with ⟨z,x⟩
  rw [atom₁]
  cases z <;> cases x false <;> cases x true <;>
    norm_num [p₁,binaryPair,ProbDist.bernoulli,Witness.dsbs]

lemma entropy₁ (i : Bool) : Pair.entropy law₁ proj i = 1 := by
  simpa [law₁,log_two] using marg_uniform p₁ q₁ q₁_marg i

lemma info₁ : Pair.J law₁ proj = (1/8)*(1 - binaryEntropy (1/4)) := by
  rw [Pair.J_eq,entropy₁,entropy₁,law₁,hc_full]
  have h (z : Bool) : shannonEntropy (q₁ z) = 1 + binaryEntropy (if z then 1/4 else 1/2) := by
    rw [q₁,Known.Operational.shannonEntropy_map_of_injective _ bits_inj]
    exact Witness.dsbs_entropy _ _ _
  rw [Fintype.sum_bool,h,h]
  simp only [ite_true,Bool.false_eq_true,ite_false,Known.binaryEntropy_half]
  norm_num [p₁,ProbDist.bernoulli]
  ring

def joint₁ (i : Bool) := Pair.joint law₁ Prod.fst (fun w => w.2 i) (fun w => w.2 (!i))

lemma joint₁_pmf (i a z b : Bool) :
    (joint₁ i).pmf ((a,z),b) = p₁.pmf z * (binaryPair z).pmf (a,b) := by
  have h : law₁ = (extend p₁ binaryPair).map (fun w => (w.1,bits w.2)) := by
    have hh := map_extend p₁ binaryPair id (fun _ => bits) q₁ (fun _ => rfl)
    rw [map_id'] at hh
    exact hh.symm
  rw [joint₁,Pair.joint,h,map_comp_eq]
  cases i <;> cases a <;> cases z <;> cases b <;>
    norm_num [ProbDist.map,Fintype.sum_prod_type, bits,binaryPair,Witness.dsbs,p₁,ProbDist.bernoulli]

lemma row₁ (i a z b : Bool) :
    (row (joint₁ i) (a,z)).pmf b =
      if z then (if a = b then 3/4 else 1/4) else 1/2 := by
  cases a <;> cases z <;> cases b <;>
    norm_num [row,ProbDist.fst,joint₁_pmf,binaryPair,Witness.dsbs,p₁,ProbDist.bernoulli]


lemma stat₁ (i : Bool) : Pair.t law₁ proj i = 1/8 := by
  let g (z : Bool) (x : Bool → Bool) := if z then x i else false
  have h : Pair.t law₁ proj i = Hc law₁ (fun x => g x.1 x.2) Prod.fst := by
    apply swapCond _ (fun x y => Iff.rfl)
    rintro ⟨z,x⟩ ⟨z',y⟩ (e : z = z')
    subst z'
    change Pair.posterior (joint₁ i) (x i,z) = Pair.posterior (joint₁ i) (y i,z) ↔ _
    rw [Subtype.ext_iff]
    change row (joint₁ i) (x i,z) = row (joint₁ i) (y i,z) ↔ g z x = g z y
    cases z
    · simp only [g,Bool.false_eq_true,ite_false,iff_true]
      exact Known.Operational.probDist_eq_of_pmf fun b => by rw [row₁,row₁]; simp
    · simp only [g,ite_true]
      constructor
      · intro he
        have ee := congrArg (fun p : ProbDist Bool => p.pmf true) he
        simp only [row₁,ite_true] at ee
        cases hx : x i <;> cases hy : y i <;> norm_num [hx,hy] at ee <;> rfl
      · intro he
        rw [he]
  rw [h,law₁,hc_extend]
  have h₀ : shannonEntropy ((q₁ false).map (g false)) = 0 :=
    Known.Operational.shannonEntropy_map_const _ _
  have h₁ : (q₁ true).map (g true) = ProbDist.uniform := q₁_marg i true
  rw [Fintype.sum_bool,h₀,h₁,Known.shannonEntropy_uniform]
  norm_num [p₁,ProbDist.bernoulli,log_two]

theorem beyond_entropy (hc : 13/32 < 1 - binaryEntropy (1/8))
    (hh : 0 < binaryEntropy (1/8)) :
    (∀ w, 0 < law₁.pmf w) ∧ baseline law₁ = 0 ∧ common law₁ = 1 - binaryEntropy (1/8) ∧
    (∀ i, shannonEntropy (law₁.map (fun x => (x.1,x.2 i))) = 1 + binaryEntropy (1/8) ∧
      1 < shannonEntropy (law₁.map (fun x => (x.1,x.2 i)))) ∧
    (∀ i, Pair.t law₁ proj i = 1/8 ∧ Pair.t law₁ proj i < common law₁) ∧
    region (baseline law₁) (common law₁) (auxSet law₁) =
      Pair.cuts 0 (common law₁) ((1/8)*(1 - binaryEntropy (1/4))) ∧
    sumCap (region (baseline law₁) (common law₁) (auxSet law₁)) =
      1 - binaryEntropy (1/8) + (1/8)*(1 - binaryEntropy (1/4)) := by
  have hB : baseline law₁ = 0 := baseline_zero law₁ (fun i => by simpa [log_two] using entropy₁ i)
  have hC : common law₁ = 1 - binaryEntropy (1/8) := common_bit _ _ _ _
  have ht : 1/8 < common law₁ := by linarith
  refine ⟨positive₁,hB,hC,fun i => ?_,fun i => ⟨stat₁ i,by rw [stat₁]; exact ht⟩,?_,?_⟩
  · have h := congrFun hB i
    simp only [baseline, Fintype.card_bool, Nat.cast_ofNat, log_two, Pi.zero_apply] at h
    have he : shannonEntropy law₁.fst = binaryEntropy (1/8) := by rw [law₁,extend_fst]; exact hb _ _ _
    constructor <;> linarith
  · rw [hB,← info₁]
    exact Pair.full_cuts _ _ _ _ recover (fun _ => le_rfl) (common_nonneg _)
      (by rw [stat₁,stat₁,max_self]; exact ht.le)
  · have hs := Pair.saturation law₁ proj (baseline law₁) (common law₁) recover
      (baseline_nonneg _) (common_nonneg _) (by rw [Pair.best,stat₁,stat₁,min_self]; exact ht.le)
    rw [hs,info₁,hB,hC]
    simp

end
end InfoTheory.PaperProofs.Dmbc.Examples
