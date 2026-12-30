import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PhaseInformation
import Mathlib.Analysis.Convex.StdSimplex

/-! Attainment of the constrained block information maximum. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known Finset
noncomputable section

variable {B : Type} [Fintype B] {n : ℕ}

def LegalWord (x : Words n) : Prop :=
  ∀ i, i+1 < n → bitAt i x = true → bitAt (i+1) x = false

def LegalLaw (P : ProbDist (Words n)) : Prop :=
  ∀ x, 0 < P.pmf x → LegalWord x

def blockNats (W : DMC Bool B) (P : ProbDist (Words n)) :=
  Real.log 2 * (W.power n).mutualInfo P

def blockValues (W : DMC Bool B) (n : ℕ) : Set ℝ :=
  {r | ∃ P : ProbDist (Words n), LegalLaw P ∧ r = blockNats W P}

def blockMax (W : DMC Bool B) (n : ℕ) := sSup (blockValues W n)

lemma block_attained (W : DMC Bool B) (n : ℕ) :
    ∃ P : ProbDist (Words n), LegalLaw P ∧
      IsGreatest (blockValues W n) (blockNats W P) := by
  classical
  let D := stdSimplex ℝ (Words n) ∩ ⋂ x : Words n, ⋂ _ : ¬LegalWord x,
    {q : Words n → ℝ | q x = 0}
  have hD : IsCompact D := by
    apply (isCompact_stdSimplex ℝ _).inter_right
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const
  have hmem (P : ProbDist (Words n)) (hP : LegalLaw P) : P.pmf ∈ D := by
    refine ⟨⟨P.nonneg,P.sum_one⟩, Set.mem_iInter.mpr fun x =>
      Set.mem_iInter.mpr fun hn => ?_⟩
    exact le_antisymm (le_of_not_gt fun h => hn (hP x h)) (P.nonneg x)
  have hne : D.Nonempty := by
    let z : Words n := fun _ => false
    let P : ProbDist (Words n) :=
      ⟨fun x => if x = z then 1 else 0, fun x => by split <;> norm_num, by simp⟩
    refine ⟨_, hmem P ?_⟩
    intro x hx
    by_cases h : x = z
    · subst x
      intro i hi _
      simp [bitAt,hi,z]
    simp [P,h] at hx
  let V := W.power n
  let obj := fun q : Words n → ℝ =>
    (∑ y, Real.negMulLog (∑ x, q x * V.trans x y)) / Real.log 2 -
      ∑ x, q x * shannonEntropy (dmcRow V x)
  have hc : Continuous obj := by unfold obj; fun_prop
  have he (P : ProbDist (Words n)) : blockNats W P = Real.log 2 * obj P.pmf := by
    unfold blockNats
    rw [channel_info_difference, shannonEntropy_eq_sum_negMulLog]
    rfl
  obtain ⟨q,hq,hm⟩ := hD.exists_isMaxOn hne hc.continuousOn
  let P : ProbDist (Words n) := ⟨q,hq.1.1,hq.1.2⟩
  have hp : LegalLaw P := by
    intro x hx
    by_contra hn
    have hz : q x = 0 := Set.mem_iInter.mp (Set.mem_iInter.mp hq.2 x) hn
    exact hx.ne' hz
  refine ⟨P,hp,⟨P,hp,rfl⟩,?_⟩
  rintro _ ⟨R,hr,rfl⟩
  rw [he,he]
  exact mul_le_mul_of_nonneg_left (hm (hmem R hr))
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

theorem block_maximum (W : DMC Bool B) (n : ℕ) : IsGreatest (blockValues W n) (blockMax W n) := by
  obtain ⟨_,_,h⟩ := block_attained W n
  unfold blockMax
  rw [h.csSup_eq]
  exact h

end
run_cmd do
  for result in #[``block_attained, ``block_maximum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
