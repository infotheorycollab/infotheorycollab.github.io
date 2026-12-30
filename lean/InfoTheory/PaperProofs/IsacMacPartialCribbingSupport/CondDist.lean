import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.EntropyChain
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.ProjectedLaw
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.OneDebit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain Packing
open scoped Classical

namespace CondDist

/-- Conditional distribution of X given Z = z, defaulting to `fallback` when P(Z = z) = 0. -/
def condFiber {Ω α γ : Type} [Fintype Ω] [Fintype α] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Z : Ω → γ) (fallback : ProbDist α) (z : γ) : ProbDist α where
  pmf a :=
    if (P.map Z).pmf z = 0 then fallback.pmf a
    else (∑ ω : Ω, if X ω = a ∧ Z ω = z then P.pmf ω else 0) / (P.map Z).pmf z
  nonneg a := by
    by_cases hz : (P.map Z).pmf z = 0
    · simp [hz, fallback.nonneg a]
    · simp only [hz, ↓reduceIte]
      exact div_nonneg (sum_nonneg fun ω _ => by split <;> [exact P.nonneg ω; exact le_rfl])
        ((P.map Z).nonneg z)
  sum_one := by
    by_cases hz : (P.map Z).pmf z = 0
    · simp [hz, fallback.sum_one]
    · simp only [hz, ↓reduceIte, ← sum_div]
      rw [div_eq_one_iff_eq hz]
      rw [Finset.sum_comm]
      simp only [ProbDist.map]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (X ω)]
      · simp
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ (X ω)) h

theorem condFiber_pmf_eq {Ω α γ : Type} [Fintype Ω] [Fintype α] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Z : Ω → γ) (fallback : ProbDist α) (z : γ) (a : α)
    (hz : (P.map Z).pmf z ≠ 0) :
    (condFiber P X Z fallback z).pmf a =
    (P.map (fun ω => (X ω, Z ω))).pmf (a, z) / (P.map Z).pmf z := by
  simp only [condFiber, hz, ↓reduceIte]
  simp only [ProbDist.map]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => by simp [Prod.mk.injEq]

/-- Conditional entropy H(X | Z) equals the Z-weighted average of H(X | Z = z). -/
theorem condEnt_eq_avg {Ω α γ : Type} [Fintype Ω] [Fintype α] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Z : Ω → γ) (fallback : ProbDist α) :
    condEnt P X Z = ∑ z : γ, (P.map Z).pmf z * shannonEntropy (condFiber P X Z fallback z) := by
  unfold condEnt shannonEntropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : (P.map Z).pmf z = 0
  · rw [hz, zero_mul]
    have hzero : ∀ a : α, (P.map (fun ω => (X ω, Z ω))).pmf (a, z) = 0 := by
      intro a
      apply le_antisymm _ ((P.map _).nonneg _)
      calc
        (P.map (fun ω => (X ω, Z ω))).pmf (a, z)
          ≤ (P.map Z).pmf z := by
            simp only [ProbDist.map]
            refine Finset.sum_le_sum fun ω _ => ?_
            by_cases h : (X ω, Z ω) = (a, z)
            · simp only [Prod.mk.injEq] at h; simp [h.1, h.2]
            · simp only [h, ↓reduceIte]; split <;> [exact P.nonneg ω; exact le_rfl]
        _ = 0 := hz
    simp [hzero, negPLogP]
  · have hz_pos : 0 < (P.map Z).pmf z := lt_of_le_of_ne ((P.map Z).nonneg z) (Ne.symm hz)
    have hsum_a : ∑ a : α, (P.map (fun ω => (X ω, Z ω))).pmf (a, z) = (P.map Z).pmf z := by
      simp only [ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (X ω)]
      · simp
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ (X ω)) h
    rw [mul_sum]
    have hnegz : negPLogP ((P.map Z).pmf z) =
        ∑ a : α, -((P.map (fun ω => (X ω, Z ω))).pmf (a, z) * log2 ((P.map Z).pmf z)) := by
      rw [Finset.sum_neg_distrib, ← sum_mul, hsum_a]
      simp [negPLogP, hz_pos.not_ge]
    rw [hnegz, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [condFiber_pmf_eq P X Z fallback z a hz]
    set p := (P.map (fun ω => (X ω, Z ω))).pmf (a, z)
    set q := (P.map Z).pmf z
    by_cases hp : p = 0
    · simp [hp, negPLogP]
    · have hp_pos : 0 < p := lt_of_le_of_ne ((P.map _).nonneg _) (Ne.symm hp)
      have hdiv_pos : 0 < p / q := div_pos hp_pos hz_pos
      simp only [negPLogP, hp_pos.not_ge, hdiv_pos.not_ge, ↓reduceIte]
      rw [Bridge.log2_div_pos hp_pos hz_pos]
      field_simp [hz_pos.ne']
      ring

/-- Conditional mutual information I(X; Y | Z) as Z-weighted average of I(X; Y | Z = z). -/
theorem cmi_eq_avg {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (fb : ProbDist (α × β)) :
    cmi P X Y Z = ∑ z : γ, (P.map Z).pmf z *
      mutualInfo (condFiber P (fun ω => (X ω, Y ω)) Z fb z) := by
  have h1 := condEnt_eq_avg P X Z fb.fst
  have h2 := condEnt_eq_avg P Y Z fb.snd
  have h3 := condEnt_eq_avg P (fun ω => (X ω, Y ω)) Z fb
  have hcmi : cmi P X Y Z = condEnt P X Z + condEnt P Y Z - condEnt P (fun ω => (X ω, Y ω)) Z := by
    rw [cmi_unfold, condEnt, condEnt, condEnt]
    have hre : shannonEntropy (P.map (fun ω => ((X ω, Y ω), Z ω))) =
        shannonEntropy (P.map (fun ω => (X ω, Y ω, Z ω))) :=
      shannonEntropy_map_comp_inj P (X := fun ω => (X ω, Y ω, Z ω))
        (f := fun t : α × β × γ => ((t.1, t.2.1), t.2.2))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2))
    rw [hre]; ring
  rw [hcmi, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : (P.map Z).pmf z = 0
  · simp [hz]
  · have hfst : (condFiber P (fun ω => (X ω, Y ω)) Z fb z).fst = condFiber P X Z fb.fst z := by
      apply probDist_eq_of_pmf; intro a
      simp only [ProbDist.fst, condFiber, hz, ↓reduceIte, ← sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (Y ω)]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ (Y ω)) h
    have hsnd : (condFiber P (fun ω => (X ω, Y ω)) Z fb z).snd = condFiber P Y Z fb.snd z := by
      apply probDist_eq_of_pmf; intro b
      simp only [ProbDist.snd, condFiber, hz, ↓reduceIte, ← sum_div]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (X ω)]
      · simp
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ (X ω)) h
    rw [mutualInfo, hfst, hsnd]; ring

/-- Package a conditional binary word law H(X | Z) as an Xor.WordLaw n. -/
def wordLaw {Ω γ : Type} [Fintype Ω] [Fintype γ] {n : ℕ}
    (P : ProbDist Ω) (X : Ω → (Fin n → Bool)) (Z : Ω → γ) : Xor.WordLaw n where
  j := Fintype.card γ
  p := (P.map Z).map (Fintype.equivFin γ)
  q i := condFiber P X Z (diracDist (fun _ => false)) ((Fintype.equivFin γ).symm i)

theorem wordLaw_bits {Ω γ : Type} [Fintype Ω] [Fintype γ] {n : ℕ}
    (P : ProbDist Ω) (X : Ω → (Fin n → Bool)) (Z : Ω → γ) :
    (wordLaw P X Z).bits = condEnt P X Z := by
  rw [condEnt_eq_avg P X Z (diracDist (fun _ => false))]
  unfold Xor.WordLaw.bits wordLaw
  let e := Fintype.equivFin γ
  rw [Fintype.sum_equiv e.symm _
    (fun z => (P.map Z).pmf z * shannonEntropy (condFiber P X Z (diracDist (fun _ => false)) z))]
  intro i
  congr 1
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm i)]
  · simp [e]
  · intro z _ hne
    have : Fintype.equivFin γ z ≠ i := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (mem_univ (e.symm i)) h

/-- Build a `Split fair` from a finite kernel `K : Bool → ProbDist (Fin m)` via Bayes' rule. -/
def splitOfKernel {m : ℕ} (K : Bool → ProbDist (Fin m)) : Split fair where
  n := m
  w := (join fair K).snd
  row j := condFiber (join fair K) Prod.fst Prod.snd fair j
  mean a := by
    simp only [ProbDist.snd, join]
    have hterm : ∀ j : Fin m,
        (∑ b : Bool, fair.pmf b * (K b).pmf j) *
          (condFiber (join fair K) Prod.fst Prod.snd fair j).pmf a =
        fair.pmf a * (K a).pmf j := by
      intro j
      have hmap : ((join fair K).map Prod.snd).pmf j = ∑ b : Bool, fair.pmf b * (K b).pmf j := by
        simp only [ProbDist.map, join, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; simp [hne]
        · intro h; exact absurd (mem_univ j) h
      by_cases hz : ((join fair K).map Prod.snd).pmf j = 0
      · have hsum0 : ∑ b : Bool, fair.pmf b * (K b).pmf j = 0 := hmap ▸ hz
        have ha0 : fair.pmf a * (K a).pmf j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (fair.nonneg b) ((K b).nonneg j))).mp
            hsum0 a (mem_univ a)
        rw [hsum0, zero_mul, ha0]
      · rw [condFiber_pmf_eq _ _ _ _ _ _ hz, hmap]
        have hne : (∑ b : Bool, fair.pmf b * (K b).pmf j) ≠ 0 := hmap ▸ hz
        rw [mul_div_cancel₀ _ hne]
        simp only [ProbDist.map, join, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hne; simp [hne]
          · intro h; exact absurd (mem_univ j) h
        · intro b _ hne; refine Finset.sum_eq_zero fun j' _ => by simp [hne]
        · intro h; exact absurd (mem_univ a) h
    exact (Finset.sum_congr rfl fun j _ => hterm j).trans (by rw [← mul_sum, ProbDist.sum_one, mul_one])

theorem description_splitOfKernel {m : ℕ} (K : Bool → ProbDist (Fin m)) :
    Xor.description (splitOfKernel K) = (join fair K).map Prod.swap := by
  apply probDist_eq_of_pmf; rintro ⟨j, a⟩
  let jm : Fin m := j
  have hLHS : (Xor.description (splitOfKernel K)).pmf (j, a) =
      (∑ b : Bool, fair.pmf b * (K b).pmf jm) *
      (condFiber (join fair K) Prod.fst Prod.snd fair jm).pmf a := rfl
  have hRHS : ((join fair K).map Prod.swap).pmf (jm, a) = fair.pmf a * (K a).pmf jm := by
    simp only [ProbDist.map, join, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single jm]
      · simp
      · intro j' _ hne; simp [hne]
      · intro h; exact absurd (mem_univ jm) h
    · intro b _ hne; refine Finset.sum_eq_zero fun j' _ => by simp [hne]
    · intro h; exact absurd (mem_univ a) h
  have hmap : ((join fair K).map Prod.snd).pmf jm = ∑ b : Bool, fair.pmf b * (K b).pmf jm := by
    simp only [ProbDist.map, join, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single jm]
    · simp
    · intro j' _ hne; simp [hne]
    · intro h; exact absurd (mem_univ jm) h
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  by_cases hz : ((join fair K).map Prod.snd).pmf jm = 0
  · have hsum0 : ∑ b : Bool, fair.pmf b * (K b).pmf jm = 0 := hmap ▸ hz
    have ha0 : fair.pmf a * (K a).pmf jm = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (fair.nonneg b) ((K b).nonneg jm))).mp
        hsum0 a (mem_univ a)
    rw [hsum0, zero_mul, ha0]
  · rw [condFiber_pmf_eq _ _ _ _ _ _ hz, hmap]
    have hne : (∑ b : Bool, fair.pmf b * (K b).pmf jm) ≠ 0 := hmap ▸ hz
    rw [mul_div_cancel₀ _ hne]
    simp only [ProbDist.map, join, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single jm]
      · simp
      · intro j' _ hne; simp [hne]
      · intro h; exact absurd (mem_univ jm) h
    · intro b _ hne; refine Finset.sum_eq_zero fun j' _ => by simp [hne]
    · intro h; exact absurd (mem_univ a) h

end CondDist

open Lean in
run_cmd do
  for n in #[``CondDist.condFiber, ``CondDist.condEnt_eq_avg, ``CondDist.cmi_eq_avg,
      ``CondDist.wordLaw_bits, ``CondDist.splitOfKernel, ``CondDist.description_splitOfKernel] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
