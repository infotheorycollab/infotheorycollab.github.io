import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PrefixEntropy
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.EntropyChain
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CondDist
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain CondDist Dialogue
open scoped Classical

namespace DialogueEnt

/-- `Dialogue.prefixEntropy p q v` equals `H(v(X, Y) | Y)` under the product law `p.prod q`. -/
theorem prefixEntropy_eq_condEnt {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (p : ProbDist X) (q : ProbDist Y) (v : X → Y → Z) :
    prefixEntropy p q v = condEnt (p.prod q) (fun xy => v xy.1 xy.2) Prod.snd := by
  let P := p.prod q
  have hY : P.map Prod.snd = q := by
    apply probDist_eq_of_pmf; intro y
    simp only [ProbDist.map, P, ProbDist.prod, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single y]
    · simp only [↓reduceIte, ← sum_mul, ProbDist.sum_one, one_mul]
    · intro y' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (mem_univ y) h
  have hVY : ∀ z y, (P.map (fun xy => (v xy.1 xy.2, xy.2))).pmf (z, y) =
      (∑ x : X, if v x y = z then p.pmf x else 0) * q.pmf y := by
    intro z y
    simp only [ProbDist.map, P, ProbDist.prod, Fintype.sum_prod_type]
    rw [sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y]
    · by_cases h : v x y = z <;> simp [h]
    · intro y' _ hne; simp [hne]
    · intro h; exact absurd (mem_univ y) h
  unfold condEnt shannonEntropy prefixEntropy average
  rw [Fintype.sum_prod_type, Finset.sum_comm, hY]
  rw [← Finset.sum_sub_distrib]
  -- Swap outer sum on LHS to y first
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hq : q.pmf y = 0
  · have hVY' : ∀ z, (ProbDist.map (fun ω => (v ω.1 ω.2, ω.2)) (p.prod q)).pmf (z, y) = 0 := by
      intro z; rw [show p.prod q = P from rfl, hVY z y, hq, mul_zero]
    simp [hq, hVY', negPLogP]
  · have hq_pos : 0 < q.pmf y := lt_of_le_of_ne (q.nonneg y) (Ne.symm hq)
    have hsum_z : ∀ z : Z, negPLogP (((p.prod q).map (fun xy => (v xy.1 xy.2, xy.2))).pmf (z, y)) =
        ∑ x : X, if v x y = z then
          -(p.pmf x * q.pmf y * log2 (matchMass p v x y * q.pmf y)) else 0 := by
      intro z
      rw [show p.prod q = P from rfl, hVY z y]
      set m := ∑ x : X, if v x y = z then p.pmf x else 0
      unfold negPLogP
      by_cases hm : m * q.pmf y ≤ 0
      · rw [if_pos hm]
        have hm0 : m = 0 := by
          have h0 : m * q.pmf y = 0 := le_antisymm hm (mul_nonneg
            (sum_nonneg fun x _ => by split <;> [exact p.nonneg x; exact le_rfl]) hq_pos.le)
          exact (mul_eq_zero.mp h0).resolve_right hq_pos.ne'
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hv : v x y = z
        · have hx0 : p.pmf x = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => by
              split <;> [exact p.nonneg u; exact le_rfl])).mp hm0 x (mem_univ x)
            simpa [hv] using this
          simp [hv, hx0]
        · simp [hv]
      · rw [if_neg hm]
        have hexp : -(m * q.pmf y) * log2 (m * q.pmf y) =
            ∑ x : X, -((if v x y = z then p.pmf x else 0) * q.pmf y * log2 (m * q.pmf y)) := by
          rw [Finset.sum_neg_distrib, neg_mul]
          congr 1
          conv_lhs => rw [show m = ∑ x : X, if v x y = z then p.pmf x else 0 from rfl]
          rw [sum_mul, sum_mul]
        rw [hexp]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hv : v x y = z
        · have hmatch : matchMass p v x y = m := by simp only [matchMass, m, hv]
          rw [if_pos hv, if_pos hv, hmatch]
        · simp [hv]
    simp_rw [hsum_z]
    rw [Finset.sum_comm]
    have hcollapse : ∀ x : X,
        (∑ z : Z, if v x y = z then -(p.pmf x * q.pmf y * log2 (matchMass p v x y * q.pmf y)) else 0) =
        -(p.pmf x * q.pmf y * log2 (matchMass p v x y * q.pmf y)) := by
      intro x
      rw [Finset.sum_eq_single (v x y)]
      · simp
      · intro z _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hcollapse]
    have hnegq : negPLogP (q.pmf y) = ∑ x : X, -(p.pmf x * q.pmf y * log2 (q.pmf y)) := by
      simp only [negPLogP, hq_pos.not_ge, ↓reduceIte]
      rw [Finset.sum_neg_distrib, neg_mul]
      congr 1
      calc
        q.pmf y * log2 (q.pmf y) = (∑ x : X, p.pmf x) * (q.pmf y * log2 (q.pmf y)) := by
          rw [ProbDist.sum_one, one_mul]
        _ = _ := by rw [sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hnegq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hp : p.pmf x = 0
    · simp [hp]
    · have hp_pos : 0 < p.pmf x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)
      have hm_pos : 0 < matchMass p v x y := by
        calc 0 < p.pmf x := hp_pos
          _ ≤ matchMass p v x y := by
            unfold matchMass
            have hle := Finset.single_le_sum (f := fun u => if v u y = v x y then p.pmf u else 0)
              (fun u _ => by split <;> [exact p.nonneg u; exact le_rfl]) (mem_univ x)
            simpa using hle
      rw [Bridge.log2_mul_pos hm_pos hq_pos]; ring

/-- `Dialogue.uncertainty p q v g` equals `H(g(X) | v(X, Y), Y)` under `p.prod q`. -/
theorem uncertainty_eq_condEnt {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
    (p : ProbDist X) (q : ProbDist Y) (v : X → Y → Z) (g : X → K) :
    uncertainty p q v g = condEnt (p.prod q) (fun xy => g xy.1) (fun xy => (v xy.1 xy.2, xy.2)) := by
  -- Use prefixEntropy_eq_condEnt twice:
  -- H(g(X) | v(X,Y), Y) = H((g(X), v(X,Y)) | Y) - H(v(X,Y) | Y)
  have h1 := prefixEntropy_eq_condEnt p q (fun x y => (g x, v x y))
  have h2 := prefixEntropy_eq_condEnt p q v
  have hdiff : condEnt (p.prod q) (fun xy => g xy.1) (fun xy => (v xy.1 xy.2, xy.2)) =
      condEnt (p.prod q) (fun xy => (g xy.1, v xy.1 xy.2)) Prod.snd -
      condEnt (p.prod q) (fun xy => v xy.1 xy.2) Prod.snd := by
    unfold condEnt
    have hre : shannonEntropy ((p.prod q).map (fun xy => (g xy.1, v xy.1 xy.2, xy.2))) =
        shannonEntropy ((p.prod q).map (fun xy => ((g xy.1, v xy.1 xy.2), xy.2))) :=
      shannonEntropy_map_comp_inj (p.prod q) (fun xy => ((g xy.1, v xy.1 xy.2), xy.2))
        (f := fun t => (t.1.1, t.1.2, t.2))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    rw [hre]; ring
  rw [hdiff, ← h1, ← h2]
  unfold uncertainty prefixEntropy average
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hp : p.pmf x = 0
  · simp [hp]
  · have hp_pos : 0 < p.pmf x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hp)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_sub]
    congr 1
    have hnum_eq : (∑ z : X, if v z y = v x y then p.pmf z * (if g z = g x then 1 else 0) else 0) =
        matchMass p (fun x y => (g x, v x y)) x y := by
      unfold matchMass
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hv : v z y = v x y <;> by_cases hg : g z = g x <;> simp [hv, hg]
    have hnum_pos : 0 < matchMass p (fun x y => (g x, v x y)) x y := by
      calc 0 < p.pmf x := hp_pos
        _ ≤ matchMass p (fun x y => (g x, v x y)) x y := by
          unfold matchMass
          have hle := Finset.single_le_sum (f := fun u => if (g u, v u y) = (g x, v x y) then p.pmf u else 0)
            (fun u _ => by split <;> [exact p.nonneg u; exact le_rfl]) (mem_univ x)
          simpa using hle
    have hden_pos : 0 < matchMass p v x y := by
      calc 0 < p.pmf x := hp_pos
        _ ≤ matchMass p v x y := by
          unfold matchMass
          have hle := Finset.single_le_sum (f := fun u => if v u y = v x y then p.pmf u else 0)
            (fun u _ => by split <;> [exact p.nonneg u; exact le_rfl]) (mem_univ x)
          simpa using hle
    dsimp only
    rw [hnum_eq]
    change -log2 (matchMass p (fun x y => (g x, v x y)) x y / matchMass p v x y) = _
    rw [Bridge.log2_div_pos hnum_pos hden_pos]; ring

theorem prefixEntropy_congr_iff {X Y Z₁ Z₂ : Type} [Fintype X] [Fintype Y]
    (p : ProbDist X) (q : ProbDist Y) (v₁ : X → Y → Z₁) (v₂ : X → Y → Z₂)
    (h : ∀ x z y, v₁ z y = v₁ x y ↔ v₂ z y = v₂ x y) :
    prefixEntropy p q v₁ = prefixEntropy p q v₂ := by
  simp only [prefixEntropy, matchMass, h]

theorem uncertainty_congr_iff {X Y Z₁ Z₂ K : Type} [Fintype X] [Fintype Y] [Fintype K]
    (p : ProbDist X) (q : ProbDist Y) (v₁ : X → Y → Z₁) (v₂ : X → Y → Z₂) (g : X → K)
    (h : ∀ x z y, v₁ z y = v₁ x y ↔ v₂ z y = v₂ x y) :
    uncertainty p q v₁ g = uncertainty p q v₂ g := by
  simp only [uncertainty, h]

end DialogueEnt

open Lean in
run_cmd do
  for n in #[``DialogueEnt.prefixEntropy_eq_condEnt, ``DialogueEnt.uncertainty_eq_condEnt,
      ``DialogueEnt.prefixEntropy_congr_iff, ``DialogueEnt.uncertainty_congr_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
