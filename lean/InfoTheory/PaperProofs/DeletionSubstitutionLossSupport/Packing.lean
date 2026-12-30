import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Channel
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.TwoSite

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge Real

theorem sum_pair {α : Type} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, f ![a,b] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv α).symm f, Fintype.sum_prod_type]
  rfl

theorem sum_word (f : Word 2 → ℝ) :
    ∑ x, f x = f ![false,false] + f ![false,true] + f ![true,false] + f ![true,true] := by
  rw [sum_pair]
  simp only [Fintype.sum_bool]
  ring

noncomputable def prior (P : ProbDist (Word 2)) : Prior where
  a := P.pmf ![false,false]
  b := P.pmf ![false,true]
  c := P.pmf ![true,false]
  d := P.pmf ![true,true]
  ha := P.nonneg _
  hb := P.nonneg _
  hc := P.nonneg _
  hd := P.nonneg _
  total := (sum_word P.pmf).symm.trans P.sum_one

theorem half : (1/2:ℝ) ∈ Interior := by constructor <;> norm_num

/-- All four masks have probability 1/4, including the pair of distinct
single-survivor masks which can yield the same received word. -/
theorem mask_row (x z : Bool) (y : Output 2) :
    (deletion half 2).trans ![x,z] y =
      (if ![none,none] = y then 1/4 else 0) +
      (if ![some z,none] = y then 1/4 else 0) +
      (if ![some x,none] = y then 1/4 else 0) +
      (if ![some x,some z] = y then 1/4 else 0) := by
  unfold deletion
  simp only [ProbDist.map, iidDist, ProbDist.bernoulli, sum_word, Fin.prod_univ_two]
  have h : (1:ℝ)-1/2 = 1/2 := by norm_num
  have h' : (1:ℝ)/2*(1/2) = 1/4 := by norm_num
  have h0 : pack ![x,z] ![false,false] = ![none,none] := by
    funext i; fin_cases i <;> rfl
  have h1 : pack ![x,z] ![false,true] = ![some z,none] := by
    funext i; fin_cases i <;> rfl
  have h2 : pack ![x,z] ![true,false] = ![some x,none] := by
    funext i; fin_cases i <;> rfl
  have h3 : pack ![x,z] ![true,true] = ![some x,some z] := by
    funext i; fin_cases i <;> rfl
  simp only [h, ite_self, h', h0,h1,h2,h3]

theorem pair_eq {α : Type} (a b c d : α) :
    (![a,b] : Fin 2 → α) = ![c,d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem hnat {α : Type} [Fintype α] (P : ProbDist α) :
    shannonEntropy P * log 2 = ∑ a, negMulLog (P.pmf a) := by
  rw [shannonEntropy, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  unfold negPLogP negMulLog log2
  split
  · rename_i h
    rw [le_antisymm h (P.nonneg a)]
    ring
  · have hp : 0 < log 2 := log_pos (by norm_num)
    field_simp

theorem packed_entropy (Q : ProbDist (Word 2)) :
    shannonEntropy ((deletion half 2).joint Q).snd * log 2 =
      negMulLog (1/4) * 2 + negMulLog (1/2) +
      binEntropy ((prior Q).d + ((prior Q).b + (prior Q).c)/2)/2 +
      shannonEntropy Q * log 2 / 4 := by
  rw [hnat, hnat, sum_pair, sum_word]
  simp only [ProbDist.snd, DMC.joint, sum_word, mask_row, pair_eq,
    Fintype.sum_option, Fintype.sum_bool]
  simp
  generalize ha : Q.pmf ![false,false] = a
  generalize hb : Q.pmf ![false,true] = b
  generalize hc : Q.pmf ![true,false] = c
  generalize hd : Q.pmf ![true,true] = d
  have hs := (prior Q).total
  simp only [prior,ha,hb,hc,hd,binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hs ⊢
  have h0 : a*(1/4)+b*(1/4)+c*(1/4)+d*(1/4) = 1/4 := by linarith
  have h1 : b*(1/4)+c*(1/4)+d*(1/2) = (d+(b+c)/2)*(1/2) := by ring
  have h2 : a*(1/2)+b*(1/4)+c*(1/4) = (1-(d+(b+c)/2))*(1/2) := by linarith
  simp only [← one_div, show (1:ℝ)/4+1/4=1/2 by norm_num]
  rw [h0,h1,h2]
  simp only [negMulLog_mul]
  linarith [congrArg (· * negMulLog (1/4)) hs]

run_cmd do
  for result in #[``sum_pair, ``sum_word, ``half, ``mask_row, ``pair_eq, ``hnat, ``packed_entropy] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
