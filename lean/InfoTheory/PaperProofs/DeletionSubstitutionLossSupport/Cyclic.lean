import InfoTheory.Bridge.ChannelCoding
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileKnots
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open Real InfoTheory InfoTheory.Bridge
open Quadratic (sign)
variable {m b R : ℕ} [NeZero R]
noncomputable section

def rank (R L : ℕ) [NeZero R] (j : ℕ) : Fin R :=
  ⟨j*L%R,Nat.mod_lt _ (NeZero.pos R)⟩

theorem rank_succ (R L j : ℕ) [NeZero R] :
    rank R L (j+1) = rank R L 1 + rank R L j := by
  ext
  simp only [rank,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod,one_mul,add_mul,add_comm]

def window (m L : ℕ) (x : Word R) (r : Fin R) : Word (m+1) :=
  fun i => x (r + rank R L i.val)

theorem window_stationary (m L : ℕ) (x : Word R) :
    stationary (ProbDist.uniform.map (window m L x)).pmf := by
  intro g
  rw [← sum_pmf_mul_comp,← sum_pmf_mul_comp]
  rw [← Equiv.sum_comp (Equiv.addRight (rank R L 1))
    (fun r => ProbDist.uniform.pmf r * g (fun i => window m L x r i.castSucc))]
  apply Finset.sum_congr rfl
  intro r _
  change ProbDist.uniform.pmf r * g (fun i => window m L x (r + rank R L 1) i.castSucc) = _
  apply congrArg (fun a => ProbDist.uniform.pmf r * g a)
  funext i
  simp only [window,Fin.val_succ,Fin.val_castSucc]
  rw [rank_succ R L i.val,add_assoc]

def cyclic (m L : ℕ) (x : Word R) : Cell m :=
  let P := ProbDist.uniform.map (window m L x)
  ⟨P.pmf,by
    refine ⟨⟨P.nonneg,?_⟩,P.sum_one,window_stationary m L x⟩
    intro y
    exact (Finset.single_le_sum (s := Finset.univ) (fun z _ => P.nonneg z)
      (Finset.mem_univ y)).trans_eq P.sum_one⟩

theorem cyclic_pair (L : ℕ) (x : Word R) (j : Fin (m+1)) :
    pair (cyclic m L x) 0 j =
      (∑ r, sign (x r) * sign (x (r + rank R L j.val))) / R := by
  rw [pair,cyclic]
  dsimp only
  rw [← sum_pmf_mul_comp]
  have hz : rank R L 0 = 0 := by ext; simp [rank]
  simp only [window,Fin.val_zero,hz,add_zero,ProbDist.uniform,Fintype.card_fin,
    div_mul_eq_mul_div,one_mul,Finset.sum_div]

def changes (L : ℕ) (x : Word R) :=
  ∑ r, if x r = x (r + rank R L 1) then (0:ℝ) else 1

theorem cyclic_intensity (L : ℕ) (x : Word R) (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) :
    s * R * intensity s (cyclic m L x) = changes L x := by
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (NeZero.pos R)
  rw [intensity,cyclic_pair]
  simp only [min_eq_left hm]
  field_simp
  have he (a d : Bool) :
      sign a * sign d = 1 - 2*(if a = d then (0:ℝ) else 1) := by
    cases a <;> cases d <;> norm_num [sign]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← Finset.mul_sum,changes]
  ring

end

run_cmd do
  for result in #[``rank_succ, ``window_stationary, ``cyclic_pair, ``cyclic_intensity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
