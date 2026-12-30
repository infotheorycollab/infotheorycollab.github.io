import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ChunkEncoder
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open Translation (row cost energyAt avgEnergy retained coupled mix_energy)
open InfoTheory.Bridge (sum_pmf_mul_comp)
variable [NeZero b] [NeZero L] [NeZero R] {ρ q : ℝ}

def residueRate (ρ q : ℝ) (L : ℕ) :=
  (Walsh.K+2)*(ρ^2)^3*q*((L*q)^2 + 3*(L*q)+1)

def energyCharge (ρ q : ℝ) (n R L : ℕ) (P : Space b m) :=
  ρ^4/2*q^2*(((n:ℝ)/b+1)*(∑ i, (R*area (P i)+2*(m+1:ℝ)))) + residueRate ρ q L*n

theorem residue_bound (h : k ≤ L) (hq : 0 ≤ q) :
    residueCost ρ (k*q) ≤ residueRate ρ q L * k := by
  have hk : (k:ℝ) ≤ L := Nat.cast_le.mpr h
  have hK : 0 ≤ Walsh.K := by unfold Walsh.K; positivity
  unfold residueCost residueRate
  calc
    _ = (Walsh.K+2)*(ρ^2)^3*q*((k*q)^2 + 3*(k*q)+1)*k := by ring
    _ ≤ _ := by gcongr

theorem grouped_ticks (a : Fin L) (P : Space b m) :
    ∑ i : Label n b L, (size (label b a) i:ℝ)*tickEnergy R (P i.1) ≤
      ((n:ℝ)/b+1)*(∑ i, (R*area (P i)+2*(m+1:ℝ))) := by
  have he : ∑ i : Label n b L, (size (label b a) i:ℝ)*tickEnergy R (P i.1) =
      ∑ i : Fin b, (size (cellAt b : Fin n → Fin b) i:ℝ) * tickEnergy R (P i) := by
    have ha := group_sum (label b a : Fin n → Label n b L)
      (fun j => tickEnergy R (P (cellAt b j)))
    have hh (i : Label n b L) (j : Fin (size (label b a) i)) :
        cellAt b (pick (label b a) i j) = i.1 := congrArg Prod.fst (pick_group (label b a) i j)
    have hc := group_sum (cellAt b : Fin n → Fin b)
      (fun j => tickEnergy R (P (cellAt b j)))
    simp only [hh,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ha
    simp only [pick_group (cellAt b),Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hc
    exact ha.symm.trans hc
  rw [he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul (cell_length _ _) (tick_energy _ (NeZero.pos R))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem encoder_cost (hr : ρ ∈ Interior) (hq : q ∈ Interior) (P : Space b m)
    (hl : ρ ≤ 1/2) :
    avgEnergy hr hq (inputLaw n R L P) id ≤ energyCharge ρ q n R L P := by
  refine (avg_input hr hq P).trans ?_
  have he (a : Fin L) : avgEnergy hr hq (drawLaw n R L P) (encode a) ≤ energyCharge ρ q n R L P := by
    rw [avg_encode]
    have h (i : Label n b L) := (tape_cost (R := R) hr hq (P i.1) (pick (label b a) i) hl).trans
      (add_le_add le_rfl (residue_bound (ρ := ρ) (piece_length a i) hq.1.le))
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,group_size]
    exact add_le_add (mul_le_mul_of_nonneg_left (grouped_ticks a P) (by positivity)) le_rfl
  refine (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (he a) (ProbDist.uniform.nonneg a)).trans ?_
  rw [← Finset.sum_mul,ProbDist.sum_one,one_mul]

end

run_cmd do
  for result in #[``residue_bound, ``grouped_ticks, ``encoder_cost] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
