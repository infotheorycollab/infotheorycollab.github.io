import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Tightening
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharedBits
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset StrictLinearIipUndecidability
variable {n : ℕ}

def modular (n : ℕ) : EntVec n := fun A => A.card

lemma tighteningOp_modular_zero (n : ℕ) : tighten n (modular n) = 0 := by
  funext A
  have e (i : Fin n) : modular n univ - modular n (univ.erase i) = 1 := by
    unfold modular
    have h : ((univ.erase i).card:ℝ) + 1 = (univ : Finset (Fin n)).card := by
      exact_mod_cast card_erase_add_one (mem_univ i)
    linarith only [h]
  rw [tighten_apply]
  simp_rw [e]
  simp [modular]

lemma modular_cone (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    InAlmostEntropicCone n (fun A => ∑ i ∈ A, c i) := by
  have h (T : Finset (Fin n)) :
      InAlmostEntropicCone n (fun A => ∑ i ∈ T, c i * bitRay {i} A) := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      exact almostEntropic_zero n
    | @insert i T hi ih =>
      simp only [sum_insert hi]
      exact almostEntropic_add (almostEntropic_smul (entropic_almostEntropic
        (r_mem_entropic {i})) (hc i)) ih
  have e : (fun A => ∑ i : Fin n, c i * bitRay {i} A) = (fun A => ∑ i ∈ A, c i) := by
    funext A
    have hr (i : Fin n) : bitRay {i} A = if i ∈ A then 1 else 0 := by
      have hf : (A ∩ {i}).Nonempty ↔ i ∈ A := by simp [Finset.Nonempty]
      simp [bitRay,hf]
    simp only [hr,mul_ite,mul_one,mul_zero,← sum_filter]
    congr 1
    ext; simp
  rw [← e]
  exact h univ

def coneDist (h : EntVec n) := Metric.infDist h {u | InAlmostEntropicCone n u}

/-- Matúš and Csirmaz, Entropy Region and Convolution, Theorem 1,
stated as the external preservation result on the almost-entropic cone. -/
def TightPreservation (n : ℕ) :=
  ∀ u : EntVec n, InAlmostEntropicCone n u → InAlmostEntropicCone n (tighten n u)

theorem dist_clGammaStar_shift_bounds (hn : 2 ≤ n) (h : EntVec n)
    (hp : IsPolymatroid n h) (ht : TightPreservation n) :
    coneDist (h + modular n) ≤ coneDist h ∧
    coneDist h ≤ ((2:ℝ)*n-1)*coneDist (h + modular n) := by
  have hne : {u | InAlmostEntropicCone n u}.Nonempty := ⟨_,almostEntropic_zero n⟩
  have hm : InAlmostEntropicCone n (modular n) := by
    have hh := modular_cone (fun _ : Fin n => (1:ℝ)) (fun _ => zero_le_one)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh
  have he : InAlmostEntropicCone n (h - tighten n h) := by
    have e : h - tighten n h =
        fun A => ∑ i ∈ A, (h univ - h (univ.erase i)) := by
      funext A
      rw [Pi.sub_apply,tighten_apply,sub_sub_cancel]
    rw [e]
    exact modular_cone _ (fun i => sub_nonneg.mpr (hp.2.1 _ _ (erase_subset i _)))
  unfold coneDist
  constructor
  · apply (Metric.le_infDist hne).mpr
    intro u hu
    have hmu : u + modular n ∈ {v | InAlmostEntropicCone n v} := almostEntropic_add hu hm
    exact (Metric.infDist_le_dist_of_mem (x:=h+modular n) hmu).trans_eq (dist_add_right ..)
  · have hc : 0 < (2:ℝ)*n-1 := by linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
    rw [mul_comm,← div_le_iff₀ hc]
    apply (Metric.le_infDist hne).mpr
    intro u hu
    rw [div_le_iff₀ hc,mul_comm]
    have hw : tighten n u + (h - tighten n h) ∈ {v | InAlmostEntropicCone n v} :=
      almostEntropic_add (ht u hu) he
    refine (Metric.infDist_le_dist_of_mem hw).trans ?_
    rw [dist_eq_norm,dist_eq_norm,
      show h - (tighten n u + (h - tighten n h)) = tighten n (h + modular n - u) by
        rw [map_sub,map_add,tighteningOp_modular_zero];abel]
    exact tighten_bound hn _

open Lean in
run_cmd do
  for n in #[``modular, ``tighteningOp_modular_zero, ``modular_cone, ``coneDist, ``TightPreservation, ``dist_clGammaStar_shift_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
