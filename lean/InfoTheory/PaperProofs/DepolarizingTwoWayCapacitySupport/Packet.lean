import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Edge
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Achievability
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open PPT Finset Boundary

def project (z : ℂ) := z/(↑(1+‖z‖:ℝ):ℂ)
def factor (c x : ℝ) := (4-c)/2*(1-x)+c/2*x
def logMag (n : ℕ) (c : ℝ) (w : ℂ) := cutLog (mesh n) (mag c w)

def Packet (n : ℕ) (f : ℝ → ℝ) (G : ℂ → ℝ) :=
  ∃ c v, Paired n c v ∧ (∀ i ≤ n, 0 ≤ c i) ∧ expect n c = f ∧
  ∀ z, ‖sector n v z 1‖ ≤ exp (G (project z))*(1+‖z‖)^n

namespace Packet
variable {n m : ℕ} {f g : ℝ → ℝ} {G H : ℂ → ℝ}

theorem unit : Packet 0 (fun _ => 1) (fun _ => 0) := by
  refine ⟨_,_,identity_paired 0,fun _ _ => zero_le_one,funext (identity_expect 0),?_⟩
  intro z
  simp [sector]

theorem times (hf : Packet n f G) (hg : Packet m g H) :
    Packet (n+m) (fun x => f x*g x) (fun z => G z+H z) := by
  obtain ⟨c,v,h,hc,rfl,hv⟩ := hf
  obtain ⟨d,w,k,hd,rfl,hw⟩ := hg
  refine ⟨_,_,mix_paired h k,fun i _ => mix_pos hc hd i,funext (mix_expect n m c d),?_⟩
  intro z
  rw [mix_sector,norm_mul,Real.exp_add,pow_add]
  apply le_trans (mul_le_mul (hv z) (hw z) (norm_nonneg _) (by positivity))
  exact le_of_eq (by ring)

theorem power (hf : Packet n f G) (k : ℕ) :
    Packet (k*n) (fun x => f x^k) (fun z => k*G z) := by
  induction k with
  | zero => simpa using unit
  | succ k ih =>
    simp only [Nat.succ_mul,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.times hf

theorem family (s : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ℝ → ℝ) (G : ℕ → ℂ → ℝ)
    (hf : ∀ i ∈ s, Packet (k i) (f i) (G i)) :
    Packet (∑ i ∈ s, k i) (fun x => ∏ i ∈ s, f i x) (fun z => ∑ i ∈ s, G i z) := by
  induction s using Finset.induction_on with
  | empty => simpa using unit
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (hf i (mem_insert_self _ _)).times (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem single {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 4) (n : ℕ) :
    Packet 1 (factor c) (logMag n c) := by
  let a (i : ℕ) := if i = 0 then (4-c)/2 else c/2
  let v (i : ℕ) := if i = 0 then 1 else c-1
  refine ⟨a,v,?_,fun i hi => ?_,?_,?_⟩
  · intro x y
    norm_num [sector,a,v,sum_range_succ]
    <;> ring
  · unfold a
    split_ifs <;> linarith [hc.1,hc.2]
  · funext x
    norm_num [factor,PPT.expect,a,sum_range_succ]
    <;> ring
  intro z
  have h := cut_bound (mesh_pos n) (mag c (project z))
  change ‖sector 1 v z 1‖ ≤ exp (cutLog (mesh n) (mag c (project z))) * (1+‖z‖)^1
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [pow_one,project,mag_normalize,div_mul_cancel₀ _ (by positivity)]
  norm_num [sector,v,sum_range_succ]

theorem capped {L : ℝ} (hf : Packet n f G) (h : ∀ w, ‖w‖ ≤ 1 → G w ≤ L) :
    Block n (exp L*(n+1)) f := by
  obtain ⟨c,v,hp,hc,rfl,hv⟩ := hf
  refine ⟨c,v,hp,hc,fun i hi => ?_,rfl⟩
  have hh := uniform_bound (n := n) (fun j => (v j : ℂ)) (exp_pos L).le (fun z => by
    have hz : ‖project z‖ ≤ 1 := by
      rw [project,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
        div_le_one (by positivity)]
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h _ hz)) (by positivity))
    simpa [sector] using hv z) hi
  simpa using hh

end Packet
end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.Packet.unit, ``Carleman.Packet.times, ``Carleman.Packet.power, ``Carleman.Packet.family, ``Carleman.Packet.single, ``Carleman.Packet.capped] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
