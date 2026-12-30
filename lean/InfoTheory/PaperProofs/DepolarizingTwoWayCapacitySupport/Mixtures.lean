import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Transfer
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Fractions
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology

theorem fee_bound {q a : ℝ} (h : fee q = (2:ℝ)^a) (e n : ℕ) (R : ℝ) :
    fee q^e * (1/target n R) ≤ ((2:ℝ)^(n*R-e*a))⁻¹ := by
  have ht : ((2:ℝ)^R)^n ≤ target n R := Nat.le_ceil _
  rw [h,Real.rpow_sub (by norm_num),mul_comm (n:ℝ),mul_comm (e:ℝ),
    Real.rpow_mul_natCast (by norm_num),Real.rpow_mul_natCast (by norm_num),
    inv_div,one_div,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) ht

theorem capacity_mix {p q r a : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hr : 0 ≤ r) (hu : r < 1)
    (ha : fee q = (2:ℝ)^a) :
    D ((1-r)*p+r*q) ≤ (1-r)*D p + r*a := by
  refine csSup_le ⟨0,zero_rate _⟩ ?_
  intro R hR
  obtain ⟨_,f,hf,ht⟩ := (show Achievable ((1-r)*p+r*q) R from hR)
  choose e g hm hs hg hb he using (fun n => simulate ⟨hr,hu.le⟩ hp hq (ht n))
  have hl := fraction_limit hf he
  have hg' : Tendsto g atTop (𝓝 1) := by
    have ht' : Tendsto (fun n : ℕ => f n-1/n) atTop (𝓝 1) := by
      simpa using hf.sub tendsto_one_div_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht' tendsto_const_nhds hg hb
  have h := transfer_capacity (k := fun n => n-e n) (L := fun n => n*R-e n*a)
    (fun n => enlarge (hs n) (fee_bound ha (e n) n R)) hg'
    (raw_limit hl hm) (net_limit hl R a) (sub_pos.mpr hu) hp
  linarith

theorem capacity_replace {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hu : r < 1) : D ((1-r)*p+r) ≤ (1-r)*D p := by
  simpa using capacity_mix (q := 1) (a := 0) hp (by simp) hr hu
    (by norm_num [fee])

theorem capacity_bell {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 ≤ r) (hu : r < 1) : D ((1-r)*p) ≤ (1-r)*D p+r := by
  simpa using capacity_mix (q := 0) (a := 1) hp (by simp) hr hu
    (by norm_num [fee])

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.fee_bound, ``PPT.capacity_mix, ``PPT.capacity_replace, ``PPT.capacity_bell] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
