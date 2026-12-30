import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScalingLimit
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertFormula
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Scaling
variable {V K : ℕ} {N : MultiSourceDAG V K}

theorem repeat_length {B ξ c : ℝ} {k L : ℕ} (hξ : 0 < ξ) (hc : 0 < c)
    (hB : c ≤ B) (hk : L * B ≤ k) (hk' : B ≤ k * ξ) :
    ∃ t : ℕ, L ≤ t ∧ k * (1+ξ) ≤ t * c ∧ t * c ≤ k * (1+2*ξ) := by
  let t := ⌈(k:ℝ)*(1+ξ)/c⌉₊
  have hl : k * (1+ξ) ≤ t*c := (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have hu : t*c < (k:ℝ)*(1+ξ)+c := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (show 0 ≤ (k:ℝ)*(1+ξ)/c by positivity)) hc
    rw [add_mul,div_mul_cancel₀ _ hc.ne',one_mul] at h
    exact h
  refine ⟨t,?_,hl,by linarith⟩
  have h : (L:ℝ)*c ≤ t*c :=
    calc
      _ ≤ L*B := by gcongr
      _ ≤ k := hk
      _ ≤ k*(1+ξ) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ _ := hl
  exact_mod_cast (le_of_mul_le_mul_right h hc)

theorem frequent [Nonempty (Fin K)] {r R : ℝ} (h : Fit N r) (hR : 0 ≤ R)
    (hgap : R < r) (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ t ≥ L, Cert.CodeAt N R ε t := by
  obtain ⟨B,hB,hfit⟩ := fit_uniform h (hR.trans_lt hgap)
  let ξ := (r-R)/(1+2*R)
  have hξ : 0 < ξ := div_pos (sub_pos.mpr hgap) (by positivity)
  have hg : (1+2*ξ)*R ≤ r-ξ := by
    have he : ξ*(1+2*R) = r-R := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max (L*B) (B/ξ))
  obtain ⟨hk₁,hk₂⟩ := max_lt_iff.mp hk
  have hk0 := lt_trans (div_pos hB hξ) hk₂
  obtain ⟨C,c,hc,hcB,hp,he,hs⟩ := hfit ξ hξ (ε/k) (div_pos hε hk0)
  obtain ⟨t,ht,hl,hu⟩ := repeat_length hξ hc hcB hk₁.le ((div_lt_iff₀ hξ).mp hk₂).le
  refine ⟨t,ht,C.fit (k:=k) ?_ ?_ ?_⟩
  · intro i
    apply le_of_mul_le_mul_right _ hc
    calc
      _ = t*c*R := by ring
      _ ≤ k*(1+2*ξ)*R := by gcongr
      _ = k*((1+2*ξ)*R) := by ring
      _ ≤ k*(c * logb 2 (Fintype.card (C.A i))) :=
        mul_le_mul_of_nonneg_left (hg.trans (hs i)) (by positivity)
      _ = _ := by ring
  · apply le_of_mul_le_mul_right _ hc
    rw [mul_assoc,mul_comm (logb _ _)]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hl
  · rw [mul_comm]
    exact (le_div_iff₀ hk0).mp hp

theorem fit_le {r : ℝ} (hd : Cert.Nonlocal N) (h : Fit N r) :
    r ≤ dagAsympCapacity N := by
  have h0 := NetworkCodingCapacityWellPosed.capacity_nonneg N hd
  by_contra! hlt
  obtain ⟨v,i,_⟩ := id hd
  letI : Nonempty (Fin K) := ⟨i⟩
  obtain ⟨R,hR,hr⟩ := exists_between hlt
  have h' := h0.trans hR.le
  exact lt_irrefl _ ((Cert.strict_capacity hd _).mpr
    (Cert.frequent_hit hR h' (frequent h h' hr)))

end Scaling

open Lean in
run_cmd do
  for n in #[``Scaling.repeat_length, ``Scaling.frequent, ``Scaling.fit_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
