import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ExactPack
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Floors
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {V K t M b k m : ℕ} {N : MultiSourceDAG V K}

def NonlocalDemand (N : MultiSourceDAG V K) :=
  ∃ v i, N.dem v i = true ∧ N.src i ≠ v

def finiteRates (N : MultiSourceDAG V K) : Set ℝ :=
  {r | ∃ b M : ℕ, 0 < b ∧ 0 < M ∧ Exact N b M ∧ r = log2 M / b}

theorem zero_bdd (h : NonlocalDemand N) :
    BddAbove {r | IsZeroErrorAchievable N r} :=
  (bddAbove_achievable N h).mono fun _ hr => zeroError_implies_asymp N hr

theorem Exact.achieve (h : Exact N b M) (hb : 0 < b) (hM : 0 < M)
    {R : ℝ} (hn : 0 ≤ R) (hr : R < log2 M / b) : IsZeroErrorAchievable N R := by
  obtain ⟨L,hL,hf⟩ := msg_fit hb hM hr
  exact ⟨hn,L,hL,fun t ht => h.repeat_code hM (msg_pos t R)
    (Nat.mul_div_le t b) (hf t ht)⟩

theorem finite_rate_le (h : NonlocalDemand N) {r : ℝ}
    (hr : r ∈ finiteRates N) : r ≤ dagZeroErrorCapacity N := by
  obtain ⟨t,M,ht,hM,hx,rfl⟩ := hr
  by_contra! hlt
  obtain ⟨R,hc,hr⟩ := exists_between hlt
  have hn := ((well_posed N h).2.2.1.trans hc.le)
  exact hc.not_ge (le_csSup (zero_bdd h) (hx.achieve ht hM hn hr))

theorem rate_witness {r : ℝ} (hr : r < dagZeroErrorCapacity N) :
    ∃ s ∈ finiteRates N, r < s := by
  obtain ⟨R,hR,hrR⟩ := exists_lt_of_lt_csSup
    (show {s | IsZeroErrorAchievable N s}.Nonempty from ⟨0,zero_zeroError_achievable N⟩) hr
  obtain ⟨_,L,hL,hx⟩ := hR
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (R-r))
  let t := k+L
  have ht : 0 < t := by unfold t; omega
  have hkt : (k:ℝ) ≤ t := by exact_mod_cast (show k ≤ t by unfold t; omega)
  have hg := (div_lt_iff₀ (sub_pos.mpr hrR)).mp (hk.trans_le hkt)
  refine ⟨_,⟨t,msgCount t R,ht,msg_pos t R,hx t (Nat.le_add_left _ _),rfl⟩,?_⟩
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < t)]
  nlinarith [msg_lower t R]

theorem finite_rate_formula (h : NonlocalDemand N) :
    dagZeroErrorCapacity N = sSup (finiteRates N) := by
  have hn := (well_posed N h).2.2.1
  have hb : dagZeroErrorCapacity N ∈ upperBounds (finiteRates N) :=
    fun _ hr => finite_rate_le h hr
  obtain ⟨a,ha,_⟩ := rate_witness (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) hn)
  apply le_antisymm _ (csSup_le ⟨a,ha⟩ hb)
  by_contra! hlt
  obtain ⟨s,hs,hg⟩ := rate_witness hlt
  exact hg.not_ge (le_csSup ⟨_,hb⟩ hs)

open Lean in
run_cmd do
  for n in #[``NonlocalDemand, ``finiteRates, ``zero_bdd, ``Exact.achieve, ``finite_rate_le, ``rate_witness, ``finite_rate_formula] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
