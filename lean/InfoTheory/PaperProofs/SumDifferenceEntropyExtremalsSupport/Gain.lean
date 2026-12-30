import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.PlusOverlap
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Lower
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def baseD (q : Weight) := F q + 2*q.val*(1-q.val)*log 2
def baseN (q : Weight) := 2*q.val*(1-q.val)*log 2 - binEnt (q.val^2)
def slope (q : Weight) := baseN q / baseD q
def gain (q : Weight) (R : GroupPMF G) :=
  (1-rho (spike q R)-slope q)*minus (spike q R)

theorem baseD_pos (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4) : 0 < baseD q := by
  have hl : 0 < -log q.val := by linarith [quarter_log h k,log_two_gt_d9]
  have hf := lt_of_lt_of_le (by positivity : 0 < q.val*(-log q.val)/10) (quarter_F q h k)
  have ht : 0 < 1-q.val := by linarith
  unfold baseD
  positivity

theorem gain_id (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4)
    {R : GroupPMF G} (hr : R.HasFiniteEntropy) (hz : R.pmf 0 = 0) :
    gain q R = hidden q R - slope q*q.val*(1-q.val)*R.entropy +
      (1-slope q)*(errorTerm q R (reflect R) - 2*q.val*(1-q.val)*(log 2-J R)) +
      q.val^2*((1-slope q)*minus R - plus R) := by
  have hd := (all_orders q h k hr hz).1
  have he : slope q * baseD q = baseN q := div_mul_cancel₀ _ (baseD_pos q h k).ne'
  obtain ⟨h₁,h₂,_,_⟩ := tail_decomposition q hr hz
  rw [gain,sub_mul,sub_mul,one_mul,rho,div_mul_cancel₀ _ hd.ne',h₂,h₁,hidden]
  unfold baseD baseN at he
  linarith only [he]

theorem gain_bounds (q : Weight) (h : 0 < q.val) (k : q.val ≤ 1/4)
    {R : GroupPMF G} (hr : R.HasFiniteEntropy) (hz : R.pmf 0 = 0)
    (hs : slope q ∈ Set.Icc 0 1) :
    gain q R ≤ hidden q R - slope q*q.val*(1-q.val)*R.entropy +
      errorTerm q R (reflect R) + q.val^2*R.entropy ∧
    (J R = log 2 → hidden q R - slope q*q.val*(1-q.val)*R.entropy -
      q.val^2*R.entropy ≤ gain q R) := by
  have hx := (error_bounds q hr (reflect_finite hr)).1
  have ht := sub_nonneg.mpr hs.2
  have hp := sub_nonneg.mpr (entropy_conv_ge_left R R hr hr)
  have ha := minus_nonneg hr
  have hb : minus R ≤ R.entropy := increment_top false hr
  have h₀ : 0 ≤ 2*q.val*(1-q.val)*(log 2-J R) :=
    mul_nonneg (by nlinarith) (sub_nonneg.mpr (J_bounds hr).2)
  rw [gain_id q h k hr hz]
  constructor
  · have hu : (1-slope q)*minus R - plus R ≤ R.entropy := by
      change 0 ≤ plus R at hp
      linarith only [hp,hb,mul_nonneg hs.1 ha]
    linarith only [mul_nonneg hs.1 hx,mul_nonneg ht h₀,mul_le_mul_of_nonneg_left hu (sq_nonneg q.val)]
  intro he
  rw [he]
  linarith only [mul_nonneg ht hx,mul_nonneg (sq_nonneg q.val) (mul_nonneg ht ha),
    mul_le_mul_of_nonneg_left (plus_le hr) (sq_nonneg q.val)]

open Lean in
run_cmd do
  for n in #[``baseD, ``baseN, ``slope, ``gain, ``baseD_pos, ``gain_id, ``gain_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
