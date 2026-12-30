import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Deficit
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Leak
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

open IC
variable {w : Label n → ℕ} {hw : ∀ l, 0 < w l}
  {r : ℝ} {x : Space (countLabels n + 1)}

variable {D : ℕ} {g : Space n}

def direct (n : ℕ) : Signals n (countLabels n) where
  S A := {sid A}
  X l := {number n l}

lemma direct_obs (A : Finset (Label n)) : (direct n).obs A = listed A := by
  ext i
  simp [Signals.obs,direct,listed,mem_biUnion,eq_comm]

def conditional (D : ℕ) (x : Space (countLabels n + 1)) : Space (countLabels n) :=
  (D:ℝ)⁻¹ • after x

lemma determined (hf : (ic w hw).feasible x r) {l : Label n}
    {A : Finset (Label n)} (h : want l A) :
    extra (conditional (n:=n) D x) {number n l} ((direct n).obs A) = 0 := by
  have he : after x (insert (number n l) (listed A)) = after x (listed A) :=
    hf.2.2.2.2 _ (request_mem w hw h)
  simp [extra,conditional,direct_obs,he]

lemma direct_readable (hf : (ic w hw).feasible x r)
    (hex : ∀ i, before x {i} = ((ic w hw).w i:ℝ)*r)
    (hD : 0 < D) (hd : ∀ l, (w l:ℝ) = D*weight g l) :
    (direct n).Readable (conditional (n:=n) D x) g := by
  have hd' : (0:ℝ) < D := by exact_mod_cast hD
  refine ⟨StrictLinearIipUndecidability.almostEntropic_smul (after_ae hf.1) (by positivity),
    ?_,fun s => determined hf (.localMap s),fun p => determined hf (.request p)⟩
  intro s
  have he : before x {number n (sig s)} = (w (sig s):ℝ)*r := by
    rw [hex]
    simp [ic]
  have hb := (after_le hf.1 _).trans_eq he
  have hs := mul_le_mul_of_nonneg_left (rate_le_one hf)
    (show (0:ℝ) ≤ w (sig s) by positivity)
  rw [mul_one,hd] at hs
  change (D:ℝ)⁻¹ * after x {number n (sig s)} ≤ cost g s
  rw [inv_mul_le_iff₀ hd']
  rw [hd] at hb
  exact hb.trans hs

lemma direct_pair (hf : (ic w hw).feasible x r)
    (hD : 0 < D) (hd : ∀ l, (w l:ℝ) = D*weight g l) {A B : Part n} (hne : A ≠ B) :
    g A.val*r - (1-r)*total g ≤
      extra (conditional (n:=n) D x) ((direct n).S A) ((direct n).S B) := by
  have he := leak_pair hf hne
  rw [hd,bandwidth_eq hd] at he
  have hpos : (0:ℝ) < D := by exact_mod_cast hD
  change _ ≤ (D:ℝ)⁻¹ * after x ({sid A} ∪ {sid B}) - (D:ℝ)⁻¹ * after x {sid B}
  rw [← mul_sub,le_inv_mul_iff₀ hpos]
  change (D:ℝ) * g A.val*r - _ ≤ after x ({sid A} ∪ {sid B}) - after x {sid B} at he
  linarith

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.direct_obs, ``Gadget.determined, ``Gadget.direct_readable, ``Gadget.direct_pair] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
