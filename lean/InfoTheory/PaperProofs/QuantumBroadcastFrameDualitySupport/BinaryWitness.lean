import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.OneUse
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BasisWitness

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
open Set Matrix Spectral TwoBasis
open scoped Classical Matrix ComplexConjugate
variable {d : ℕ} [NeZero d] (a : Bases (Fin 2) d)

lemma cross_eq (f : Fin 2 → Fin d) :
    Family.cross a.vec f = conj (((a.A 0)ᴴ * a.A 1) (f 0) (f 1)) *
      (((a.A 0)ᴴ * a.A 1) (f 0) (f 1)) := by
  simp [Family.cross,Family.columns,Matrix.mul_apply,vec,star_sum,mul_comm]

def Peak (μ : ℝ) :=
  (∀ i j, ∃ c ∈ Icc (0:ℝ) μ, conj (((a.A 0)ᴴ * a.A 1) i j) *
    (((a.A 0)ᴴ * a.A 1) i j) = (c:ℂ)) ∧
  (∃ i j, conj (((a.A 0)ᴴ * a.A 1) i j) * (((a.A 0)ᴴ * a.A 1) i j) = (μ:ℂ))

theorem gamma (c : CodingLaws a.channel) {μ : ℝ} (hm : μ ∈ Icc (0:ℝ) 1)
    (h : a.Peak μ) : Γ a.channel 1 = (Real.log 2 - g μ) / Real.log 2 := by
  have hv : (family a.channel).Pure a.vec := fun _ _ _ _ => rfl
  have hx : IsGreatest (family a.channel).scores (Real.log 2 - g μ) := by
    refine Family.binary_max _ hv hm ?_ ?_
    · intro f
      rw [a.cross_eq]
      exact h.1 _ _
    obtain ⟨i,j,hij⟩ := h.2
    refine ⟨![i,j],?_⟩
    rw [a.cross_eq]
    exact hij
  exact (one_use a.channel rfl c hx).csSup_eq

theorem separation (hd : 2 ≤ d) (hm : a.MUB)
    (c : CodingLaws a.channel) (k : MartonCoding a.channel)
    (b : Bounds) (hp : productLaw (X:=Fin 2 × Fin d))
    (hr : ∀ (A : Type) [Fintype A] (p : ProbDist A), RegisterLaws p) :
    Γ a.channel 1 < 1/(d:ℝ) ∧ 1/(d:ℝ) ≤ sSup (gaps a.channel) ∧
    marton a.channel ⊂ closure (region a.channel) := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hi : 1/(d:ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_iff₀ (by positivity : (0:ℝ)<d)).mpr (by linarith)⟩
  have he (x y : Fin d) : conj (((a.A 0)ᴴ * a.A 1) x y) *
      (((a.A 0)ᴴ * a.A 1) x y) = Complex.ofReal (1/(d:ℝ)) := by
    simpa using hm 0 1 (by decide) x y
  have hx := a.gamma c (Ioo_subset_Icc_self hi)
    ⟨fun x y => ⟨_,⟨hi.1.le,le_rfl⟩,he x y⟩,⟨0,0,he 0 0⟩⟩
  have hs : Γ a.channel 1 < 1/(d:ℝ) := by
    rw [hx,div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    exact strict hi
  have hw : gap a.channel ProbDist.uniform id a.memory = 1/(d:ℝ) := by
    rw [a.quantum_witness hm,Fintype.card_fin,Nat.cast_ofNat,InfoTheory.log2,
      div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))]
  refine ⟨hs,le_csSup (bounded_gaps c b) ⟨_,_,_,_,_,hw⟩,?_⟩
  refine strict_region c k b ProbDist.uniform id a.memory
      (m:=log2 d + Γ a.channel 1) ?_ ?_
  · rintro _ ⟨r,hx,rfl⟩
    exact marton_upper a.channel ⟨c.entropy,hp,bounded_gaps c b⟩ hr (b.output a.channel) hx
  rw [hw,a.output]
  exact add_lt_add_right hs _

open Lean in
run_cmd do
  for n in #[``cross_eq, ``gamma, ``separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
end
