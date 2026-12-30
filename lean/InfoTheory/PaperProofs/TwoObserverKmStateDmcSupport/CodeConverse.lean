import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Operational
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.OuterClosed
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Encode

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer InfoTheory.Problems.TwoObserverDmcCapacity
namespace Frontier
open Coupling
variable {G : Type} [Fintype G] [AddCommGroup G] {n M K L : ℕ}

theorem code_constraint (ν : ProbDist G) (hc : 2 ≤ Fintype.card G) (hn : 0 < n)
    [NeZero M] [NeZero K] [NeZero L] (enc : Fin M → Word G n)
    (u : Word G n → Fin K) (v : Word (G × G) n → Fin L) (dec : Fin K × Fin L → Fin M) :
    let e := 1 + twoObserverAvgError (km ν) n M K L enc u v dec * log2 M
    ∃ r, (log2 M - e)/n ≤ r ∧
      ∃ z ∈ hull ν, z.1 ≤ (log2 K + e)/n + penalty (Fintype.card G) r ∧
      z.2 ≤ log2 L/n - (log2 M-e)/n + penalty (Fintype.card G) r := by
  intro e
  let μ := (ProbDist.uniform : ProbDist (Fin M))
  let X := μ.map enc
  let N := iidDist ν n
  let R := sampleLaw μ N
  let Y := received enc u v
  let J := joint X N
  let v' := fun z : Side G n => unzipObs v (z.1,z.2-z.1)
  let E := given J xval (pair (u ∘ sval) (v' ∘ Prod.snd))
  have he := encode μ N enc u (unzipObs v)
  have hf : log2 M - e ≤ info R input Y := by
    have h := fano R input Y dec
    rw [message_entropy,Fintype.card_fin,← error_identity] at h
    rw [show log2 M - e = log2 M - 1 -
      twoObserverAvgError (km ν) n M K L enc u v dec * log2 M by unfold e;ring]
    exact h
  have h₁ : E ≤ e := by
    have h : E ≤ given R input Y := he.1
    rw [info_eq,message_entropy,Fintype.card_fin] at hf
    linarith
  have h₂ : log2 M - e ≤ shannonEntropy X - E := hf.trans he.2
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨shannonEntropy X / n,div_le_div_of_nonneg_right
    (h₂.trans (sub_le_self _ (given_nonneg J _ _))) hn'.le,?_⟩
  obtain ⟨z,hz,hx,hy⟩ := finite_converse X ν u v' hn hc
  rw [Fintype.card_fin] at hx hy
  refine ⟨z,hz,hx.trans (add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl h₁) hn'.le)
    le_rfl),hy.trans (add_le_add ?_ le_rfl)⟩
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hn'.le
  change log2 L - shannonEntropy X + E ≤ _
  linarith

theorem code_slack (ν : ProbDist G) (hc : 2 ≤ Fintype.card G) (hn : 0 < n)
    [NeZero M] [NeZero K] [NeZero L] (enc : Fin M → Word G n)
    (u : Word G n → Fin K) (v : Word (G × G) n → Fin L) (dec : Fin K × Fin L → Fin M)
    {ε r a b : ℝ} (he : 0 < ε) (hn' : 3 ≤ (n:ℝ)*ε)
    (hp : twoObserverAvgError (km ν) n M K L enc u v dec ≤ ε)
    (hm : n*r-2 ≤ log2 M ∧ log2 M ≤ n*r)
    (hk : log2 K ≤ n*(a+ε)) (hl : log2 L ≤ n*(b+ε)) :
    constraint ν (r-ε*(1+r)) (a+ε*(3+r)) (b+ε) := by
  have hM : 0 ≤ log2 M := by
    exact div_nonneg (Real.log_nonneg
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M) : 1 ≤ M)))
      (Real.log_pos one_lt_two).le
  have hh := mul_le_mul hp hm.2 hM he.le
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  let e := 1 + twoObserverAvgError (km ν) n M K L enc u v dec * log2 M
  have h₁ : r-ε*(1+r) ≤ (log2 M - e)/n := by
    rw [le_div_iff₀ hn₀]
    unfold e
    linarith only [hh,hm.1,hn']
  have h₂ : (log2 K + e)/n ≤ a+ε*(3+r) := by
    rw [div_le_iff₀ hn₀]
    unfold e
    linarith only [hh,hk,hn']
  obtain ⟨t,ht,z,hz,hx,hy⟩ := code_constraint ν hc hn enc u v dec
  have hb := penalty_antitone hc (h₁.trans ht)
  have h₃ : log2 L/n ≤ b+ε := (div_le_iff₀ hn₀).mpr (by linarith)
  exact ⟨z,hz,hx.trans (add_le_add h₂ hb),hy.trans (add_le_add (sub_le_sub h₃ h₁) hb)⟩

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.code_constraint, ``Frontier.code_slack] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
