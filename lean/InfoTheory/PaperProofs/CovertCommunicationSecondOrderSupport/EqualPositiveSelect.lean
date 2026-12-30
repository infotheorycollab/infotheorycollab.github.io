import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveBudget

/-! Theorem 3(1). Book selection conditional on a reserve for pruning and resolvability. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def FixedKeyMetric.exponent (g : FixedKeyMetric) (a : ℝ) :=
  match g with
  | .kl => 3/2-2*a
  | .test _ => 1-2*a

def equalPositiveReserve (g : FixedKeyMetric) (δ a C : ℝ) (w : ℕ) (N F : ProbDist Z) :=
  match g with
  | .kl =>
    ∃ T : ℝ, 0 < T ∧ klNats F N + equalPositiveCost a C w + T*(1/(w:ℝ)^10) < T ∧
      ∀ Q R : ProbDist Z, klNats R N ≤ T → finiteTV Q.pmf R.pmf ≤ 1/(w:ℝ)^10 →
        klNats Q N ≤ δ
  | .test m =>
    ∀ Q : ProbDist Z, finiteTV Q.pmf F.pmf ≤ 3*equalPositiveCost a C w + 1/(w:ℝ)^10 →
      m.allowed δ N Q

theorem equalPositive_select (B : DMC Bool Y) (W : DMC Bool Z)
    (hw : ∀ z, 0 < W.trans false z) (hv : 0 < binaryVariance W)
    {a : ℝ} (ha : a ≤ 1/4) (g : FixedKeyMetric) (ε δ : ℝ) :
    let D := klNats (dmcRow W true) (dmcRow W false)
    let V := binaryVariance W
    ∃ C > 0, ∃ H > 0, ∀ᶠ w : ℕ in atTop, ∀ n M K : ℕ, ∀ h : w ≤ n,
      0 < M → 0 < K → K * shellMLFailure B ε n w M ≤ 1/(w:ℝ)^10 → 1/√M ≤ 1/(w:ℝ)^10 →
      w*D + √((2*g.exponent a*V)*w*log w) + H*√w ≤ log ((K*M:ℕ):ℝ) →
      let N := iidDist (dmcRow W false) n
      let F := binaryShell (dmcRow W false) (dmcRow W true) h
      equalPositiveReserve g δ a C w N F →
      ∃ m : ℕ, (M:ℝ)-√M ≤ m ∧ m ≤ M ∧ fixedKeyMeasure B W ε n (g.allowed δ N) m K := by
  intro D V
  cases g with
  | kl =>
    obtain ⟨C,hC,H,hH,hcov⟩ := equalPositive_kl W hw hv ha
    refine ⟨C,hC,H,hH,?_⟩
    filter_upwards [hcov] with w hc n M K h hM hK hf hp hs N F hr
    obtain ⟨T,hT,hb,hh⟩ := hr
    have hcost := add_le_add (hc n (K*M) h (Nat.mul_pos hK hM) hs)
      (mul_le_mul_of_nonneg_left hf hT.le)
    obtain ⟨m,hm,hm',h1,h2,enc,dec,herr,R,hR,htv⟩ :=
      klBook_prune B W hw hM hK hT h (hcost.trans_lt hb)
    exact ⟨m,hm,hm',h1,h2,enc,dec,herr,hh _ R hR (htv.trans hp)⟩
  | test m =>
    obtain ⟨C,hC,H,hH,hcov⟩ := equalPositive_test W hw hv ha
    refine ⟨C,hC,H,hH,?_⟩
    filter_upwards [hcov,eventually_ge_atTop 2] with w hc hw' n M K h hM hK hf hp hs N F hr
    obtain ⟨T,hT⟩ := hc n (K*M) (Nat.mul_pos hK hM) hs
    obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr
      (show w ≤ (univ : Finset (Fin n)).card by simpa using h)
    let s : ShellWord n w := ⟨S,hS⟩
    have hw2 : (2:ℝ) ≤ w := by exact_mod_cast hw'
    have hfail := hf.trans (div_le_div_of_nonneg_left zero_le_one
      (by norm_num : (0:ℝ)<2) (hw2.trans (le_self_pow₀ (by linarith) (by decide))))
    obtain ⟨X,hX,htv⟩ := fixedKey_select B W h s hw hM hK hfail T
    obtain ⟨j,hj,hj',h1,h2,enc,dec,herr,htv'⟩ :=
      fixedKey_prune B W hM hK hX (F := F) (htv.trans
        (mul_le_mul_of_nonneg_left (hT s) (by norm_num)))
    exact ⟨j,hj,hj',h1,h2,enc,dec,herr,hr _ (htv'.trans (add_le_add le_rfl hp))⟩

end
open Lean in
run_cmd do
  for decl in [``FixedKeyMetric.exponent,
      ``equalPositiveReserve,
      ``equalPositive_select] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
