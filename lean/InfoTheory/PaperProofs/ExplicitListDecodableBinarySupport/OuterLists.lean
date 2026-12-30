import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterTuple

/-! A simultaneous list-recovery bound. Since q is at most square-root in
block count, even a union over the full powerset alphabet is affordable. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Finset
open scoped Classical

variable {Ω U A I : Type} [Fintype Ω] [Fintype U] [Fintype A] [Fintype I] [DecidableEq I]
    [AddCommGroup Ω] [AddCommGroup A] {d L : ℕ}

def risk (q N M d ℓ g : ℕ) := (2:ℝ)^(q*N)*(M*frac q N ℓ g)^d

lemma risk_nonneg (q N M d ℓ g : ℕ) : 0 ≤ risk q N M d ℓ g := by unfold risk frac; positivity

theorem list_risk {G : Ω → U → I → A} (h : Trial G d L) (ℓ g : ℕ) :
    count (fun w => ¬Pass.admissible (G w) ℓ g L) ≤
      Fintype.card Ω*risk (Fintype.card A) (Fintype.card I) (Fintype.card U) d ℓ g := by
  let E (S : I → Finset A) (w : Ω) := (∀ i, (S i).card ≤ ℓ) ∧
    L < (univ.filter (fun x => g ≤ Pass.agree (G w x) S)).card
  have he (w : Ω) (hw : ¬Pass.admissible (G w) ℓ g L) : ∃ S, E S w := by
    unfold Pass.admissible at hw
    push Not at hw
    exact hw
  let B := (Fintype.card Ω:ℝ)*(Fintype.card U * frac (Fintype.card A) (Fintype.card I) ℓ g)^d
  have hh (S : I → Finset A) : count (E S) ≤ B := by
    by_cases hs : ∀ i, (S i).card ≤ ℓ
    · have ht := tuple_cost h (fun x => g ≤ Pass.agree x S)
      refine (count_mono (P:=E S) (Q:=fun w =>
        L < (univ.filter (fun x => g ≤ Pass.agree (G w x) S)).card)
        (fun _ hh => hh.2)).trans ?_
      refine le_trans ?_ (ht.trans ?_)
      · apply count_mono; intro w hw; convert! hw using 1; congr 3
      have := count_nonneg (fun x => g ≤ Pass.agree x S)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (ambient S hs g) (Nat.cast_nonneg _)) d) (Nat.cast_nonneg _)
    · have hz : count (E S) = 0 := by simp [E,count,hs]
      rw [hz];unfold B frac;positivity
  have hu := ((count_mono he).trans (count_union E)).trans (sum_le_sum (s:=univ) (fun S _ => hh S))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_finset,← pow_mul,Nat.cast_pow,
    Nat.cast_ofNat] at hu
  exact hu.trans_eq (by unfold B risk;ring)

lemma multi_risk {T : Type} [Fintype T] {G : Ω → U → I → A} (h : Trial G d L)
    (ℓ g : T → ℕ) {ε : ℝ}
    (he : ∀ t, risk (Fintype.card A) (Fintype.card I) (Fintype.card U) d (ℓ t) (g t) ≤ ε) :
    count (fun w => ∃ t, ¬Pass.admissible (G w) (ℓ t) (g t) L) ≤
    Fintype.card Ω*(Fintype.card T*ε) := by
  have hi (t : T) := (list_risk h (ℓ t) (g t)).trans
    (mul_le_mul_of_nonneg_left (he t) (Nat.cast_nonneg _))
  exact ((count_union (fun t w => ¬Pass.admissible (G w) (ℓ t) (g t) L)).trans
    (sum_le_sum (s:=univ) fun t _ => hi t)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_univ];ring)

open Lean in
run_cmd do
  for n in #[``risk, ``risk_nonneg, ``list_risk, ``multi_risk] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
