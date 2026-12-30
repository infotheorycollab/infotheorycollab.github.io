import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.System

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace ShiftCover

/-- Lists missing some point can be encoded by the missed point and a
list of displacements in the complement of the support. -/
lemma finite {X : Type} [Fintype X] [AddCommGroup X] (S : Finset X)
    {l : ℕ} (h : Fintype.card X * (Fintype.card X - S.card)^l < Fintype.card X ^ l) :
    ∃ a : Fin l → X, ∀ w : X, ∃ i, w - a i ∈ S := by
  classical
  by_contra! hn
  choose w hw using hn
  let D := univ \ S
  let code (a : Fin l → X) : X × (Fin l → D) :=
    (w a, fun i => ⟨w a - a i, mem_sdiff.mpr ⟨mem_univ _,hw a i⟩⟩)
  have hin : Function.Injective code := by
    intro a b hab
    have he : w a = w b := congrArg Prod.fst hab
    funext i
    have e : w a - a i = w b - b i := congrArg (fun p : X × (Fin l → D) => (p.2 i).val) hab
    rw [he] at e
    simpa using congrArg (fun z => w b - z) e
  have hc := Fintype.card_le_of_injective code hin
  have hd : Fintype.card D = Fintype.card X - S.card := by
    rw [Fintype.card_coe, show D = univ \ S from rfl, card_sdiff_of_subset (subset_univ _),card_univ]
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,hd] at hc
  exact h.not_ge hc

def size (n s : ℕ) := ⌈(n:ℝ) / s * log n⌉₊ + 1

lemma threshold {n s : ℕ} (hs : 0 < s) (hn : s ≤ n) :
    n * (n-s)^size n s < n ^ size n s := by
  let l := size n s
  have h0 : 0 < (n:ℝ) := by exact_mod_cast hs.trans_le hn
  have h1 : 0 < (s:ℝ) := by exact_mod_cast hs
  have h2 : (s:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (n:ℝ) / s * log n < l := by
    unfold l size
    push_cast
    exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have h4 : log (n:ℝ) + (l:ℝ) * (-(s:ℝ)/n) < 0 := by
    field_simp at h3 ⊢
    linarith
  have he : ((n:ℝ)-s)/n ≤ exp (-(s:ℝ)/n) := by
    rw [sub_div,div_self h0.ne',neg_div]
    linarith [Real.add_one_le_exp (-((s:ℝ)/n))]
  have ht : (n:ℝ)*(((n:ℝ)-s)/n)^l < 1 := by
    calc
      _ ≤ (n:ℝ)*exp (-(s:ℝ)/n)^l :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr h2) h0.le) he l) h0.le
      _ = exp (log n + (l:ℝ)*(-(s:ℝ)/n)) := by rw [Real.exp_add,Real.exp_log h0,Real.exp_nat_mul]
      _ < 1 := Real.exp_lt_one_iff.mpr h4
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos h0 l),one_mul] at ht
  have ht' : (n:ℝ) * ((n-s:ℕ):ℝ)^l < (n:ℝ)^l := by rwa [Nat.cast_sub hn]
  exact_mod_cast ht'

theorem cover {X : Type} [Fintype X] [AddCommGroup X] {S : Finset X} (h : S.Nonempty) :
    ∃ a : Fin (size (Fintype.card X) S.card) → X, ∀ w : X, ∃ i, w - a i ∈ S :=
  finite S (threshold (card_pos.mpr h) (card_le_univ _))

/-- The log overhead over the dependence defect grows only doubly
logarithmically in the product alphabet size. -/
theorem overhead {n s : ℕ} (hs : 0 < s) (hn : s ≤ n) :
    log2 (size n s) ≤ log2 n - log2 s + log2 (log n + 2) := by
  have h0 : (1:ℝ) ≤ n := by exact_mod_cast hs.trans_le hn
  have h1 : 0 < (s:ℝ) := by exact_mod_cast hs
  have h2 : (s:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h3 : 1 ≤ (n:ℝ) / s := (one_le_div h1).mpr h2
  have h4 := Real.log_nonneg h0
  have h5 : 0 < (size n s:ℝ) := by unfold size; positivity
  have h6 : (size n s:ℝ) ≤ (n:ℝ)/s * (log n + 2) := by
    unfold size
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)/s * log n by positivity)]
  have h7 := Real.log_le_log h5 h6
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div hp.ne' h1.ne'] at h7
  unfold log2
  rw [← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right h7 (Real.log_pos one_lt_two).le

end ShiftCover

open Lean in
run_cmd do
  for n in #[``ShiftCover.cover, ``ShiftCover.overhead] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
