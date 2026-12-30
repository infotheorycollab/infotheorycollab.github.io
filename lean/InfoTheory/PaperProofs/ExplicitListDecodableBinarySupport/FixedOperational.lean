import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedAchieve

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {F : Type} [Field F] [Fintype F] {m : ℕ}
    (A : BitSubspace m) (e : F ≃ A)

def rates (p : ℝ) : Set ℝ :=
  {r | ∃ (C : (N : ℕ) → Finset (Fin N → F)) (L : ℕ → ℕ),
    (∀ N, 0 < (C N).card) ∧ (∀ N, 0 < L N) ∧
    (∀ N, listBound (C N) (encode A e) p (L N)) ∧
    Tendsto (fun N => log (L N) / (N:ℝ)) atTop (𝓝 0) ∧
    limsup (fun N => rate m N (C N).card) atTop = r}

lemma zero_rate (p : ℝ) : 0 ∈ rates A e p := by
  refine ⟨fun _ => {0},fun _ => 1,fun _ => by simp,fun _ => by simp,?_,?_,?_⟩
  · intro N y
    exact (Finset.card_filter_le _ _).trans (by simp)
  · simp
  · simp [rate]

lemma low_rate (hm : 0 < m) {p R : ℝ} (hp : 0 ≤ p) (hR : 0 < R)
    (hr : R < capacity A p) : R ∈ rates A e p := by
  obtain ⟨L,hL,B,hb,ht⟩ := fixed_achieve A e hm hp hR hr
  refine ⟨fun N => words (B N),fun _ => L,?_,fun _ => hL,hb,?_,ht.limsup_eq⟩
  · intro N; rw [words_card]; positivity
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- The sharp operational capacity, even with arbitrary nonlinear outer codes. -/
theorem operational (hm : 0 < m) {p : ℝ} (hp : 0 < p) :
    IsLUB (rates A e p) (capacity A p) := by
  constructor
  · rintro _ ⟨C,L,hc,hl,hb,hs,rfl⟩
    have := ln2
    refine le_of_forall_pos_le_add fun ε hε =>
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x:=0) ?_)
        (fixed_converse A e hm hp hc hl hb hs ε hε)
    intro N
    exact div_nonneg (log_nonneg (by exact_mod_cast hc N)) (by positivity)
  · intro b hb
    by_contra! he
    have h0 : 0 ≤ b := hb (zero_rate A e p)
    obtain ⟨R,hR,hr⟩ := exists_between he
    exact hR.not_ge (hb (low_rate A e hm hp.le (h0.trans_lt hR) hr))


open Lean in
run_cmd do
  for n in #[``zero_rate, ``low_rate, ``operational] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
