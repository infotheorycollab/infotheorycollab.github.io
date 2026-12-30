import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.EelPadding
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupCompact
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Capping

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace System
variable {n : ℕ} (D : System n) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (he : D.edges.Nonempty)

theorem eel_bound : (D.eel hp hq he).outer ≤ 1 := by
  let I := D.eel hp hq he
  exact csSup_le ⟨_,I.zero_to_outer I.zero_mem⟩ fun _ ⟨_,_,hh⟩ => eel_le_one hh

/-- At exact rate one the EEL index instance detects the closure-first
network outer bound, independently of the order of closure for YYZ. -/
theorem eel_identity (d : Density n) (d' : Density (n+1)) (hd : ∃ i, D.nonlocal i) :
    (D.eel hp hq he).zero ≤ 1 ∧ ((D.eel hp hq he).zero = 1 ↔
      ∃ x ∈ D.outer, D.positiveRank x ((p:ℝ)/q)) := by
  let I := D.eel hp hq he
  have hb : BddAbove I.outerRates := ⟨1,fun _ ⟨_,_,hh⟩ => eel_le_one hh⟩
  have hu := D.eel_bound hp hq he
  rw [IC.zero_eq_outer _ d']
  refine ⟨hu,?_,?_⟩
  · intro h
    obtain ⟨x,hx⟩ := I.outer_attained hb
    rw [show I.outer = 1 from h] at hx
    exact eel_extract hx
  rintro ⟨x,hx,hf⟩
  obtain ⟨g,hg⟩ := cap_sources (Set.Subset.refl _) (stable_outer D) hd hx hf
  apply le_antisymm hu
  exact le_csSup hb (I.zero_to_outer (eel_construct d hp hq he hg.1 hg.2.2 hg.2.1))

def outerRates (D : System n) := {r | ∃ x ∈ D.outer, D.positiveRank x r}

lemma outer_threshold (hd : ∃ i, D.nonlocal i) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ D.outerRates ↔ t ≤ sSup D.outerRates := by
  obtain ⟨z,hz,hm⟩ := uncapped_maximum (Set.Subset.refl _) D.outer_cone (stable_outer D) hd
  change IsGreatest D.outerRates z.2 at hm
  rw [hm.csSup_eq]
  refine ⟨fun ht' => hm.2 ht',fun hle => ?_⟩
  exact ⟨z.1,hz.1,hz.2.1.1,ht,fun i hi => hle.trans (hz.2.1.2.2.1 i hi),hz.2.1.2.2.2⟩

theorem eel_exact (d : Density n) (d' : Density (n+1)) (hd : ∃ i, D.nonlocal i) :
    (D.eel hp hq he).zero = 1 ↔ (p:ℝ)/q ≤ sSup D.outerRates :=
  (D.eel_identity hp hq he d d' hd).2.trans (D.outer_threshold hd (by positivity))


lemma rational_separation {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ a < (p:ℝ)/q ∧ (p:ℝ)/q < b := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hab)
  let q := k+1
  have hq : 0 < (q:ℝ) := by unfold q; positivity
  have hd : 1 < (b-a)*q := (div_lt_iff₀ hq).mp (by simpa [q] using hk)
  refine ⟨⌊a*q⌋₊+1,q,Nat.succ_pos _,Nat.succ_pos _,?_,?_⟩
  · rw [lt_div_iff₀ hq,Nat.cast_add ⌊a*q⌋₊ 1,Nat.cast_one]
    exact Nat.lt_floor_add_one (a * q)
  rw [div_lt_iff₀ hq,Nat.cast_add ⌊a*q⌋₊ 1,Nat.cast_one]
  linarith [Nat.floor_le (show 0 ≤ a*q by positivity)]

theorem eel_all_rates (d : Density n) (d' : Density (n+1)) (hd : ∃ i, D.nonlocal i)
    (a : ℝ) (ha : 0 ≤ a) :
    (∀ p q : ℕ, ∀ hp : 0 < p, ∀ hq : 0 < q,
      (D.eel hp hq he).zero = 1 ↔ (p:ℝ)/q ≤ a) ↔ sSup D.outerRates = a := by
  have ho : 0 ≤ sSup D.outerRates := by
    apply (D.outer_threshold hd le_rfl).mp
    exact ⟨0,D.outer_cone.zero,by simp [positiveRank,decoded]⟩
  constructor
  · intro h
    have t (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :=
      (D.eel_exact hp hq he d d' hd).symm.trans (h p q hp hq)
    rcases lt_trichotomy (sSup D.outerRates) a with e|e|e
    · obtain ⟨p,q,hp,hq,h1,h2⟩ := rational_separation ho e
      exact False.elim (h1.not_ge ((t p q hp hq).mpr h2.le))
    · exact e
    obtain ⟨p,q,hp,hq,h1,h2⟩ := rational_separation ha e
    exact False.elim (h1.not_ge ((t p q hp hq).mp h2.le))
  intro h p q hp hq
  rw [D.eel_exact hp hq he d d' hd,h]

end System

open Lean in
run_cmd do
  for n in #[``System.eel_identity, ``System.eel_exact, ``System.eel_all_rates] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
