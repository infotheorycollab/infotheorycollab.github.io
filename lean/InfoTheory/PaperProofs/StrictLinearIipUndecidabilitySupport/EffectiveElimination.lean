import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Elimination

/-! A primitive recursive test for the existence of real solutions. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace FM

theorem prim_coeff : Primrec₂ coeff := by
  change Primrec (fun x : ℕ × List IntegerTerm => coeff x.1 x.2)
  let A := (ℕ × List IntegerTerm) × IntegerTerm × SignedCode
  have hmask : Primrec (fun x : A => x.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hf : Primrec₂ (fun (x : ℕ × List IntegerTerm) (p : IntegerTerm × SignedCode) =>
      if p.1.1 = x.1 then p.1.2.add p.2 else p.2) :=
    (Primrec.ite (Primrec.eq.comp hmask (Primrec.fst.comp Primrec.fst))
      (SignedCode.prim_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.snd (Primrec.const (0, 0)) hf

theorem prim_scaleTerms : Primrec₂ scaleTerms := by
  change Primrec (fun x : ℕ × List IntegerTerm => scaleTerms x.1 x.2)
  exact Primrec.list_map Primrec.snd ((Primrec.fst.comp Primrec.snd).pair
    (SignedCode.prim_scale.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd))).to₂

variable {α : Type} [Primcodable α]

theorem prim_pairs {k : α → ℕ} {r s : α → Row} (hk : Primrec k) (hr : Primrec r)
    (hs : Primrec s) : Primrec (fun x => pairs (k x) (r x) (s x)) := by
  have ha := prim_coeff.comp hk (Primrec.snd.comp hr)
  have hb := prim_coeff.comp hk (Primrec.snd.comp hs)
  have hm := Primrec.nat_sub.comp (Primrec.snd.comp hb) (Primrec.fst.comp hb)
  have hn := Primrec.nat_sub.comp (Primrec.fst.comp ha) (Primrec.snd.comp ha)
  have hcomb : Primrec (fun x => combine (k x) (r x) (s x)) :=
    (SignedCode.prim_add.comp (SignedCode.prim_scale.comp hm (Primrec.fst.comp hr))
      (SignedCode.prim_scale.comp hn (Primrec.fst.comp hs))).pair
        (Primrec.list_append.comp (prim_scaleTerms.comp hm (Primrec.snd.comp hr))
          (prim_scaleTerms.comp hn (Primrec.snd.comp hs)))
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp ha) (Primrec.snd.comp ha))
    (Primrec.list_cons.comp hr (Primrec.const []))
    (Primrec.ite ((Primrec.nat_lt.comp (Primrec.snd.comp ha) (Primrec.fst.comp ha)).and
      (Primrec.nat_lt.comp (Primrec.fst.comp hb) (Primrec.snd.comp hb)))
      (Primrec.list_cons.comp hcomb (Primrec.const [])) (Primrec.const []))

theorem prim_project : Primrec₂ project := by
  change Primrec (fun x : ℕ × List Row => project x.1 x.2)
  have h : Primrec₂ (fun (x : (ℕ × List Row) × Row) (s : Row) => pairs x.1.1 x.2 s) :=
    (prim_pairs (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.list_flatMap Primrec.snd
    (Primrec.list_flatMap (Primrec.snd.comp Primrec.fst) h).to₂

def eliminate (k : ℕ) (rs : List Row) : List Row := (List.range k).foldr project rs

def test (k : ℕ) (rs : List Row) : Bool :=
  (eliminate k rs).all fun r => decide (r.1.2 ≤ r.1.1)

theorem prim_test : Primrec₂ test := by
  have h : Primrec (fun x : ℕ × List Row => eliminate x.1 x.2) :=
    Primrec.list_foldr (Primrec.list_range.comp Primrec.fst) Primrec.snd
      (prim_project.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_all h (Primrec.nat_le.decide.comp
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).to₂).to₂

theorem test_iff (k : ℕ) (rs : List Row) : test k rs = true ↔ Feasible k rs := by
  induction k generalizing rs with
  | zero =>
    have h (r : Row) (x : ℕ → ℝ) : 0 ≤ eval 0 x r ↔ r.1.2 ≤ r.1.1 := by
      simp [eval, SignedCode.value, sub_nonneg]
    simp [test, eliminate, Feasible, h]
  | succ k ih =>
    rw [← feasible_project, ← ih]
    simp [test, eliminate, List.range_succ]

end FM
end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.prim_test,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.test_iff] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
