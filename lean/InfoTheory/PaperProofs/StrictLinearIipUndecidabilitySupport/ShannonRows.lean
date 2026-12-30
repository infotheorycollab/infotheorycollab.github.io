import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.EffectiveElimination

/-! Uniform sparse constraints for the full polymatroid cone, in bit-mask order. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace FM

open InfoTheory.Problems.LinearInformationInequalityDecidability

private theorem prim_pow : Primrec (fun n : ℕ => 2 ^ n) :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id

private theorem prim_bit : Primrec₂ Nat.testBit :=
  (Primrec.eq.decide.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.fst (prim_pow.comp Primrec.snd))
    (Primrec.const 2)) (Primrec.const 1)).to₂.of_eq fun _ _ =>
      Nat.testBit_eq_decide_div_mod_eq.symm

private theorem sum_bits (m n : ℕ) :
    ((List.range n).map fun i => if m.testBit i then 2 ^ i else 0).sum = m % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, pow_succ, Nat.mod_mul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h|h <;> simp [h]

variable {α : Type} [Primcodable α]

private theorem prim_low {n f : α → ℕ} (hn : Primrec n)
    (hf : Primrec₂ (fun a i => (f a).testBit i)) :
    Primrec fun a => f a % 2 ^ n a := by
  have h : Primrec₂ (fun a i => if (f a).testBit i then 2 ^ i else 0) :=
    (Primrec.ite (Primrec.eq.comp hf (Primrec.const true))
      (prim_pow.comp Primrec.snd) (Primrec.const 0)).to₂
  exact (Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp hn) h)).of_eq
    fun _ => sum_bits _ _

def joinMask (n a b : ℕ) : ℕ := (a ||| b) % 2 ^ n
def meetMask (n a b : ℕ) : ℕ := (a &&& b) % 2 ^ n

theorem mask_join (n a b : ℕ) :
    maskSubset n (joinMask n a b) = maskSubset n a ∪ maskSubset n b := by
  ext i
  simp [maskSubset, joinMask]

theorem mask_meet (n a b : ℕ) :
    maskSubset n (meetMask n a b) = maskSubset n a ∩ maskSubset n b := by
  ext i
  simp [maskSubset, meetMask]

def pairRows (n a b : ℕ) : List Row :=
  [((0, 0), [(joinMask n a b, 1, 0), (a, 0, 1)]),
   ((0, 0), [(a, 1, 0), (b, 1, 0), (joinMask n a b, 0, 1), (meetMask n a b, 0, 1)])]

def shannonRows (n : ℕ) : List Row :=
  ((0, 0), [(0, 1, 0)]) :: ((0, 0), [(0, 0, 1)]) ::
    (List.range (2 ^ n)).flatMap fun a => (List.range (2 ^ n)).flatMap fun b => pairRows n a b

private theorem prim_pairRows {n a b : α → ℕ} (hn : Primrec n) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun x => pairRows (n x) (a x) (b x) := by
  have h₁ := prim_bit.comp (ha.comp Primrec.fst) (Primrec.snd (β := ℕ))
  have h₂ := prim_bit.comp (hb.comp Primrec.fst) (Primrec.snd (β := ℕ))
  have hj : Primrec (fun x => joinMask (n x) (a x) (b x)) :=
    prim_low (f := fun x => a x ||| b x) hn
      ((Primrec.or.comp h₁ h₂).to₂.of_eq fun _ _ => (Nat.testBit_or _ _ _).symm)
  have hm : Primrec (fun x => meetMask (n x) (a x) (b x)) :=
    prim_low (f := fun x => a x &&& b x) hn
      ((Primrec.and.comp h₁ h₂).to₂.of_eq fun _ _ => (Nat.testBit_and _ _ _).symm)
  let row {f : α → List IntegerTerm} (hf : Primrec f) :=
    (Primrec.const ((0, 0) : SignedCode)).pair hf
  let add {f : α → ℕ} (hf : Primrec f) (z : SignedCode)
      {l : α → List IntegerTerm} (hl : Primrec l) :=
    Primrec.list_cons.comp (hf.pair (Primrec.const z)) hl
  exact Primrec.list_cons.comp
    (row (add hj (1, 0) (add ha (0, 1) (Primrec.const []))))
    (Primrec.list_cons.comp
      (row (add ha (1, 0) (add hb (1, 0) (add hj (0, 1) (add hm (0, 1) (Primrec.const []))))))
      (Primrec.const []))

theorem prim_shannonRows : Primrec shannonRows := by
  have h : Primrec₂ (fun (x : ℕ × ℕ) b => pairRows x.1 x.2 b) :=
    (prim_pairRows (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hr := Primrec.list_range.comp prim_pow
  exact Primrec.list_cons.comp (Primrec.const ((0, 0), [(0, 1, 0)]))
    (Primrec.list_cons.comp (Primrec.const ((0, 0), [(0, 0, 1)]))
      (Primrec.list_flatMap hr (Primrec.list_flatMap (hr.comp Primrec.fst) h).to₂))

def negativeRow (c : IneqCode) : Row :=
  ((0, 1), (termsOf c).map fun t => (t.1, t.2.2, t.2.1))

theorem prim_negativeRow : Primrec negativeRow :=
  (Primrec.const (0, 1)).pair (Primrec.list_map prim_termsOf
    ((Primrec.fst.comp Primrec.snd).pair
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
       (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).to₂)

end FM
end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.prim_shannonRows,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.prim_negativeRow,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.mask_join,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.mask_meet] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
