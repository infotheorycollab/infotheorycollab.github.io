import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Primrec.List

/-! Exact conditional errors computed by bounded operations on finite code tables. -/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

private def sumRange (bound : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range bound).map f).sum

private def prodRange (bound : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((List.range bound).map f).prod

private theorem map_range_eq_ofFn (bound : ℕ) (f : ℕ → ℕ) :
    (List.range bound).map f = List.ofFn (fun i : Fin bound => f i) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem sumRange_eq (bound : ℕ) (f : ℕ → ℕ) :
    sumRange bound f = ∑ i : Fin bound, f i := by
  rw [sumRange, map_range_eq_ofFn, List.sum_ofFn]

private theorem prodRange_eq (bound : ℕ) (f : ℕ → ℕ) :
    prodRange bound f = ∏ i : Fin bound, f i := by
  rw [prodRange, map_range_eq_ofFn, List.prod_ofFn]

private theorem sumRange_primrec {A : Type*} [Primcodable A]
    {bound : A → ℕ} {f : A → ℕ → ℕ} (hb : Primrec bound) (hf : Primrec₂ f) :
    Primrec (fun x => sumRange (bound x) (f x)) :=
  Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp hb) hf)

private theorem prodList_primrec : Primrec (List.prod : List ℕ → ℕ) := by
  have hmul : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 * p.2) :=
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr Primrec.id (Primrec.const 1) hmul).of_eq fun l => by
    simp only [List.prod_eq_foldr, id_eq]

private theorem prodRange_primrec {A : Type*} [Primcodable A]
    {bound : A → ℕ} {f : A → ℕ → ℕ} (hb : Primrec bound) (hf : Primrec₂ f) :
    Primrec (fun x => prodRange (bound x) (f x)) :=
  prodList_primrec.comp (Primrec.list_map (Primrec.list_range.comp hb) hf)

/-- Tables whose entries are indexed by the two senders and the output symbol. -/
abbrev WeightTable := List (List (List ℕ))

/-- An encoder table indexed by the message and then the use of the channel. -/
abbrev EncoderTable := List (List ℕ)

/-- A decoder table indexed by the base-`kY` integer of the output word. -/
abbrev DecoderTable := List (ℕ × ℕ)

namespace FiniteErrorTables

/-- The selected channel weight, with default zero beyond the stored table. -/
def weight (v : WeightTable) (x₁ x₂ y : ℕ) : ℕ :=
  ((v.getD x₁ []).getD x₂ []).getD y 0

/-- Restrict encoder entries to the declared alphabet size. -/
def symbol (enc : EncoderTable) (k m i : ℕ) : ℕ :=
  (enc.getD m []).getD i 0 % k

/-- Restrict decoder entries to the declared message alphabet sizes. -/
def messages (dec : DecoderTable) (M₁ M₂ y : ℕ) : ℕ × ℕ :=
  let p := dec.getD y (0, 0)
  (p.1 % M₁, p.2 % M₂)

/-- The weights under the two transmitted symbols at one time. -/
def row (v : WeightTable) (f₁ f₂ : EncoderTable)
    (k₁ k₂ m₁ m₂ i y : ℕ) : ℕ :=
  weight v (symbol f₁ k₁ m₁ i) (symbol f₂ k₂ m₂ i) y

/-- The common denominator for the error probability of a fixed message pair. -/
def denominator (v : WeightTable) (f₁ f₂ : EncoderTable)
    (k₁ k₂ kY t m₁ m₂ : ℕ) : ℕ :=
  prodRange t fun i => sumRange kY (row v f₁ f₂ k₁ k₂ m₁ m₂ i)

/-- Sum the products of unnormalized channel weights over the incorrectly
decoded output words for one message pair. -/
def numerator (v : WeightTable) (f₁ f₂ : EncoderTable) (dec : DecoderTable)
    (k₁ k₂ kY t M₁ M₂ m₁ m₂ : ℕ) : ℕ :=
  sumRange (kY ^ t) fun y =>
    if messages dec M₁ M₂ y = (m₁, m₂) then 0 else
      prodRange t fun i => row v f₁ f₂ k₁ k₂ m₁ m₂ i ((y / kY ^ i) % kY)

private theorem weight_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {x₁ x₂ y : A → ℕ}
    (hv : Primrec v) (h₁ : Primrec x₁) (h₂ : Primrec x₂) (hy : Primrec y) :
    Primrec (fun a => weight (v a) (x₁ a) (x₂ a) (y a)) :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp
    ((Primrec.list_getD []).comp hv h₁) h₂) hy

/-- The sum of a channel row, used to recognize valid stochastic inputs. -/
def rowWeight (v : WeightTable) (kY x₁ x₂ : ℕ) : ℕ :=
  sumRange kY (weight v x₁ x₂)

theorem rowWeight_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {kY x₁ x₂ : A → ℕ}
    (hv : Primrec v) (hkY : Primrec kY) (h₁ : Primrec x₁) (h₂ : Primrec x₂) :
    Primrec (fun a => rowWeight (v a) (kY a) (x₁ a) (x₂ a)) :=
  sumRange_primrec hkY
    (weight_primrec (hv.comp Primrec.fst) (h₁.comp Primrec.fst) (h₂.comp Primrec.fst) Primrec.snd).to₂

theorem rowWeight_eq_sum (v : WeightTable) (kY x₁ x₂ : ℕ) :
    rowWeight v kY x₁ x₂ = ∑ y : Fin kY, weight v x₁ x₂ y :=
  sumRange_eq kY _

private theorem symbol_primrec {A : Type*} [Primcodable A]
    {enc : A → EncoderTable} {k m i : A → ℕ}
    (he : Primrec enc) (hk : Primrec k) (hm : Primrec m) (hi : Primrec i) :
    Primrec (fun a => symbol (enc a) (k a) (m a) (i a)) :=
  Primrec.nat_mod.comp ((Primrec.list_getD 0).comp ((Primrec.list_getD []).comp he hm) hi) hk

private theorem messages_primrec {A : Type*} [Primcodable A]
    {dec : A → DecoderTable} {M₁ M₂ y : A → ℕ}
    (he : Primrec dec) (h₁ : Primrec M₁) (h₂ : Primrec M₂) (hy : Primrec y) :
    Primrec (fun a => messages (dec a) (M₁ a) (M₂ a) (y a)) := by
  have hp := (Primrec.list_getD (0, 0)).comp he hy
  exact (Primrec.nat_mod.comp (Primrec.fst.comp hp) h₁).pair
    (Primrec.nat_mod.comp (Primrec.snd.comp hp) h₂)

private theorem row_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {f₁ f₂ : A → EncoderTable}
    {k₁ k₂ m₁ m₂ i y : A → ℕ}
    (hv : Primrec v) (hf₁ : Primrec f₁) (hf₂ : Primrec f₂)
    (hk₁ : Primrec k₁) (hk₂ : Primrec k₂)
    (hm₁ : Primrec m₁) (hm₂ : Primrec m₂) (hi : Primrec i) (hy : Primrec y) :
    Primrec (fun a => row (v a) (f₁ a) (f₂ a) (k₁ a) (k₂ a) (m₁ a) (m₂ a) (i a) (y a)) :=
  weight_primrec hv (symbol_primrec hf₁ hk₁ hm₁ hi) (symbol_primrec hf₂ hk₂ hm₂ hi) hy

theorem denominator_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {f₁ f₂ : A → EncoderTable}
    {k₁ k₂ kY t m₁ m₂ : A → ℕ}
    (hv : Primrec v) (hf₁ : Primrec f₁) (hf₂ : Primrec f₂)
    (hk₁ : Primrec k₁) (hk₂ : Primrec k₂) (hkY : Primrec kY)
    (ht : Primrec t) (hm₁ : Primrec m₁) (hm₂ : Primrec m₂) :
    Primrec (fun a => denominator (v a) (f₁ a) (f₂ a) (k₁ a) (k₂ a) (kY a) (t a) (m₁ a) (m₂ a)) := by
  apply prodRange_primrec ht
  unfold Primrec₂
  apply sumRange_primrec (hkY.comp Primrec.fst)
  let p : Primrec (fun x : (A × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  exact (row_primrec (hv.comp p) (hf₁.comp p) (hf₂.comp p) (hk₁.comp p) (hk₂.comp p)
    (hm₁.comp p) (hm₂.comp p) (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

theorem numerator_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {f₁ f₂ : A → EncoderTable} {dec : A → DecoderTable}
    {k₁ k₂ kY t M₁ M₂ m₁ m₂ : A → ℕ}
    (hv : Primrec v) (hf₁ : Primrec f₁) (hf₂ : Primrec f₂) (hdec : Primrec dec)
    (hk₁ : Primrec k₁) (hk₂ : Primrec k₂) (hkY : Primrec kY) (ht : Primrec t)
    (hM₁ : Primrec M₁) (hM₂ : Primrec M₂) (hm₁ : Primrec m₁) (hm₂ : Primrec m₂) :
    Primrec (fun a => numerator (v a) (f₁ a) (f₂ a) (dec a) (k₁ a) (k₂ a) (kY a)
      (t a) (M₁ a) (M₂ a) (m₁ a) (m₂ a)) := by
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  apply sumRange_primrec (pow.comp hkY ht)
  unfold Primrec₂
  apply Primrec.ite (Primrec.eq.comp
    (messages_primrec (hdec.comp Primrec.fst) (hM₁.comp Primrec.fst) (hM₂.comp Primrec.fst) Primrec.snd)
    ((hm₁.comp Primrec.fst).pair (hm₂.comp Primrec.fst))) (Primrec.const 0)
  apply prodRange_primrec (ht.comp Primrec.fst)
  let p : Primrec (fun x : (A × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  let y := Primrec.snd.comp (Primrec.fst : Primrec (Prod.fst : (A × ℕ) × ℕ → A × ℕ))
  have hk := hkY.comp p
  have digit := Primrec.nat_mod.comp (Primrec.nat_div.comp y (pow.comp hk Primrec.snd)) hk
  exact (row_primrec (hv.comp p) (hf₁.comp p) (hf₂.comp p) (hk₁.comp p) (hk₂.comp p)
    (hm₁.comp p) (hm₂.comp p) Primrec.snd digit).to₂

/-- Interpret a code table on the specified finite alphabet. -/
def encoder {M t k : ℕ} (hk : 0 < k) (f : EncoderTable) : Fin M → Fin t → Fin k :=
  fun m i => ⟨symbol f k m i, Nat.mod_lt _ hk⟩

/-- Interpret a decoder table using the base-`kY` indexing of words. -/
def decoder {M₁ M₂ t kY : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂) (dec : DecoderTable) :
    (Fin t → Fin kY) → Fin M₁ × Fin M₂ :=
  fun y =>
    let j := (finFunctionFinEquiv y).val
    (⟨(messages dec M₁ M₂ j).1, Nat.mod_lt _ h₁⟩, ⟨(messages dec M₁ M₂ j).2, Nat.mod_lt _ h₂⟩)

private theorem get_ofFn {A : Type*} {n : ℕ} (f : Fin n → A) (i : Fin n) (a : A) :
    (List.ofFn f).getD i.val a = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-- Serialize every weight row in the input–input–output order. -/
def encodeWeights {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) : WeightTable :=
  List.ofFn fun x₁ => List.ofFn fun x₂ => List.ofFn (v x₁ x₂)

theorem weight_encodeWeights {k₁ k₂ kY : ℕ} (v : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (x₁ : Fin k₁) (x₂ : Fin k₂) (y : Fin kY) :
    weight (encodeWeights v) x₁ x₂ y = v x₁ x₂ y := by
  simp only [weight, encodeWeights, get_ofFn]

theorem encoder_surjective {M t k : ℕ} (hk : 0 < k) :
    Function.Surjective (encoder (M := M) (t := t) hk) := by
  intro f
  refine ⟨List.ofFn (fun m => List.ofFn (fun i => (f m i).val)), ?_⟩
  funext m i
  apply Fin.ext
  simp only [encoder, symbol, get_ofFn, Nat.mod_eq_of_lt (f m i).isLt]

theorem decoder_surjective {M₁ M₂ t kY : ℕ} (h₁ : 0 < M₁) (h₂ : 0 < M₂) :
    Function.Surjective (decoder (t := t) (kY := kY) h₁ h₂) := by
  intro dec
  let table := List.ofFn fun j : Fin (kY ^ t) =>
    ((dec (finFunctionFinEquiv.symm j)).1.val, (dec (finFunctionFinEquiv.symm j)).2.val)
  refine ⟨table, ?_⟩
  funext y
  have htable : table.getD (finFunctionFinEquiv y).val (0, 0) = ((dec y).1.val, (dec y).2.val) := by
    unfold table
    rw [get_ofFn, Equiv.symm_apply_apply]
  apply Prod.ext
  · apply Fin.ext
    change (table.getD (finFunctionFinEquiv y).val (0, 0)).1 % M₁ = (dec y).1.val
    rw [htable, Nat.mod_eq_of_lt (dec y).1.isLt]
  · apply Fin.ext
    change (table.getD (finFunctionFinEquiv y).val (0, 0)).2 % M₂ = (dec y).2.val
    rw [htable, Nat.mod_eq_of_lt (dec y).2.isLt]

theorem error_eq_fraction {k₁ k₂ kY t M₁ M₂ : ℕ}
    (v : WeightTable) (w : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hw : ∀ (x₁ : Fin k₁) (x₂ : Fin k₂) (y : Fin kY), weight v x₁ x₂ y = w x₁ x₂ y)
    (hv : ∀ x₁ x₂, 0 < ∑ y, w x₁ x₂ y)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : 0 < M₁) (h₂ : 0 < M₂)
    (f₁ f₂ : EncoderTable) (dec : DecoderTable) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    macMsgPairError (macOfWeights w hv) t M₁ M₂ (encoder hk₁ f₁) (encoder hk₂ f₂)
      (decoder h₁ h₂ dec) m₁ m₂ =
      (numerator v f₁ f₂ dec k₁ k₂ kY t M₁ M₂ m₁ m₂ : ℝ) /
        (denominator v f₁ f₂ k₁ k₂ kY t m₁ m₂ : ℝ) := by
  classical
  unfold numerator denominator macMsgPairError
  simp only [sumRange_eq, prodRange_eq]
  push_cast
  rw [Finset.sum_div]
  rw [← Equiv.sum_comp (finFunctionFinEquiv (m := kY) (n := t)).symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let y := (finFunctionFinEquiv (m := kY) (n := t)).symm j
  have hi (i : Fin t) : (y i).val = (j.val / kY ^ i.val) % kY := rfl
  have hrow (i : Fin t) (a : Fin kY) :
      row v f₁ f₂ k₁ k₂ m₁ m₂ i a =
        w (encoder (M := M₁) (t := t) hk₁ f₁ m₁ i) (encoder (M := M₂) (t := t) hk₂ f₂ m₂ i) a := by
    simpa only [row, encoder] using hw (encoder hk₁ f₁ m₁ i) (encoder hk₂ f₂ m₂ i) a
  have hdec :
      decoder (t := t) (kY := kY) h₁ h₂ dec y = (m₁, m₂) ↔
        messages dec M₁ M₂ j = (m₁.val, m₂.val) := by
    simp [decoder, y, Prod.ext_iff, Fin.ext_iff]
  dsimp only [y] at hdec
  simp_rw [← hi, hrow]
  by_cases h : messages dec M₁ M₂ j = (m₁.val, m₂.val)
  · simp [h, hdec.mpr h]
  · have hneq : decoder h₁ h₂ dec (finFunctionFinEquiv.symm j) ≠ (m₁, m₂) :=
      fun h₃ => h (hdec.mp h₃)
    simp [h, hneq, macOfWeights, Finset.prod_div_distrib, y]

theorem denominator_pos {k₁ k₂ kY t M₁ M₂ : ℕ}
    (v : WeightTable) (w : Fin k₁ → Fin k₂ → Fin kY → ℕ)
    (hw : ∀ (x₁ : Fin k₁) (x₂ : Fin k₂) (y : Fin kY), weight v x₁ x₂ y = w x₁ x₂ y)
    (hv : ∀ x₁ x₂, 0 < ∑ y, w x₁ x₂ y)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (f₁ f₂ : EncoderTable) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    0 < denominator v f₁ f₂ k₁ k₂ kY t m₁ m₂ := by
  simp only [denominator, prodRange_eq, sumRange_eq]
  refine Finset.prod_pos fun i _ => ?_
  let a := encoder (M := M₁) (t := t) hk₁ f₁ m₁ i
  let b := encoder (M := M₂) (t := t) hk₂ f₂ m₂ i
  exact (show 0 < ∑ y : Fin kY, weight v a b y by simpa only [hw] using hv a b)

end FiniteErrorTables

run_cmd do
  for result in #[``FiniteErrorTables.numerator_primrec, ``FiniteErrorTables.denominator_primrec,
      ``FiniteErrorTables.encoder_surjective, ``FiniteErrorTables.decoder_surjective,
      ``FiniteErrorTables.error_eq_fraction] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacMaxErrorSwitching
