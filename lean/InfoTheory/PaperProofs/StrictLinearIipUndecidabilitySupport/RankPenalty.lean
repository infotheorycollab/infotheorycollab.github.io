import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.ShannonRows
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.MarkedGrid
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RawRankSplit

/-! A uniform compiler from unprocessed bit-mask rank tables to sparse one-step
Shannon gaps. The resulting table is independent of any choice of matroid bases. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open InfoTheory.Problems.LinearInformationInequalityDecidability

def augment (n i m : ℕ) := FM.joinMask n (2^i) m

theorem mask_augment (n m : ℕ) (i : Fin n) :
    maskSubset n (augment n i.val m) = insert i (maskSubset n m) := by
  have h : maskSubset n (2 ^ i.val) = {i} := by
    ext j
    simp [maskSubset, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]
  rw [augment, FM.mask_join, h, Finset.singleton_union]

private theorem prim_bit : Primrec₂ Nat.testBit :=
  (Primrec.eq.decide.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.fst (prim_pow2.comp Primrec.snd))
    (Primrec.const 2)) (Primrec.const 1)).to₂.of_eq fun _ _ =>
      Nat.testBit_eq_decide_div_mod_eq.symm

variable {α : Type} [Primcodable α]

theorem prim_augment {n i m : α → ℕ} (hn : Primrec n) (hi : Primrec i) (hm : Primrec m) :
    Primrec fun x => augment (n x) (i x) (m x) := by
  let t (x : α) := (2 ^ i x) ||| m x
  have hb : Primrec₂ (fun x j => (t x).testBit j) :=
    (Primrec.or.comp (prim_bit.comp ((prim_pow2.comp hi).comp Primrec.fst) Primrec.snd)
      (prim_bit.comp (hm.comp Primrec.fst) Primrec.snd)).to₂.of_eq
        fun _ _ => (Nat.testBit_or _ _ _).symm
  have h : Primrec₂ (fun x j => if (t x).testBit j then 2 ^ j else 0) :=
    (Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
      (prim_pow2.comp Primrec.snd) (Primrec.const 0)).to₂
  refine (Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp hn) h)).of_eq fun x => ?_
  change _ = t x % 2 ^ n x
  induction n x with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, pow_succ, Nat.mod_mul]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one (t x / 2 ^ k) with h'|h' <;> simp [h']

def rises (a b : SignedCode) : Prop := a.1 + b.2 < a.2 + b.1

instance (a b : SignedCode) : Decidable (rises a b) := inferInstanceAs (Decidable (a.1 + b.2 < a.2 + b.1))

theorem prim_rises : PrimrecRel rises :=
  Primrec.nat_lt.comp
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))

theorem rises_iff (a b : SignedCode) : rises a b ↔ (a.value : ℝ) < (b.value : ℝ) := by
  rw [Int.cast_lt]
  unfold rises SignedCode.value
  omega

def cell (c : IneqCode) (i m : ℕ) : List IntegerTerm :=
  let u := augment c.arity i m
  if rises (c.atMask m) (c.atMask u) then [(m, 1, 0), (2^i, 1, 0), (u, 0, 1)]
  else [(u, 1, 0), (m, 0, 1)]

def cells (c : IneqCode) : List (ℕ × ℕ) :=
  (List.range c.arity).flatMap fun i => (List.range (2^c.arity)).map fun m => (i,m)

def penalty (c : IneqCode) : IneqCode :=
  compileTerms c.1 ((cells c).flatMap fun t => cell c t.1 t.2)

theorem prim_cells : Primrec cells := by
  have h : Primrec₂ (fun (x : IneqCode × ℕ) (m : ℕ) => (x.2,m)) :=
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂
  exact Primrec.list_flatMap (Primrec.list_range.comp IneqCode.prim_arity)
    (Primrec.list_map (Primrec.list_range.comp (prim_pow2.comp
      (IneqCode.prim_arity.comp Primrec.fst))) h).to₂

theorem prim_cell : Primrec₂ (fun (c : IneqCode) (t : ℕ × ℕ) => cell c t.1 t.2) := by
  let A := IneqCode × ℕ × ℕ
  have hi : Primrec (fun x : A => x.2.1) := Primrec.fst.comp Primrec.snd
  have hm : Primrec (fun x : A => x.2.2) := Primrec.snd.comp Primrec.snd
  have hu := prim_augment (IneqCode.prim_arity.comp Primrec.fst) hi hm
  let add {f : A → ℕ} (hf : Primrec f) (z : SignedCode)
      {l : A → List IntegerTerm} (hl : Primrec l) :=
    Primrec.list_cons.comp (hf.pair (Primrec.const z)) hl
  exact (Primrec.ite (prim_rises.comp (IneqCode.prim_atMask.comp Primrec.fst hm)
    (IneqCode.prim_atMask.comp Primrec.fst hu))
      (add hm (1,0) (add (prim_pow2.comp hi) (1,0) (add hu (0,1) (Primrec.const []))))
      (add hu (1,0) (add hm (0,1) (Primrec.const [])))).to₂

theorem prim_penalty : Primrec penalty :=
  prim_compileTerms.comp Primrec.fst (Primrec.list_flatMap prim_cells prim_cell)

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

/-! A single Shannon functional tested against all raw rank-table increments. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank

open InfoTheory.Problems.LinearInformationInequalityDecidability

theorem mem_cells (c : IneqCode) (t : ℕ × ℕ) :
    t ∈ cells c ↔ t.1 < c.arity ∧ t.2 < 2 ^ c.arity := by
  rcases t with ⟨i,m⟩
  simp [cells]

private theorem mask_single (n : ℕ) (i : Fin n) :
    maskSubset n (2^i.val) = {i} := by
  ext j
  simp [maskSubset, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]

private theorem vector_at (c : IneqCode) (m : ℕ) (hm : m < 2^c.arity) :
    c.vector (maskSubset c.arity m) = (c.atMask m).value := by
  let e : Fin (2 ^ c.arity) ≃ Finset (Fin c.arity) := Equiv.ofBijective _
    (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective _)
  change (c.coefficients (e.symm (e ⟨m,hm⟩)) : ℝ) = _
  rw [e.symm_apply_apply]
  rfl

noncomputable def gap (c : IneqCode) (h : Vector c.arity) (t : ℕ × ℕ) : ℝ :=
  ((cell c t.1 t.2).map fun z => (z.2.value : ℝ) * h (maskSubset c.arity z.1)).sum

theorem gap_spec (c : IneqCode) (hR : UnitRank c.vector) (h : Vector c.arity)
    (hh : IsPolymatroid c.arity h) (i : Fin c.arity) (m : ℕ) (hm : m < 2^c.arity) :
    0 ≤ gap c h (i.val,m) ∧
      (gap c h (i.val,m) = 0 ↔
        h (insert i (maskSubset c.arity m)) - h (maskSubset c.arity m) =
          h {i} * (c.vector (insert i (maskSubset c.arity m)) - c.vector (maskSubset c.arity m))) := by
  let S := maskSubset c.arity m
  have hu : augment c.arity i.val m < 2^c.arity := Nat.mod_lt _ (by positivity)
  have he : rises (c.atMask m) (c.atMask (augment c.arity i.val m)) ↔
      c.vector S < c.vector (insert i S) := by
    rw [rises_iff, ← vector_at c m hm, ← vector_at _ _ hu, mask_augment]
  have hm' := hh.2.1 S (insert i S) (Finset.subset_insert _ _)
  have hs := polymatroid_union_le hh {i} S
  rw [Finset.singleton_union] at hs
  change 0 ≤ gap c h (i.val,m) ∧ (gap c h (i.val,m) = 0 ↔
    h (insert i S) - h S = h {i} * (c.vector (insert i S) - c.vector S))
  simp only [gap, cell, he]
  rcases hR.step i S with hr | hr
  · rw [ite_eq_right (by linarith only [hr] : ¬c.vector S < c.vector (insert i S))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mask_augment, hr]
    unfold S at *
    norm_num [SignedCode.value, hr]; grind
  · rw [ite_eq_left (by linarith only [hr] : c.vector S < c.vector (insert i S))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      mask_augment, mask_single, hr]
    unfold S at *
    norm_num [SignedCode.value, hr]; grind

theorem evaluate_penalty (c : IneqCode) (h : Vector c.arity) :
    (penalty c).evaluate h = ((cells c).map (gap c h)).sum := by
  unfold penalty
  rw [evaluate_compileTerms]
  · generalize cells c = l
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      rw [ih]; rfl
  · intro z hz
    obtain ⟨⟨i,m⟩, ht, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨hi,hm⟩ := (mem_cells c _).mp ht
    have hb : 2^i < 2^c.arity := Nat.pow_lt_pow_right (by decide) hi
    have hu : augment c.arity i m < 2^c.arity := Nat.mod_lt _ (by positivity)
    simp only [cell] at hz
    split_ifs at hz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    · rcases hz with rfl|rfl|rfl <;> assumption
    · rcases hz with rfl|rfl <;> assumption

private theorem sum_spec {α : Type} (l : List α) (f : α → ℝ) (h : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ (l.map f).sum ∧ ((l.map f).sum = 0 ↔ ∀ i ∈ l, f i = 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hn, he⟩ := ih (fun j hj => h j (by simp [hj]))
    have hi := h i (by simp)
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons, ← he]
    exact ⟨add_nonneg hi hn, add_eq_zero_iff_of_nonneg hi hn⟩

theorem penalty_spec (c : IneqCode) (hR : UnitRank c.vector) (h : Vector c.arity)
    (hh : IsPolymatroid c.arity h) :
    0 ≤ (penalty c).evaluate h ∧ ((penalty c).evaluate h = 0 ↔ Weights c.vector h) := by
  rw [evaluate_penalty]
  have hg (t : ℕ × ℕ) (ht : t ∈ cells c) : 0 ≤ gap c h t := by
    obtain ⟨hi,hm⟩ := (mem_cells c _).mp ht
    exact (gap_spec c hR h hh ⟨t.1,hi⟩ t.2 hm).1
  obtain ⟨hn, he⟩ := sum_spec _ _ hg
  refine ⟨hn, he.trans ⟨?_, ?_⟩⟩
  · intro hz i S
    obtain ⟨m, rfl⟩ :=
      (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective c.arity).2 S
    exact (gap_spec c hR h hh i m.val m.isLt).2.mp (hz _
      ((mem_cells c _).mpr ⟨i.isLt, m.isLt⟩))
  · intro hw t ht
    obtain ⟨hi,hm⟩ := (mem_cells c _).mp ht
    exact (gap_spec c hR h hh ⟨t.1,hi⟩ t.2 hm).2.mpr (hw _ _)

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.prim_penalty,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.mask_augment,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.rises_iff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.gap_spec,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.evaluate_penalty,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.penalty_spec] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
