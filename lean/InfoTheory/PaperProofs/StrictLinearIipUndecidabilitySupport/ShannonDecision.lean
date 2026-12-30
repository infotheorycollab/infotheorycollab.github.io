import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.ShannonRows
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Decisions

/-! Uniform Shannon-type recognition by an exact finite integer algorithm. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace FM

open InfoTheory.Problems.LinearInformationInequalityDecidability

theorem eval_cons (k : ℕ) (x : ℕ → ℝ) (z : SignedCode) (t : IntegerTerm)
    (ts : List IntegerTerm) (ht : t.1 < k) :
    eval k x (z, t :: ts) = (t.2.value : ℝ) * x t.1 + eval k x (z, ts) := by
  have h (i : ℕ) : slope i (z, t :: ts) * x i =
      (if t.1 = i then (t.2.value : ℝ) * x i else 0) + slope i (z, ts) * x i := by
    simp only [slope, coeff, List.foldr_cons]
    split_ifs <;> simp [add_mul]
  simp only [eval, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range, ht, ite_true]
  ring

@[simp] theorem eval_empty (k : ℕ) (x : ℕ → ℝ) (z : SignedCode) :
    eval k x (z, []) = (z.value : ℝ) := by
  simp [eval, slope, coeff, SignedCode.value]

private theorem eval_terms (k : ℕ) (x : ℕ → ℝ) (z : SignedCode) (ts : List IntegerTerm)
    (h : ∀ t ∈ ts, t.1 < k) :
    eval k x (z, ts) = z.value + (ts.map fun t => (t.2.value : ℝ) * x t.1).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [eval_cons _ _ _ _ _ (h _ (by simp)), ih (fun u hu => h u (by simp [hu]))]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem eval_negative (c : IneqCode) (x : ℕ → ℝ) (h : Vector c.arity)
    (hx : ∀ i, i < 2 ^ c.arity → x i = h (maskSubset c.arity i)) :
    eval (2 ^ c.arity) x (negativeRow c) = -1 - c.evaluate h := by
  unfold negativeRow
  rw [eval_terms]
  · have he : (List.finRange (2 ^ c.arity)).map Fin.val = List.range (2 ^ c.arity) := by
      apply List.ext_getElem <;> simp
    rw [termsOf, ← he, List.map_map, List.map_map, List.map_map,
      ← List.ofFn_eq_map, List.sum_ofFn]
    rw [sub_eq_add_neg, IneqCode.evaluate]
    refine congrArg₂ (· + ·) (by simp [SignedCode.value]) ?_
    rw [← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, hx _ i.isLt, IneqCode.coefficients, SignedCode.value,
        Int.cast_sub]
      ring
  · simp [termsOf]

private theorem pair_spec (n : ℕ) (x : ℕ → ℝ) (h : Vector n)
    (hx : ∀ i, i < 2 ^ n → x i = h (maskSubset n i))
    (a b : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (∀ r ∈ pairRows n a b, 0 ≤ eval (2 ^ n) x r) ↔
      h (maskSubset n a) ≤ h (maskSubset n a ∪ maskSubset n b) ∧
      h (maskSubset n a ∪ maskSubset n b) + h (maskSubset n a ∩ maskSubset n b) ≤
        h (maskSubset n a) + h (maskSubset n b) := by
  have hj : joinMask n a b < 2 ^ n := Nat.mod_lt _ (by positivity)
  have hm : meetMask n a b < 2 ^ n := Nat.mod_lt _ (by positivity)
  simp only [pairRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  rw [eval_cons _ _ _ _ _ hj, eval_cons _ _ _ _ _ ha, eval_empty,
      eval_cons _ _ _ _ _ ha, eval_cons _ _ _ _ _ hb, eval_cons _ _ _ _ _ hj,
      eval_cons _ _ _ _ _ hm, eval_empty, hx _ hj, hx _ hm, hx _ ha, hx _ hb,
      mask_join, mask_meet]
  norm_num [SignedCode.value]
  intro _; constructor <;> intro _ <;> linarith

theorem shannonRows_iff (n : ℕ) (x : ℕ → ℝ) (h : Vector n)
    (hx : ∀ i, i < 2 ^ n → x i = h (maskSubset n i)) :
    (∀ r ∈ shannonRows n, 0 ≤ eval (2 ^ n) x r) ↔ IsPolymatroid n h := by
  have h₀ : 0 < 2 ^ n := by positivity
  have he : maskSubset n 0 = ∅ := by ext; simp [maskSubset]
  have hsurj (s : Finset (Fin n)) : ∃ i, i < 2 ^ n ∧ maskSubset n i = s := by
    obtain ⟨i, hi⟩ :=
      (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective n).2 s
    exact ⟨i, i.isLt, hi⟩
  simp only [shannonRows, List.forall_mem_cons]
  rw [eval_cons _ _ _ _ _ h₀, eval_empty, eval_cons _ _ _ _ _ h₀, eval_empty, hx 0 h₀, he]
  simp only [SignedCode.value, Nat.cast_zero, Nat.cast_one, Int.cast_neg, Int.cast_zero,
    Int.cast_one, zero_sub, sub_zero, one_mul, neg_mul, add_zero]
  constructor
  · rintro ⟨ha,hb,hrest⟩
    have hp (s t : Finset (Fin n)) :
        h s ≤ h (s ∪ t) ∧ h (s ∪ t) + h (s ∩ t) ≤ h s + h t := by
      obtain ⟨i, hi, rfl⟩ := hsurj s
      obtain ⟨j, hj, rfl⟩ := hsurj t
      exact (pair_spec n x h hx i j hi hj).mp fun r hr =>
        hrest r (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hr⟩⟩)
    refine ⟨by linarith, fun s t hst => ?_, fun s t => (hp s t).2⟩
    simpa [Finset.union_eq_right.mpr hst] using (hp s t).1
  · intro hh
    refine ⟨by simp [hh.1], by simp [hh.1], fun r hr => ?_⟩
    obtain ⟨i, hi, h'⟩ := List.mem_flatMap.mp hr
    obtain ⟨j, hj, h''⟩ := List.mem_flatMap.mp h'
    exact (pair_spec n x h hx i j (List.mem_range.mp hi) (List.mem_range.mp hj)).mpr
      ⟨hh.2.1 _ _ Finset.subset_union_left, hh.2.2 _ _⟩ r h''

def counterexample (c : IneqCode) : Bool :=
  test (2 ^ c.arity) (negativeRow c :: shannonRows c.arity)

theorem prim_counterexample : Primrec counterexample :=
  prim_test.comp (((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id).comp IneqCode.prim_arity)
    (Primrec.list_cons.comp prim_negativeRow (prim_shannonRows.comp IneqCode.prim_arity))

theorem counterexample_iff (c : IneqCode) : counterexample c = true ↔ ¬ IsShannonCode c := by
  rw [counterexample, test_iff]
  constructor
  · rintro ⟨x, h⟩ hc
    let e : Fin (2 ^ c.arity) ≃ Finset (Fin c.arity) := Equiv.ofBijective _
      (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective c.arity)
    let g : Vector c.arity := fun s => x (e.symm s).val
    have hx (i : ℕ) (hi : i < 2 ^ c.arity) : x i = g (maskSubset c.arity i) := by
      change x i = x (e.symm (e ⟨i, hi⟩)).val
      rw [e.symm_apply_apply]
    rw [List.forall_mem_cons, shannonRows_iff _ x g hx, eval_negative _ x g hx] at h
    have hvalid := hc g h.2
    rw [IneqCode.pairing_vector] at hvalid
    linarith [h.1]
  · intro hc
    change ¬ ∀ h, IsPolymatroid c.arity h → 0 ≤ pairing c.vector h at hc
    push Not at hc
    obtain ⟨h, hh, hneg⟩ := hc
    let t := (-pairing c.vector h)⁻¹
    have ht : 0 ≤ t := inv_nonneg.mpr (neg_nonneg.mpr hneg.le)
    have hscale : IsPolymatroid c.arity (t • h) := by
      refine ⟨by simp [hh.1], fun s u hsu => mul_le_mul_of_nonneg_left (hh.2.1 s u hsu) ht,
        fun s u => ?_⟩
      simpa [mul_add] using mul_le_mul_of_nonneg_left (hh.2.2 s u) ht
    refine ⟨fun i => (t • h) (maskSubset c.arity i), ?_⟩
    rw [List.forall_mem_cons, shannonRows_iff _ _ (t • h) (fun _ _ => rfl),
      eval_negative _ _ (t • h) (fun _ _ => rfl), ← IneqCode.pairing_vector, pairing_smul_right]
    have he : t * -pairing c.vector h = 1 := inv_mul_cancel₀ (neg_pos.mpr hneg).ne'
    exact ⟨by linarith, hscale⟩

end FM

/-- An unrestricted algorithm, including the empty coordinate and duplicate signed encodings. -/
theorem prim_shannonCode : PrimrecPred IsShannonCode :=
  (Primrec.eq.comp FM.prim_counterexample (Primrec.const false)).of_eq fun c => by
    rw [← Bool.not_eq_true, FM.counterexample_iff, not_not]

theorem computable_shannonCode : ComputablePred IsShannonCode :=
  prim_shannonCode.computablePred

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.shannonRows_iff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.FM.counterexample_iff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.prim_shannonCode,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.computable_shannonCode] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
