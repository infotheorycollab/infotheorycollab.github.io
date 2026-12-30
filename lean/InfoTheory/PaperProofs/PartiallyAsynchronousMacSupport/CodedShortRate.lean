import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedRayRate
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CodedShortInformation
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalListExtrema

/-! Bounded enumeration of all short-block rate constraints. -/

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.MacMaxErrorSwitching.FiniteErrorTables
open InfoTheory.PaperProofs.MacMaxErrorSwitching (WeightTable)
open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
  (decodeBudgetRational decode_minRationalCode minRationalCode)

def codedRangePairs (a b : ℕ) : List (ℕ × ℕ) :=
  (List.range a).flatMap (fun i => (List.range b).map (fun j => (i, j)))

theorem codedRangePairs_primrec {A : Type*} [Primcodable A]
    {a b : A → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => codedRangePairs (a x) (b x)) :=
  Primrec.list_flatMap (Primrec.list_range.comp ha)
    (Primrec.list_map (Primrec.list_range.comp (hb.comp Primrec.fst))
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂

@[simp] theorem mem_codedRangePairs (a b : ℕ) (i j : ℕ) :
    (i, j) ∈ codedRangePairs a b ↔ i < a ∧ j < b := by
  unfold codedRangePairs
  constructor
  · intro h
    obtain ⟨i', hi', hj⟩ := List.mem_flatMap.mp h
    obtain ⟨j', hj', heq⟩ := List.mem_map.mp hj
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨List.mem_range.mp hi', List.mem_range.mp hj'⟩
  · rintro ⟨hi, hj⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩

private theorem decodedMin_le_seed (seed : ℕ) (l : List ℕ) :
    (decodeBudgetRational (minRationalCodeList (seed, l)) : ℝ) ≤
      (decodeBudgetRational seed : ℝ) := by
  induction l generalizing seed with
  | nil => exact le_rfl
  | cons x xs ih =>
    change (decodeBudgetRational (minRationalCodeList (minRationalCode (seed, x), xs)) : ℝ) ≤ _
    refine (ih _).trans ?_
    rw [decode_minRationalCode, Rat.cast_min]
    exact min_le_left _ _

private theorem decodedMin_le_of_mem (seed : ℕ) {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    (decodeBudgetRational (minRationalCodeList (seed, l)) : ℝ) ≤
      (decodeBudgetRational x : ℝ) := by
  induction l generalizing seed with
  | nil => simp at hx
  | cons y ys ih =>
    change (decodeBudgetRational (minRationalCodeList (minRationalCode (seed, y), ys)) : ℝ) ≤ _
    rcases List.mem_cons.mp hx with rfl | h
    · refine (decodedMin_le_seed _ _).trans ?_
      rw [decode_minRationalCode, Rat.cast_min]
      exact min_le_right _ _
    · exact ih (minRationalCode (seed, y)) h

private theorem le_decodedMin {lower : ℝ} (seed : ℕ) (l : List ℕ)
    (hseed : lower ≤ (decodeBudgetRational seed : ℝ))
    (hl : ∀ x ∈ l, lower ≤ (decodeBudgetRational x : ℝ)) :
    lower ≤ (decodeBudgetRational (minRationalCodeList (seed, l)) : ℝ) := by
  induction l generalizing seed with
  | nil => exact hseed
  | cons x xs ih =>
    change lower ≤ (decodeBudgetRational (minRationalCodeList (minRationalCode (seed, x), xs)) : ℝ)
    apply ih
    · rw [decode_minRationalCode, Rat.cast_min]
      exact le_min hseed (hl x (List.mem_cons.mpr (Or.inl rfl)))
    · exact fun y hy => hl y (List.mem_cons_of_mem _ hy)

/-- Normalize the downward information estimate at one delay pair and subset. -/
def codedShortFacet (v : WeightTable) (k₁ k₂ kY N m d p₁ p₂ w₁ w₂ : ℕ)
    (e₁ e₂ subset : ℕ) : ℕ :=
  let n := N + 1
  codedNormalizedRateLower (codedShortInformation n v k₁ k₂ kY N m d e₁ e₂ p₁ p₂ subset)
    n m (codedSubsetWeight w₁ w₂ subset)

set_option maxHeartbeats 700000 in
private theorem codedShortFacet_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {k₁ k₂ kY N m d p₁ p₂ w₁ w₂ e₁ e₂ subset : A → ℕ}
    (hv : Primrec v) (hk₁ : Primrec k₁) (hk₂ : Primrec k₂) (hkY : Primrec kY)
    (hN : Primrec N) (hm : Primrec m) (hd : Primrec d)
    (hp₁ : Primrec p₁) (hp₂ : Primrec p₂) (hw₁ : Primrec w₁) (hw₂ : Primrec w₂)
    (he₁ : Primrec e₁) (he₂ : Primrec e₂) (hs : Primrec subset) :
    Primrec (fun x => codedShortFacet (v x) (k₁ x) (k₂ x) (kY x) (N x) (m x) (d x)
      (p₁ x) (p₂ x) (w₁ x) (w₂ x) (e₁ x) (e₂ x) (subset x)) := by
  unfold codedShortFacet
  have hn : Primrec (fun x => N x + 1) := Primrec.succ.comp hN
  exact codedNormalizedRateLower_primrec
    (codedShortInformation_primrec hv hn hk₁ hk₂ hkY hN hm hd he₁ he₂ hp₁ hp₂ hs)
    hn hm (codedSubsetWeight_primrec hw₁ hw₂ hs)

/-- The minimum over every subset constraint and admissible delay pair for one input law. -/
def codedShortRate (v : WeightTable) (k₁ k₂ kY N m d p₁ p₂ w₁ w₂ : ℕ) : ℕ :=
  let facet := codedShortFacet v k₁ k₂ kY N m d p₁ p₂ w₁ w₂
  minRationalCodeList (facet 0 0 0,
    (codedRangePairs (d + 1) (d + 1)).flatMap
      (fun e => (List.range 3).map (facet e.1 e.2)))

set_option maxHeartbeats 700000 in
theorem codedShortRate_primrec {A : Type*} [Primcodable A]
    {v : A → WeightTable} {k₁ k₂ kY N m d p₁ p₂ w₁ w₂ : A → ℕ}
    (hv : Primrec v) (hk₁ : Primrec k₁) (hk₂ : Primrec k₂) (hkY : Primrec kY)
    (hN : Primrec N) (hm : Primrec m) (hd : Primrec d)
    (hp₁ : Primrec p₁) (hp₂ : Primrec p₂) (hw₁ : Primrec w₁) (hw₂ : Primrec w₂) :
    Primrec (fun x => codedShortRate (v x) (k₁ x) (k₂ x) (kY x) (N x) (m x) (d x)
      (p₁ x) (p₂ x) (w₁ x) (w₂ x)) := by
  let D := (A × (ℕ × ℕ)) × ℕ
  have p : Primrec (fun z : D => z.1.1) := Primrec.fst.comp Primrec.fst
  have he₁ : Primrec (fun z : D => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have he₂ : Primrec (fun z : D => z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun z : D => z.2) := Primrec.snd
  have hfacet := codedShortFacet_primrec (hv.comp p) (hk₁.comp p) (hk₂.comp p) (hkY.comp p)
    (hN.comp p) (hm.comp p) (hd.comp p) (hp₁.comp p) (hp₂.comp p) (hw₁.comp p) (hw₂.comp p)
    he₁ he₂ hs
  have hseed := codedShortFacet_primrec hv hk₁ hk₂ hkY hN hm hd hp₁ hp₂ hw₁ hw₂
    (Primrec.const 0) (Primrec.const 0) (Primrec.const 0)
  have hlen := Primrec.succ.comp hd
  unfold codedShortRate
  exact minRationalCodeList_primrec.comp (hseed.pair
    (Primrec.list_flatMap (codedRangePairs_primrec hlen hlen)
      (Primrec.list_map (Primrec.const (List.range 3)) hfacet.to₂).to₂))

private theorem codedShortSubset_lt (S : SubsetId) : codedShortSubset S < 3 := by
  cases S <;> decide

private theorem exists_codedShortSubset {s : ℕ} (hs : s < 3) : ∃ S, codedShortSubset S = s := by
  interval_cases s
  · exact ⟨.s1, rfl⟩
  · exact ⟨.s2, rfl⟩
  · exact ⟨.s12, rfl⟩

set_option maxHeartbeats 900000 in
theorem codedShortRate_bounds {k₁ k₂ kY N m d p₁ p₂ : ℕ}
    (v : Fin k₁ → Fin k₂ → Fin kY → ℕ) (hv : ∀ x₁ x₂, 0 < ∑ y, v x₁ x₂ y)
    (hd : d < m) (h₁ : codedDyadicCountsValid (k₁ ^ m) N p₁)
    (h₂ : codedDyadicCountsValid (k₂ ^ m) N p₂) (w₁ w₂ : ℕ)
    (hw₁ : 0 < decodeBudgetRational w₁) (hw₂ : 0 < decodeBudgetRational w₂) :
    let W := macOfWeights v hv
    let P₁ := codedDyadicInputDist h₁
    let P₂ := codedDyadicInputDist h₂
    let w₁R := (decodeBudgetRational w₁ : ℝ)
    let w₂R := (decodeBudgetRational w₂ : ℝ)
    let R := Finset.univ.inf' Finset.univ_nonempty fun S : SubsetId =>
      (1 / ((m : ℝ) * weightSum S w₁R w₂R)) * shortMinJ_S W hd P₁ P₂ S
    let L := (decodeBudgetRational (codedShortRate (encodeWeights v) k₁ k₂ kY N m d p₁ p₂ w₁ w₂) : ℝ)
    R - 8 / ((N + 1 : ℕ) * min w₁R w₂R) ≤ L ∧ L ≤ R := by
  let W := macOfWeights v hv
  let P₁ := codedDyadicInputDist h₁
  let P₂ := codedDyadicInputDist h₂
  let w₁R := (decodeBudgetRational w₁ : ℝ)
  let w₂R := (decodeBudgetRational w₂ : ℝ)
  let J (S : SubsetId) (e₁ e₂ : Fin (d + 1)) := shortJ_S W hd P₁ P₂ S e₁.val e₂.val
    (Nat.le_of_lt_succ e₁.isLt) (Nat.le_of_lt_succ e₂.isLt)
  let scale (S : SubsetId) := 1 / ((m : ℝ) * weightSum S w₁R w₂R)
  let R := Finset.univ.inf' Finset.univ_nonempty fun S : SubsetId => scale S * shortMinJ_S W hd P₁ P₂ S
  let budget := ((N + 1 : ℕ) : ℝ)
  let δ := 8 / (budget * min w₁R w₂R)
  let facet := codedShortFacet (encodeWeights v) k₁ k₂ kY N m d p₁ p₂ w₁ w₂
  have hw₁R : (0 : ℝ) < (decodeBudgetRational w₁ : ℝ) := by exact_mod_cast hw₁
  have hw₂R : (0 : ℝ) < (decodeBudgetRational w₂ : ℝ) := by exact_mod_cast hw₂
  have hmin : 0 < min w₁R w₂R := lt_min hw₁R hw₂R
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hn := Nat.succ_pos N
  have hweight (S : SubsetId) : min w₁R w₂R ≤ (m : ℝ) * weightSum S w₁R w₂R := by
    have hs : min w₁R w₂R ≤ weightSum S w₁R w₂R := by
      cases S <;> simp only [weightSum, rateSum]
      · exact min_le_left _ _
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (le_add_of_nonneg_right hw₂R.le)
    exact hs.trans (le_mul_of_one_le_left (hmin.le.trans hs) hm)
  have hscale (S : SubsetId) : 0 ≤ scale S := div_nonneg zero_le_one (hmin.le.trans (hweight S))
  have hlocal (S : SubsetId) (e₁ e₂ : Fin (d + 1)) :
      scale S * J S e₁ e₂ - δ ≤ (decodeBudgetRational (facet e₁.val e₂.val (codedShortSubset S)) : ℝ) ∧
        (decodeBudgetRational (facet e₁.val e₂.val (codedShortSubset S)) : ℝ) ≤ scale S * J S e₁ e₂ := by
    let approx := (decodeBudgetRational (codedShortInformation (N + 1) (encodeWeights v)
      k₁ k₂ kY N m d e₁.val e₂.val p₁ p₂ (codedShortSubset S)) : ℝ)
    have hinfo := abs_le.mp (codedShortInformation_error v hv hn hd e₁ e₂ h₁ h₂ S)
    change -(4 * (1 / budget)) ≤ approx - J S e₁ e₂ ∧
      approx - J S e₁ e₂ ≤ 4 * (1 / budget) at hinfo
    have hw : (decodeBudgetRational (codedSubsetWeight w₁ w₂ (codedShortSubset S)) : ℝ) =
        weightSum S w₁R w₂R := by
      cases S <;> simp [decode_codedSubsetWeight, codedShortSubset, weightSum, rateSum, w₁R, w₂R]
    have heq : (decodeBudgetRational (facet e₁.val e₂.val (codedShortSubset S)) : ℝ) =
        scale S * (approx - 4 / budget) := by
      dsimp only [facet, codedShortFacet]
      rw [decode_codedNormalizedRateLower _ _ _ _ hn]
      simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      rw [hw, div_eq_inv_mul]
      simp only [scale, one_div, approx, budget]
    have hδ : scale S * (8 * (1 / budget)) ≤ δ := by
      calc
        _ ≤ (1 / min w₁R w₂R) * (8 * (1 / budget)) :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hmin (hweight S)) (by positivity)
        _ = δ := by dsimp [δ]; field_simp [hmin.ne'] <;> ring
    rw [heq]
    refine ⟨?_, ?_⟩
    · have hlow : J S e₁ e₂ - 8 * (1 / budget) ≤ approx - 4 / budget := by
        rw [show (4 : ℝ) / budget = 4 * (1 / budget) by ring]
        linarith only [hinfo.1]
      have h := mul_le_mul_of_nonneg_left hlow (hscale S)
      linarith only [h, hδ]
    · apply mul_le_mul_of_nonneg_left _ (hscale S)
      rw [show (4 : ℝ) / budget = 4 * (1 / budget) by ring]
      linarith only [hinfo.2]
  have hR (S : SubsetId) (e₁ e₂ : Fin (d + 1)) : R ≤ scale S * J S e₁ e₂ :=
    (Finset.inf'_le _ (Finset.mem_univ S)).trans
      (mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ (e₁, e₂))) (hscale S))
  change R - δ ≤ (decodeBudgetRational (minRationalCodeList (facet 0 0 0, _)) : ℝ) ∧
    (decodeBudgetRational (minRationalCodeList (facet 0 0 0, _)) : ℝ) ≤ R
  constructor
  · apply le_decodedMin
    · exact (sub_le_sub_right (hR .s1 0 0) δ).trans (hlocal .s1 0 0).1
    · intro z hz
      obtain ⟨⟨e₁, e₂⟩, he, hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
      obtain ⟨he₁, he₂⟩ := (mem_codedRangePairs _ _ _ _).mp he
      obtain ⟨S, rfl⟩ := exists_codedShortSubset (List.mem_range.mp hs)
      exact (sub_le_sub_right (hR S ⟨e₁, he₁⟩ ⟨e₂, he₂⟩) δ).trans
        (hlocal S ⟨e₁, he₁⟩ ⟨e₂, he₂⟩).1
  · apply Finset.le_inf'
    intro S _
    obtain ⟨⟨e₁, e₂⟩, _, heq⟩ := Finset.exists_mem_eq_inf'
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).Nonempty)
      (fun e => J S e.1 e.2)
    change _ ≤ scale S * (Finset.univ.inf' Finset.univ_nonempty
      fun e : Fin (d + 1) × Fin (d + 1) => J S e.1 e.2)
    rw [heq]
    refine (decodedMin_le_of_mem _ ?_).trans (hlocal S e₁ e₂).2
    exact List.mem_flatMap.mpr ⟨(e₁.val, e₂.val), (mem_codedRangePairs _ _ _ _).mpr ⟨e₁.isLt, e₂.isLt⟩,
      List.mem_map.mpr ⟨codedShortSubset S, List.mem_range.mpr (codedShortSubset_lt S), rfl⟩⟩

open Lean Elab Command in
run_cmd do
  for decl in #[``codedRangePairs_primrec, ``mem_codedRangePairs,
      ``codedShortRate_primrec, ``codedShortRate_bounds] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on non-standard axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
