import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.AlternatingMemory
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.NearOptimalRates

/-! Alternating-word mass lies between the no-defect union bound
and the even-parity mass determined by the two endpoints. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Finset
noncomputable section

lemma alt_of_adjacent {k : ℕ} (x : Words (k+1))
    (h : ∀ i : Fin k, bitAt i.val x ≠ bitAt (i.val+1) x) :
    x = altWord (bitAt k x) k := by
  have he (j : ℕ) (hj : j ≤ k) : bitAt (k-j) x = altBit (bitAt k x) j := by
    induction j with
    | zero => simp [altBit]
    | succ j ih =>
      let i : Fin k := ⟨k-(j+1),by omega⟩
      have hi := h i
      change bitAt (k-(j+1)) x ≠ bitAt (k-(j+1)+1) x at hi
      rw [show k-(j+1)+1 = k-j by omega] at hi
      rw [altBit,← ih (by omega)]
      cases h1 : bitAt (k-(j+1)) x <;> cases h2 : bitAt (k-j) x <;> simp [h1,h2] at hi ⊢
  funext i
  have hu := he (k-i.val) (by omega)
  rw [show k-(k-i.val) = i.val by omega] at hu
  simpa [bitAt,i.isLt,altWord] using hu

lemma alt_lag (k : ℕ) (b : Bool) : lagSpin k (altWord b k) = 1 := by
  have he (j : ℕ) : (-1:ℝ)^j * spin (b ^^ altBit b j) = 1 := by
    induction j with
    | zero => cases b <;> simp [spin,altBit]
    | succ j ih =>
      rw [pow_succ,altBit]
      cases h : altBit b j <;> cases b <;> simp [h,spin] at ih ⊢ <;> linarith
  simpa [lagSpin,bitAt,altWord,altBit] using he k

def alternatingIndicator {k : ℕ} (x : Words (k+1)) : ℝ :=
  (if x = altWord false k then 1 else 0) + (if x = altWord true k then 1 else 0)

lemma alt_indicator_upper {k : ℕ} (x : Words (k+1)) :
    alternatingIndicator x ≤ (1:ℝ)/2*(1+lagSpin k x) := by
  have hn : altWord false k ≠ altWord true k := by
    intro h
    have he := congrFun h ⟨k,by omega⟩
    simp [altWord,altBit] at he
  by_cases h1 : x = altWord false k
  · rw [h1,alt_lag]
    norm_num [alternatingIndicator,hn]
  by_cases h2 : x = altWord true k
  · rw [h2,alt_lag]
    norm_num [alternatingIndicator,Ne.symm hn]
  unfold alternatingIndicator lagSpin
  rcases neg_one_pow_eq_or ℝ k with h|h <;> cases (bitAt k x ^^ bitAt 0 x) <;>
    norm_num [h1,h2,h,spin]

def edgeCharge {k : ℕ} (i : Fin k) (x : Words (k+1)) :=
  (1:ℝ)/2*(spin (bitAt i.val x)+spin (bitAt (i.val+1) x))

lemma alt_indicator_lower {k : ℕ} {x : Words (k+1)} (hl : LegalWord x) :
    1-(∑ i : Fin k, edgeCharge i x) ≤ alternatingIndicator x := by
  have hn (i : Fin k) : 0 ≤ edgeCharge i x := by
    have h := hl i.val (by omega)
    unfold edgeCharge
    cases h1 : bitAt i.val x <;> cases h2 : bitAt (i.val+1) x <;>
      simp [h1,h2] at h <;> norm_num [spin]
  by_cases he : ∀ i : Fin k, bitAt i.val x ≠ bitAt (i.val+1) x
  · have h := alt_of_adjacent x he
    refine (sub_le_self _ (sum_nonneg (fun i _ => hn i))).trans ?_
    unfold alternatingIndicator
    cases hb : bitAt k x <;> rw [hb] at h <;> rw [ite_eq_left h] <;> split <;> norm_num
  push Not at he
  obtain ⟨i,hi⟩ := he
  have hi' : edgeCharge i x = 1 := by
    have h := hl i.val (by omega)
    unfold edgeCharge
    rw [← hi] at h ⊢
    cases h1 : bitAt i.val x <;> simp [h1] at h <;> norm_num [spin]
  have hm : 1 ≤ ∑ i : Fin k, edgeCharge i x :=
    hi'.symm.trans_le (single_le_sum (f := fun i => edgeCharge i x) (fun i _ => hn i)
      (mem_univ _))
  exact (sub_nonpos.mpr hm).trans (by unfold alternatingIndicator; positivity)

lemma av_add {A : Type} [Fintype A] (P : ProbDist A) (f g : A → ℝ) :
    av P (fun x => f x + g x) = av P f + av P g := by
  simp [av,mul_add,sum_add_distrib]

theorem alternating_bounds {μ : ProbabilityMeasure Paths} (hs : ShiftStationary μ)
    (hl : LegalPaths μ) (k : ℕ) :
    1-k*(fromPaths μ hs).bias ≤ alternatingMass μ k ∧
      alternatingMass μ k ≤ (1+(fromPaths μ hs).r k)/2 := by
  let S := fromPaths μ hs
  let P := S.law (k+1)
  have ha : alternatingMass μ k = av P alternatingIndicator := by
    change P.pmf _ + P.pmf _ = _
    simp [av,alternatingIndicator,mul_add,sum_add_distrib]
  have hc (i : Fin k) : av P (edgeCharge i) = S.bias := by
    unfold edgeCharge P
    rw [av_scale,av_add,av_sign _ (bitAt i.val),av_sign _ (bitAt (i.val+1)),
      S.moments.single _ _ (by omega),S.moments.single _ _ (by omega)]
    ring
  rw [ha]
  constructor
  · have he : 1-k*S.bias = av P (fun x => 1-∑ i : Fin k, edgeCharge i x) := by
      rw [av_sub,av_const,av_sum]
      simp [hc]
    refine he.trans_le ?_
    apply sum_le_sum
    intro x _
    rcases (P.nonneg x).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left
      (alt_indicator_lower (fromPaths_legal μ hs hl _ x h)) h.le
  have he : av P (fun x => (1:ℝ)/2*(1+lagSpin k x)) = (1+S.r k)/2 := by
    unfold P
    rw [av_scale,av_add,av_const,av_lagSpin S (by omega)]
    ring
  refine le_trans ?_ he.le
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (alt_indicator_upper x) (P.nonneg x)

end
run_cmd do
  for result in #[``alt_of_adjacent, ``alt_lag, ``alt_indicator_upper, ``alt_indicator_lower,
      ``av_add, ``alternating_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
