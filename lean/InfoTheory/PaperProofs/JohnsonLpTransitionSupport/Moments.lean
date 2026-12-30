import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Binomial
import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.CitedInputs

/-!
# Moments, Hahn transforms and their triangular relations
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

lemma sum_range_extend (f : ℕ → ℝ) {m M : ℕ} (h : m ≤ M) (hz : ∀ i, m ≤ i → i < M → f i = 0) :
    ∑ i ∈ range m, f i = ∑ i ∈ range M, f i := by
  apply Finset.sum_subset (Finset.range_subset_range.2 h)
  intro i hi hi'
  simp only [mem_range, not_lt] at hi hi'
  exact hz i hi' hi

lemma ee_of_lt {n w r i : ℕ} (h : r < i) : ee n w r i = 0 := by
  unfold ee; rw [if_neg (by omega)]

lemma cc_of_lt {n w j r : ℕ} (h : j < r) : cc n w j r = 0 := by
  unfold cc; rw [if_neg (by omega)]

/-- (H1) moments in terms of transforms. -/
lemma mom_eq_sum_ee (hI : InclusionExpansion) {n w : ℕ} (hn : 2 * w ≤ n) (a : ℕ → ℝ)
    {r : ℕ} (hr : r ≤ w) :
    mom w a r = ∑ i ∈ range (r + 1), ee n w r i * Bt n w a i := by
  unfold mom Bt
  have : ∀ s ∈ range (w + 1), a s * ch s r =
      ∑ i ∈ range (r + 1), ee n w r i * (a s * qD n w i s) := by
    intro s hs
    simp only [mem_range] at hs
    rw [hI n w r s hn hr (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]

/-- (H2) transforms in terms of moments. -/
lemma Bt_eq_sum_cc (hH : HahnExpansion) {n w : ℕ} (hn : 2 * w ≤ n) (a : ℕ → ℝ)
    {j : ℕ} (hj : j ≤ w) :
    Bt n w a j = ∑ r ∈ range (j + 1), cc n w j r * mom w a r := by
  unfold mom Bt
  have : ∀ s ∈ range (w + 1), a s * qD n w j s =
      ∑ r ∈ range (j + 1), cc n w j r * (a s * ch s r) := by
    intro s hs
    simp only [mem_range] at hs
    rw [hH n w j s hn hj (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]

lemma ee_cc_inv (hI : InclusionExpansion) (hH : HahnExpansion) {n w : ℕ} (hn : 2 * w ≤ n)
    {r r' : ℕ} (hr : r ≤ w) (hr' : r' ≤ w) :
    ∑ i ∈ range (w + 1), ee n w r i * cc n w i r' = if r = r' then 1 else 0 := by
  set g : ℕ → ℝ := fun r' => (∑ i ∈ range (w + 1), ee n w r i * cc n w i r') -
    (if r = r' then 1 else 0) with hg
  suffices hz : ∀ r', r' ≤ w → g r' = 0 by
    have := hz r' hr'; simp only [hg] at this; linarith
  apply binom_indep
  intro s hs
  have h1 : ch s r = ∑ r' ∈ range (w + 1), (if r = r' then 1 else 0) * ch s r' := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]; ring
    · intro h; simp at h; omega
  have h2 : ch s r = ∑ r' ∈ range (w + 1),
      (∑ i ∈ range (w + 1), ee n w r i * cc n w i r') * ch s r' := by
    rw [hI n w r s hn hr hs]
    rw [sum_range_extend _ (show r + 1 ≤ w + 1 by omega)
      (fun i hi _ => by rw [ee_of_lt (show r < i by omega)]; ring)]
    have : ∀ i ∈ range (w + 1), ee n w r i * qD n w i s =
        ∑ r' ∈ range (w + 1), ee n w r i * cc n w i r' * ch s r' := by
      intro i hi
      simp only [mem_range] at hi
      rw [hH n w i s hn (by omega) hs]
      rw [sum_range_extend _ (show i + 1 ≤ w + 1 by omega)
        (fun r' hr' _ => by rw [cc_of_lt (show i < r' by omega)]; ring)]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro _ _; rw [Finset.sum_mul]
  simp only [hg, sub_mul, Finset.sum_sub_distrib]
  rw [← h2, ← h1]; ring

lemma cc_ee_inv (hI : InclusionExpansion) (hH : HahnExpansion) {n w : ℕ} (hn : 2 * w ≤ n)
    {j i : ℕ} (hj : j ≤ w) (hi : i ≤ w) :
    ∑ r ∈ range (w + 1), cc n w j r * ee n w r i = if j = i then 1 else 0 := by
  let E : Matrix (Fin (w + 1)) (Fin (w + 1)) ℝ := fun r i => ee n w r i
  let Cm : Matrix (Fin (w + 1)) (Fin (w + 1)) ℝ := fun j r => cc n w j r
  have hEC : E * Cm = 1 := by
    ext r r'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := ee_cc_inv hI hH hn (r := r.val) (r' := r'.val) (by omega) (by omega)
    rw [← Fin.sum_univ_eq_sum_range (fun i => ee n w r.val i * cc n w i r'.val)] at this
    rw [this]
    simp [Fin.ext_iff]
  have hCE : Cm * E = 1 := mul_eq_one_comm.mp hEC
  have := congrFun (congrFun hCE ⟨j, by omega⟩) ⟨i, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  rw [← Fin.sum_univ_eq_sum_range (fun r => cc n w j r * ee n w r i)]
  rw [this]
  simp [Fin.ext_iff]

/-- Binomial inversion `a_s = Σ_r (-1)^{r-s} C(r,s) m_r`. -/
lemma inv_mom {w : ℕ} (a : ℕ → ℝ) {s : ℕ} (hs : s ≤ w) :
    ∑ r ∈ range (w + 1), (-1 : ℝ) ^ (r - s) * ch r s * mom w a r = a s := by
  unfold mom
  have : ∀ r ∈ range (w + 1), (-1 : ℝ) ^ (r - s) * ch r s *
      ∑ u ∈ range (w + 1), a u * ch u r =
      ∑ u ∈ range (w + 1), a u * ((-1 : ℝ) ^ (r - s) * ch r s * ch u r) := by
    intro r _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  have : ∀ u ∈ range (w + 1), ∑ r ∈ range (w + 1),
      a u * ((-1 : ℝ) ^ (r - s) * ch r s * ch u r) = a u * (if u = s then 1 else 0) := by
    intro u hu
    simp only [mem_range] at hu
    rw [← Finset.mul_sum, inv_kernel (by omega)]
  rw [Finset.sum_congr rfl this]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ hb; rw [if_neg hb]; ring
  · intro h; simp at h; omega

/-- Inverse binomial transform of a moment vector. -/
noncomputable def invB (w : ℕ) (M : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ r ∈ range (w + 1), (-1 : ℝ) ^ (r - s) * ch r s * M r

lemma mom_invB {w : ℕ} (M : ℕ → ℝ) {r : ℕ} (hr : r ≤ w) : mom w (invB w M) r = M r := by
  unfold mom invB
  have : ∀ s ∈ range (w + 1), (∑ r' ∈ range (w + 1), (-1 : ℝ) ^ (r' - s) * ch r' s * M r') *
      ch s r = ∑ r' ∈ range (w + 1), M r' * ((-1 : ℝ) ^ (r' - s) * ch r' s * ch s r) := by
    intro s _; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  have : ∀ r' ∈ range (w + 1), ∑ s ∈ range (w + 1),
      M r' * ((-1 : ℝ) ^ (r' - s) * ch r' s * ch s r) = M r' * (if r' = r then 1 else 0) := by
    intro r' hr'
    simp only [mem_range] at hr'
    rw [← Finset.mul_sum, inv_kernel' (by omega)]
  rw [Finset.sum_congr rfl this]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb; rw [if_neg hb]; ring
  · intro h; simp at h; omega

end InfoTheory.PaperProofs.JohnsonLpTransition
