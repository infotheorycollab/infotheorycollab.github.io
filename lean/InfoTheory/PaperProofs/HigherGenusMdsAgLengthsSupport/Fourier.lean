module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Decay
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Trace

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset
open scoped Classical ComplexConjugate

variable {ι G X : Type*} [Fintype ι] [Group G] [Fintype G] [Fintype X]
variable {e : ι → G →* Circle} {E : X → G →* Circle} {b : G →* Circle} {k d : ℕ}

/-- After evaluation on the dual, each k-subset plus d rational points
avoids the target b. For d = g-1 this is the rational-point consequence
of avoiding the full theta locus. -/
def Avoids (e : ι → G →* Circle) (E : X → G →* Circle) (b : G →* Circle) (k d : ℕ) : Prop :=
  ∀ s ∈ powersetCard k (univ : Finset ι), ∀ f : Fin d → X, ∃ x : G,
    (∏ i ∈ s, (e i x : ℂ)) * (∏ j, (E (f j) x : ℂ)) ≠ (b x : ℂ)

lemma char_cancel (a : G → ℂ) (ha : ∀ x y, a (x*y) = a x * a y)
    (h : ∃ x, a x ≠ 1) : ∑ y, a y = 0 := by
  obtain ⟨x,hx⟩ := h
  have he : a x * ∑ y, a y = ∑ y, a y := by
    rw [mul_sum]
    simp_rw [← ha]
    exact Equiv.sum_comp (Equiv.mulLeft x) a
  exact (mul_eq_zero.mp (show (a x-1)*∑ y, a y = 0 by rw [sub_mul, he, one_mul, sub_self])).resolve_left
    (sub_ne_zero.mpr hx)

def coeff (e : ι → G →* Circle) (k : ℕ) (x : G) : ℂ :=
  subsetMean (fun i => (e i x : ℂ)) k

omit [Fintype G] in
lemma coeff_one (e : ι → G →* Circle) (hk : k ≤ Fintype.card ι) : coeff e k 1 = 1 := by
  have h : ((Fintype.card ι).choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  simp [coeff, subsetMean, subsetSum, card_powersetCard, h]

omit [Fintype G] in
lemma coeff_bound (e : ι → G →* Circle) (hk : k ≤ Fintype.card ι) (x : G) : ‖coeff e k x‖ ≤ 1 := by
  have h : 0 < ((Fintype.card ι).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [coeff, subsetMean, norm_div, Complex.norm_natCast, div_le_iff₀ h, one_mul]
  unfold subsetSum
  exact (norm_sum_le _ _).trans_eq (by simp [norm_prod, card_powersetCard])

lemma fourier_zero (h : Avoids e E b k d) :
    ∑ x, conj (b x : ℂ) * coeff e k x * charSum E x ^ d = 0 := by
  let u (s : Finset ι) (x : G) := ∏ i ∈ s, (e i x : ℂ)
  let v (f : Fin d → X) (x : G) := ∏ j, (E (f j) x : ℂ)
  have cancel (s : Finset ι) (hs : s ∈ powersetCard k univ) (f : Fin d → X) :
      ∑ x, conj (b x : ℂ) * u s x * v f x = 0 := by
    apply char_cancel
    · intro x y
      simp only [u, v, map_mul, Circle.coe_mul, prod_mul_distrib]
      ring
    obtain ⟨x,hx⟩ := h s hs f
    refine ⟨x, fun he => hx ?_⟩
    have h1 : (b x : ℂ) * conj (b x : ℂ) = 1 := by rw [Complex.mul_conj]; simp
    change u s x * v f x = (b x : ℂ)
    rw [mul_assoc] at he
    calc
      _ = ((b x : ℂ) * conj (b x : ℂ)) * (u s x * v f x) := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, he, mul_one]
  have power (x : G) : charSum E x ^ d = ∑ f, v f x := by
    simpa only [prod_const, card_univ, Fintype.card_fin, charSum, v] using
      Fintype.prod_sum (fun (_ : Fin d) (i : X) => (E i x : ℂ))
  unfold coeff subsetMean subsetSum
  simp_rw [power, ← mul_div_assoc, div_mul_eq_mul_div]
  rw [← sum_div]
  suffices ∑ x, conj (b x : ℂ) * (∑ s ∈ powersetCard k univ, u s x) *
      (∑ f, v f x) = 0 by rw [this, zero_div]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro f _
  rw [sum_comm]
  exact sum_eq_zero (fun s hs => cancel s hs f)

def near (e : ι → G →* Circle) (L : ℝ) := univ.filter fun x => deficit e x ≤ L

lemma near_one (e : ι → G →* Circle) {L : ℝ} (hL : 0 ≤ L) : 1 ∈ near e L := by
  simp [near, deficit_one, hL]

/-- Isolate the trivial Fourier coefficient, allowing an arbitrary off-spectrum cutoff. -/
lemma spectrum_count (h : Avoids e E b k d) (hk : k ≤ Fintype.card ι)
    {U L ε : ℝ} (hU : 0 ≤ U) (_hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hS : ∀ x : G, x ≠ 1 → ‖charSum E x‖ ≤ U)
    (htail : ∀ x : G, L < deficit e x → ‖coeff e k x‖ ≤ ε) :
    (Fintype.card X : ℝ)^d ≤ ((near e L).card + (Fintype.card G:ℝ)*ε)*U^d := by
  let a (x : G) := conj (b x : ℂ) * coeff e k x * charSum E x ^ d
  let w (x : G) : ℝ := if deficit e x ≤ L then 1 else 0
  have hw (x : G) : 0 ≤ w x := by unfold w; split <;> norm_num
  have h1 : ‖a 1‖ = (Fintype.card X : ℝ)^d := by
    simp [a, coeff_one _ hk, charSum, norm_pow]
  have ha : ∑ x, a x = 0 := fourier_zero h
  rw [← sum_erase_add _ _ (mem_univ (1:G)), add_eq_zero_iff_eq_neg] at ha
  have hb (x : G) (hx : x ∈ univ.erase (1:G)) : ‖a x‖ ≤ (w x + ε)*U^d := by
    have hs : ‖coeff e k x‖ ≤ w x + ε := by
      unfold w
      split
      · exact (coeff_bound e hk x).trans (le_add_of_nonneg_right hε)
      · rename_i he
        rw [zero_add]
        exact htail x (lt_of_not_ge he)
    simp only [a, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul, norm_pow]
    exact mul_le_mul hs (pow_le_pow_left₀ (norm_nonneg _) (hS x (mem_erase.mp hx).1) _)
      (by positivity) (add_nonneg (hw x) hε)
  rw [← h1, ← norm_neg, ← ha]
  refine ((norm_sum_le _ _).trans (sum_le_sum hb)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
    mul_nonneg (add_nonneg (hw i) hε) (pow_nonneg hU d))).trans_eq ?_
  rw [← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp [w, near]

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
