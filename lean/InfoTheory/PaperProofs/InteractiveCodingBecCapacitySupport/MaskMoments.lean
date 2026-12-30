import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RunCount

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

variable {n : ℕ} {ε : ℝ} {hε : 0 ≤ ε} {hε' : ε ≤ 1}

theorem maskExpect_const (c : ℝ) :
    maskExpect (n := n) ε hε hε' (fun _ => c) = c := by
  unfold maskExpect
  rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]

theorem maskExpect_add (f g : (Fin n → Bool) → ℝ) :
    maskExpect ε hε hε' (fun e => f e + g e) =
      maskExpect ε hε hε' f + maskExpect ε hε hε' g := by
  simp only [maskExpect, mul_add, Finset.sum_add_distrib]

theorem maskExpect_sub (f g : (Fin n → Bool) → ℝ) :
    maskExpect ε hε hε' (fun e => f e - g e) =
      maskExpect ε hε hε' f - maskExpect ε hε hε' g := by
  simp only [maskExpect, mul_sub, Finset.sum_sub_distrib]

theorem maskExpect_mul_const (f : (Fin n → Bool) → ℝ) (c : ℝ) :
    maskExpect ε hε hε' (fun e => f e * c) = maskExpect ε hε hε' f * c := by
  simp only [maskExpect, mul_assoc, Finset.sum_mul]

theorem maskExpect_const_mul (c : ℝ) (f : (Fin n → Bool) → ℝ) :
    maskExpect ε hε hε' (fun e => c * f e) = c * maskExpect ε hε hε' f := by
  simpa only [mul_comm c] using maskExpect_mul_const (hε := hε) (hε' := hε') f c

theorem maskExpect_mono {f g : (Fin n → Bool) → ℝ} (h : ∀ e, f e ≤ g e) :
    maskExpect ε hε hε' f ≤ maskExpect ε hε hε' g :=
  Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (h e) ((Bridge.iidDist (ProbDist.bernoulli ε hε hε') n).nonneg e)

noncomputable def maskVariance (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (f : (Fin n → Bool) → ℝ) :=
  maskExpect ε hε hε' (fun e => (f e - maskExpect ε hε hε' f)^2)

/-- The mean over the final erasure bit, conditional on the preceding mask. -/
noncomputable def maskConditionalMean (ε : ℝ) (f : (Fin (n+1) → Bool) → ℝ)
    (e : Fin n → Bool) : ℝ :=
  ε * f (Fin.snoc e true) + (1 - ε) * f (Fin.snoc e false)

theorem maskVariance_snoc (f : (Fin (n+1) → Bool) → ℝ) :
    maskVariance ε hε hε' f = maskVariance ε hε hε' (maskConditionalMean ε f) +
      ε * (1 - ε) * maskExpect ε hε hε'
        (fun e => (f (Fin.snoc e true) - f (Fin.snoc e false))^2) := by
  have hm : maskExpect ε hε hε' f = maskExpect ε hε hε' (maskConditionalMean ε f) :=
    maskExpect_snoc ε hε hε' f
  unfold maskVariance
  conv_lhs => rw [hm, maskExpect_snoc]
  simp only [← maskExpect_const_mul, ← maskExpect_add, maskConditionalMean]
  congr 1
  funext e
  ring

/-- A real-valued function is stable under changing any one coordinate. -/
def maskBoundedDifferences {n : ℕ} (f : (Fin n → Bool) → ℝ) (d : ℝ) : Prop :=
  ∀ (i : Fin n) e e', (∀ j, j ≠ i → e j = e' j) → |f e - f e'| ≤ d

private theorem maskConditionalMean_bounded {d : ℝ} {f : (Fin (n+1) → Bool) → ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hf : maskBoundedDifferences f d) :
    maskBoundedDifferences (maskConditionalMean ε f) d := by
  intro i e e' he
  have hb (b : Bool) : |f (Fin.snoc e b) - f (Fin.snoc e' b)| ≤ d := by
    apply hf i.castSucc
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp
    · intro hk
      simpa only [Fin.snoc_castSucc] using he k (fun h => hk (congrArg Fin.castSucc h))
  unfold maskConditionalMean
  rw [show ε * f (Fin.snoc e true) + (1 - ε) * f (Fin.snoc e false) -
      (ε * f (Fin.snoc e' true) + (1 - ε) * f (Fin.snoc e' false)) =
      ε * (f (Fin.snoc e true) - f (Fin.snoc e' true)) +
        (1 - ε) * (f (Fin.snoc e false) - f (Fin.snoc e' false)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hε, abs_of_nonneg (sub_nonneg.mpr hε')]
  calc
    _ ≤ ε * d + (1 - ε) * d :=
      add_le_add (mul_le_mul_of_nonneg_left (hb true) hε)
        (mul_le_mul_of_nonneg_left (hb false) (sub_nonneg.mpr hε'))
    _ = d := by ring

theorem maskVariance_bounded {d : ℝ} (hd : 0 ≤ d) (f : (Fin n → Bool) → ℝ)
    (hf : maskBoundedDifferences f d) : maskVariance ε hε hε' f ≤ (n : ℝ) * d^2 := by
  induction n with
  | zero =>
    let e : Fin 0 → Bool := Fin.elim0
    have h : f = fun _ => f e := by funext x; congr 1; ext i; exact i.elim0
    rw [h, maskVariance, maskExpect_const, maskExpect_const]
    simp
  | succ n ih =>
    have hb (e : Fin n → Bool) : (f (Fin.snoc e true) - f (Fin.snoc e false))^2 ≤ d^2 := by
      have ha := hf (Fin.last n) (Fin.snoc e true) (Fin.snoc e false) (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp)
      exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hd] using ha)
    have hbar := ih (maskConditionalMean ε f) (maskConditionalMean_bounded
      (hε := hε) (hε' := hε') hf)
    have hp := mul_nonneg hε (sub_nonneg.mpr hε')
    have hp' : ε * (1-ε) ≤ 1 := by nlinarith [sq_nonneg ε]
    rw [maskVariance_snoc]
    calc
      _ ≤ (n : ℝ) * d^2 + ε * (1-ε) * d^2 := by
        apply add_le_add hbar
        apply mul_le_mul_of_nonneg_left _ hp
        exact (maskExpect_mono hb).trans_eq (maskExpect_const _)
      _ ≤ (n : ℝ) * d^2 + 1 * d^2 :=
        add_le_add_right (mul_le_mul_of_nonneg_right hp' (sq_nonneg d)) _
      _ = ((n+1 : ℕ) : ℝ) * d^2 := by push_cast; ring

theorem maskLowerTail_le_variance {f : (Fin n → Bool) → ℝ} {c : ℝ}
    (hc : c < maskExpect ε hε hε' f) :
    maskExpect ε hε hε' (fun e => if f e ≤ c then 1 else 0) ≤
      maskVariance ε hε hε' f / (maskExpect ε hε hε' f - c)^2 := by
  let m := maskExpect ε hε hε' f
  have hm : c < m := hc
  have hpos : 0 < (m-c)^2 := sq_pos_of_pos (sub_pos.mpr hm)
  rw [le_div_iff₀ hpos, ← maskExpect_mul_const, maskVariance]
  apply maskExpect_mono
  intro e
  by_cases h : f e ≤ c
  · rw [ite_eq_left h, one_mul]
    have hgap : m-c ≤ m-f e := by linarith
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr hm.le) hgap 2
    simpa only [show f e - maskExpect ε hε hε' f = -(m-f e) by dsimp [m]; ring,
      neg_sq] using hs
  · rw [ite_eq_right h, zero_mul]
    exact sq_nonneg _

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
