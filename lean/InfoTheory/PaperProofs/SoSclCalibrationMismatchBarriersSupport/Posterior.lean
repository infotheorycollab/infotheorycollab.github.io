module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Coordinate
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Conditional entropy of an erased coordinate. The BEC output consists
of a mask and the symbols outside that mask. All compatible codewords have
the same likelihood for a fixed observation, including the two noiseless
end cases. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Polar
open scoped Classical
open Real
variable {m : ℕ}

abbrev Compatible (S : Set (Word m)) (x : Word m) (e : Mask m) :=
  {v : Word m // v ∈ S ∧ ∀ i, e i = false → v i = x i}

/-- Probability that the posterior bit differs from the actual bit. Its
binary entropy does not depend on which symbol is called zero. -/
def missBit (S : Set (Word m)) (x : Word m) (j : Index m) (e : Mask m) :=
  (∑ v : Compatible S x e, if v.val j = x j then (0:ℝ) else 1) /
    Fintype.card (Compatible S x e)

theorem unit_bit (b : Bit) (h : b ≠ 0) : b = 1 :=
  (show ∀ t : Bit, t ≠ 0 → t = 1 by decide) b h

theorem twice (b : Bit) : b+b = 0 :=
  (show ∀ t : Bit, t+t = 0 by decide) b

def swap (x z : Word m) (e : Mask m) (hz : z ∈ code m) (hs : ∀ i, e i = false → z i = 0) :
    Equiv.Perm (Compatible (code m) x e) :=
  let f (v : Compatible (code m) x e) : Compatible (code m) x e :=
    ⟨v.val+z, (space m).add_mem v.property.1 hz, fun i hi =>
      by rw [Pi.add_apply, hs i hi, add_zero, v.property.2 i hi]⟩
  have inv : Function.Involutive f := by
    intro v
    apply Subtype.ext
    change v.val+z+z = v.val
    rw [add_assoc, show z+z=0 by funext i; exact twice (z i), add_zero]
  ⟨f,f,inv,inv⟩

theorem bit_posterior (x : Word m) (hx : x ∈ code m) (j : Index m) (e : Mask m) :
    Real.binEntropy (missBit (code m) x j e) / log 2 = unknown j e := by
  let _ : Nonempty (Compatible (code m) x e) := ⟨⟨x,hx,fun _ _ => rfl⟩⟩
  have npos : (Fintype.card (Compatible (code m) x e) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold unknown
  split
  · rename_i h
    obtain ⟨hj,z,hz,hzj,hzs⟩ := h
    have hs (i : Index m) (hi : e i = false) : z i = 0 :=
      hzs i (by rintro rfl; simp [hi] at hj) hi
    let f := swap x z e hz hs
    let g (v : Compatible (code m) x e) : ℝ := if v.val j = x j then 0 else 1
    have h (v : Compatible (code m) x e) : g (f v) + g v = 1 := by
      have ht : (f v).val j = v.val j + 1 := by
        change v.val j + z j = _
        rw [hzj]
      unfold g
      rw [ht]
      exact (show ∀ a b : Bit, ((if a+1=b then 0 else 1:ℝ) +
        (if a=b then 0 else 1)) = 1 by
        intro a b
        have ha : a=0 ∨ a=1 := or_iff_not_imp_left.mpr (unit_bit a)
        have hb : b=0 ∨ b=1 := or_iff_not_imp_left.mpr (unit_bit b)
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [twice]) _ _
    have hs' := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ => h v
    rw [Finset.sum_add_distrib, Equiv.sum_comp f, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul,mul_one] at hs'
    have he : missBit (code m) x j e = 2⁻¹ := by
      change (∑ v, g v) / _ = _
      rw [div_eq_iff npos]
      linarith
    rw [he, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']
  rename_i hn
  have h (v : Compatible (code m) x e) : v.val j = x j := by
    by_contra h
    apply hn
    refine ⟨by cases he : e j; exact False.elim (h (v.property.2 j he)); rfl,
      v.val-x, (space m).sub_mem v.property.1 hx, unit_bit _ (sub_ne_zero.mpr h), ?_⟩
    intro i _ hi
    exact sub_eq_zero.mpr (v.property.2 i hi)
  simp [missBit, h]

def weight (ε : ℝ) (e : Mask m) := ∏ i, if e i then ε else 1-ε

def entropy (S : Set (Word m)) (x : Word m) (j : Index m) (ε : ℝ) :=
  ∑ e : Mask m, weight ε e * (Real.binEntropy (missBit S x j e) / log 2)

theorem entropy_half (hm : 0 < m) (x : Word m) (hx : x ∈ code m) (j : Index m) :
    entropy (code m) x j (1/2) = 1/4 := by
  have h (e : Mask m) : weight (1/2) e = (Fintype.card (Mask m) : ℝ)⁻¹ := by
    simp [weight, show (1:ℝ)-2⁻¹ = 2⁻¹ by norm_num, Mask]
  unfold entropy
  simp_rw [bit_posterior x hx, h, ← Finset.mul_sum]
  rw [← div_eq_inv_mul]
  exact quarter hm j

/-- Common-uniform coupling of an erasure with parameter ε and a half
erasure. The smaller mask is always contained in the larger one. -/
def joint (ε : ℝ) (a b : Bool) : ℝ :=
  if a then (if b then ε else 0) else (if b then 1/2-ε else 1/2)

def J (ε : ℝ) (e d : Mask m) := ∏ i, joint ε (e i) (d i)

theorem marginal_left (ε : ℝ) (e : Mask m) :
    ∑ d : Mask m, J ε e d = weight ε e := by
  unfold J weight
  rw [← Fintype.prod_sum (κ := fun _ : Index m => Bool) (fun i b => joint ε (e i) b)]
  apply Finset.prod_congr rfl
  intro i _
  cases e i <;> simp [joint]; ring

theorem marginal_right (ε : ℝ) (d : Mask m) :
    ∑ e : Mask m, J ε e d = weight (1/2) d := by
  unfold J weight
  rw [← Fintype.prod_sum (κ := fun _ : Index m => Bool) (fun i b => joint ε b (d i))]
  apply Finset.prod_congr rfl
  intro i _
  cases d i <;> simp [joint]; ring

theorem entropy_le (x : Word m) (hx : x ∈ code m) (j : Index m)
    {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 1/2) :
    entropy (code m) x j ε ≤ entropy (code m) x j (1/2) := by
  have h (e d : Mask m) :
      J ε e d * unknown j e ≤ J ε e d * unknown j d := by
    by_cases h : e ≤ d
    · apply mul_le_mul_of_nonneg_left (unknown_mono j h)
      apply Finset.prod_nonneg
      intro i _
      cases e i <;> cases d i <;> simp [joint] <;> linarith
    have hh : ∃ i, ¬ e i ≤ d i := not_forall.mp h
    obtain ⟨i, hi⟩ := hh
    have hz : joint ε (e i) (d i) = 0 := by
      cases ha : e i <;> cases hb : d i <;> simp [ha,hb,joint] at hi ⊢
    rw [J, Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul, zero_mul]
  unfold entropy
  simp_rw [bit_posterior x hx]
  conv_lhs => simp only [← marginal_left, Finset.sum_mul]
  conv_rhs => simp only [← marginal_right ε, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e _ => h e d

/-- Sorting by actual erasure reliability picks exactly the good paths.
Ties strictly below or above one half have no effect. -/
theorem selected (hm : 0 < m) (A : Finset (Index m))
    (size : A.card*2 = Fintype.card (Index m))
    (order : ∀ i ∈ A, ∀ k ∉ A, BEC.Z (List.ofFn i) (1/2) ≤ BEC.Z (List.ofFn k) (1/2)) :
    ∀ i, i ∈ A ↔ good i := by
  let S := Finset.univ.filter (good (m := m))
  let T := Finset.univ.filter (fun i : Index m => ¬good i)
  have hst : S.card = T.card := by
    apply Finset.card_bij' (fun a _ => rev a) (fun a _ => rev a)
    · intro a ha; simpa [S, T, rev_good hm] using ha
    · intro a ha; simpa [S, T, rev_good hm] using ha
    · intro a _; exact rev_rev a
    intro a _; exact rev_rev a
  have hsum : S.card + T.card = Fintype.card (Index m) := by
    unfold S T
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hsize : S.card = A.card := by omega
  have sub : S ⊆ A := by
    intro i hi
    by_contra h
    have sub' : A ⊆ S := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (order k hk i h)
        (Finset.mem_filter.mp hi).2⟩
    exact h ((Finset.eq_of_subset_of_card_le sub' hsize.le).symm ▸ hi)
  have eq := Finset.eq_of_subset_of_card_le sub hsize.ge
  intro i
  rw [← eq]
  simp [S]

def polarCode (A : Finset (Index m)) := {x : Word m | ∀ i, i ∉ A → encode x i = 0}

theorem half_channel (hm : 0 < m) (A : Finset (Index m))
    (size : A.card*2 = Fintype.card (Index m))
    (order : ∀ i ∈ A, ∀ k ∉ A, BEC.Z (List.ofFn i) (1/2) ≤ BEC.Z (List.ofFn k) (1/2))
    {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 1/2) :
    polarCode A = code m ∧ dual (polarCode A) = flip '' (polarCode A) ∧
      ∀ x ∈ polarCode A, ∀ j, entropy (code m) x j ε ≤ entropy (code m) x j (1/2) ∧ entropy (code m) x j (1/2) = 1/4 := by
  have hc : polarCode A = code m := by
    ext x
    simp only [polarCode, code, Set.mem_ofPred, selected hm A size order]
  rw [hc]
  exact ⟨rfl, duality hm, fun x hx j => ⟨entropy_le x hx j he hu, entropy_half hm x hx j⟩⟩

/-- Binary posterior entropy in bits, averaged over a uniform transmitted
codeword and the erasure pattern of independent BEC(ε) uses. -/
def bitEntropy (A : Finset (Index m)) (j : Index m) (ε : ℝ) :=
  (∑ x : polarCode A, entropy (polarCode A) x.val j ε) / Fintype.card (polarCode A)

theorem bitwise (hm : 0 < m) (A : Finset (Index m))
    (size : A.card*2 = Fintype.card (Index m))
    (order : ∀ i ∈ A, ∀ k ∉ A, BEC.Z (List.ofFn i) (1/2) ≤ BEC.Z (List.ofFn k) (1/2))
    {ε : ℝ} (he : 0 ≤ ε) (hu : ε ≤ 1/2) (j : Index m) :
    dual (polarCode A) = flip '' (polarCode A) ∧ bitEntropy A j ε ≤ bitEntropy A j (1/2) ∧
      bitEntropy A j (1/2) = 1/4 := by
  obtain ⟨hc, hd, hs⟩ := half_channel hm A size order he hu
  let _ : Nonempty (polarCode A) := ⟨⟨0, fun i _ => by simp [encode]⟩⟩
  refine ⟨hd, ?_, ?_⟩
  · unfold bitEntropy
    simp only [show entropy (polarCode A) = entropy (code m) by rw [hc]]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x _ => (hs x.val x.property j).1) (Nat.cast_nonneg _)
  have eq (x : polarCode A) := (hs x.val x.property j).2
  unfold bitEntropy
  simp_rw [show entropy (polarCode A) = entropy (code m) by rw [hc], eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Polar
