module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Upper
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Real

def radius (g n k : ℕ) (r : ℝ) : ℕ :=
  ⌊(((min k (n-k):ℕ):ℝ)/(8*((g:ℝ)+5)*log (r^2)))^(1/3:ℝ)⌋₊

def rootError (n k : ℕ) (r : ℝ) : ℝ := (log (r^2) / (min k (n-k):ℕ))^(1/3:ℝ)

def rootConstant (g : ℕ) : ℝ := 2*(8*((g:ℝ)+5))^(1/3:ℝ)

structure RadiusFacts (g n k : ℕ) (r : ℝ) (m : ℕ) : Prop where
  positive : 1 ≤ m
  upper : (m:ℝ) ≤ r
  cost : 8*(m:ℝ)^3*threshold g n k r ≤ n
  inverse : 1/(m:ℝ) ≤ rootConstant g * rootError n k r

variable {g n k m : ℕ} {r : ℝ}

lemma cubeRoot (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  simpa using Real.rpow_inv_natCast_pow hx (by decide : (3:ℕ) ≠ 0)

lemma floor_radius (hr : 1 ≤ r) (hl : 1 ≤ log (r^2)) (hn : (n:ℝ) ≤ 3*r^2)
    (hh : 8*((g:ℝ)+5)*log (r^2) ≤ (min k (n-k):ℕ)) :
    RadiusFacts g n k r (radius g n k r) := by
  let H : ℝ := (min k (n-k):ℕ)
  let A := 8*((g:ℝ)+5)
  let t := log (r^2)
  let x := (H/(A*t))^(1/3:ℝ)
  have ht : 0 < t := by dsimp [t]; linarith
  have hA : 0 < A := by unfold A; positivity
  have hH : 0 < H := lt_of_lt_of_le (mul_pos hA ht) hh
  have hx : 1 ≤ x := Real.one_le_rpow ((one_le_div (mul_pos hA ht)).mpr hh) (by norm_num)
  have hm : 1 ≤ ⌊x⌋₊ := (Nat.le_floor (by simpa using hx))
  have hmf : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm' : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast hm
  have hpow : (⌊x⌋₊:ℝ)^3 ≤ H/(A*t) :=
    (pow_le_pow_left₀ (by positivity) hmf 3).trans_eq (cubeRoot _ (by positivity))
  have hpow' := (le_div_iff₀ (mul_pos hA ht)).mp hpow
  change RadiusFacts g n k r ⌊x⌋₊
  refine ⟨hm, ?_, ?_, ?_⟩
  · have hN : H ≤ n := by unfold H; exact_mod_cast (min_le_right k (n-k)).trans (Nat.sub_le _ _)
    have hlow : 3 ≤ A*t := by
      have hA' : 3 ≤ A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) g]
      exact hA'.trans (le_mul_of_one_le_right hA.le hl)
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by linarith : 0 ≤ r)
    nlinarith [mul_le_mul_of_nonneg_left hlow (pow_nonneg (by positivity : 0 ≤ (⌊x⌋₊:ℝ)) 3),
      mul_le_mul_of_nonneg_left hr (sq_nonneg r)]
  · change 8*(⌊x⌋₊:ℝ)^3*(((g:ℝ)+5)*n*t/H) ≤ n
    rw [← mul_div_assoc, div_le_iff₀ hH]
    unfold A at hpow'
    linarith [mul_le_mul_of_nonneg_left hpow' (Nat.cast_nonneg (α := ℝ) n)]
  · change 1 / (⌊x⌋₊:ℝ) ≤ 2*A^(1/3:ℝ)*(t/H)^(1/3:ℝ)
    have hid : x * A^(1/3:ℝ) * (t/H)^(1/3:ℝ) = 1 := by
      unfold x
      rw [← Real.mul_rpow (by positivity) hA.le, ← Real.mul_rpow (by positivity) (by positivity),
        show H/(A*t)*A*(t/H) = 1 by field_simp, Real.one_rpow]
    rw [div_le_iff₀ (by linarith : 0 < (⌊x⌋₊:ℝ))]
    have h2 : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
    linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ A^(1/3:ℝ)*(t/H)^(1/3:ℝ) by positivity)]

lemma RadiusFacts.transfer (h : RadiusFacts g n k r m) {c C E : ℝ}
    (hc : c ≤ C) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hu : (n:ℝ) - 4*((m:ℝ)^2 * threshold g n k r) ≤ c*r + E*(r/m)) :
    (n:ℝ) ≤ c*r + (C+2*E)*rootConstant g * (rootError n k r * r) := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast h.positive
  have hr : 0 < r := by linarith [h.upper]
  have hm' : 0 < (m:ℝ) := by linarith
  have hb : (n:ℝ) ≤ c*r + (C+2*E)*(r/m) := by
    have ha := mul_le_mul_of_nonneg_left hu hm'.le
    have he : (m:ℝ)*(E*(r/m)) = E*r := by field_simp
    have hz : (2*(m:ℝ)-1)*n ≤ 2*m*(c*r)+2*E*r := by linarith [h.cost]
    apply le_of_mul_le_mul_left _ (show 0 < (2*(m:ℝ)-1)*m by nlinarith)
    have he' : (2*(m:ℝ)-1)*m*(c*r+(C+2*E)*(r/m)) =
        (2*m-1)*m*(c*r) + (2*m-1)*(C+2*E)*r := by field_simp
    rw [he']
    have hw : c*m+2*E*m ≤ (2*(m:ℝ)-1)*(C+2*E) := by
      nlinarith [mul_le_mul_of_nonneg_right hc hm'.le]
    linarith [mul_le_mul_of_nonneg_right hz hm'.le, mul_le_mul_of_nonneg_right hw hr.le]
  refine hb.trans (add_le_add le_rfl ?_)
  rw [mul_assoc (C+2*E), ← mul_assoc (rootConstant g)]
  exact mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right h.inverse hr.le) (by positivity)

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
