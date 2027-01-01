module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Optimize

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset Real
open scoped Classical

variable {g m : ℕ} {r : ℝ}

lemma corr_general (a : ℕ → ℝ) (ha : ∀ i < g, 0 ≤ a i) (hm : m < g) :
    0 ≤ corr a (g-1) m ∧ corr a (g-1) m ≤ lengthSq a g := by
  rw [corr, Nat.sub_add_cancel (show 1 ≤ g by omega)]
  constructor
  · apply sum_nonneg
    intro j hj
    have := mem_range.mp hj
    exact mul_nonneg (ha _ (by omega)) (ha _ (by omega))
  let n := g-m
  have hs : ∑ j ∈ range n, a j ^ 2 ≤ lengthSq a g :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (by intros; positivity)
  have hs' : ∑ j ∈ range n, a (j+m) ^ 2 ≤ lengthSq a g := by
    have he : ∑ j ∈ range m, a j ^ 2 + ∑ j ∈ range n, a (m+j) ^ 2 = lengthSq a g := by
      rw [← sum_range_add (fun j => a j ^ 2), show m+n=g by unfold n; omega]
      rfl
    simp_rw [Nat.add_comm _ m]
    have hn : 0 ≤ ∑ j ∈ range m, a j ^ 2 := by positivity
    linarith
  have hp : 0 ≤ lengthSq a g := by unfold lengthSq; positivity
  have h := (sum_mul_sq_le_sq_mul_sq (range n) a (fun j => a (j+m))).trans
    (mul_le_mul hs hs' (by positivity) hp)
  exact le_of_sq_le_sq (h.trans_eq (sq _).symm) hp

def normalized (a : ℕ → ℝ) (g m : ℕ) := corr a (g-1) m / lengthSq a g

lemma normalize_positive (a : ℕ → ℝ) (hg : 1 ≤ g) (hp : 0 < lengthSq a g) :
    CosinePositive (normalized a g) (g-1) := by
  intro θ
  have h := harmonic_square a (g-1) θ
  rw [Nat.sub_add_cancel hg] at h
  have he : 0 ≤ lengthSq a g + 2*harmonic a (g-1) θ := by
    rw [lengthSq, h]
    positivity
  simp only [normalized, div_mul_eq_mul_div, ← sum_div]
  apply le_of_mul_le_mul_right _ hp
  rw [zero_mul, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']
  exact he

lemma correction_last (hr : 1 ≤ r) (hg : 3 ≤ g) (c : ℕ → ℝ)
    (hc : ∀ m < g, c m ≤ 1) :
    correction r g c (g-1) ≤ c (g-1)*r^g + scale g (g-1)*r^(g-1) := by
  have hp : 0 < r := by linarith
  have h := correction_bound hr g (g-2) c (fun m hm => hc _ (by omega))
  have he : g-2+1 = g-1 := by omega
  rw [he] at h
  have ht : correction r g c (g-1) = correction r g c (g-2) +
      c (g-1) * (r^g + 1/r^(g-2) + 2*g*r) := by
    unfold correction
    rw [← he, sum_range_succ, he, show g-2+2=g by omega]
  rw [ht, mul_add, mul_add]
  have h0 : 1/r^(g-2) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hr)
  have h1 : r ≤ r^(g-1) := by simpa using pow_le_pow_right₀ hr (by omega : 1 ≤ g-1)
  have h2 := mul_le_of_le_one_left (by positivity : 0 ≤ 1/r^(g-2)) (hc (g-1) (by omega))
  have h3 := mul_le_of_le_one_left (by positivity : 0 ≤ 2*(g:ℝ)*r) (hc (g-1) (by omega))
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*(g:ℝ))
  have he' : scale g (g-1) = scale g (g-2) + (2+2*(g:ℝ)) := by
    rw [scale, scale, ← he, Nat.cast_add, Nat.cast_one]; ring
  rw [he']
  linarith

variable {ι G β : Type*} [Fintype ι] [Group G] [Fintype β] {e : ι → G →* Circle}

def subgroupRatio (g : ℕ) (r : ℝ) (s : ℕ) : ℝ := r^(g-1)/s

lemma mixed_bound [Nonempty ι] [Nonempty β] (D : TraceData e r g) (hr : 1 ≤ r) (hg : 3 ≤ g)
    (t : β ↪ G) {R : ℝ} (h : ∀ b, deficit e (t b) ≤ R) :
    let P := subgroupRatio g r (Fintype.card β)
    Mix g P (((Fintype.card ι:ℝ) - 4*R) / (r + scale g (g-1) * P)) := by
  intro P a ha hs hc
  let c := normalized a g
  let N : ℝ := Fintype.card β
  let S := lengthSq a g
  let A := corr a (g-1) 1
  let B := a 0 * a (g-1)
  let L := scale g (g-1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hr' : 0 < r := by linarith
  have hL : 0 ≤ L := by unfold L scale; positivity
  have hP : 0 ≤ P := by unfold P subgroupRatio; positivity
  have hB : 0 ≤ B := mul_nonneg (ha _ (by omega)) (ha _ (by omega))
  have hS : 0 < S := hs
  have hA : 0 < A := hc
  have hc1 : 0 < c 1 := div_pos hc hs
  have hcB : c (g-1) = B / S := by
    unfold c normalized corr
    rw [show g-1+1-(g-1)=1 by omega, sum_range_one, zero_add]
  have hm := master_formula D hr' (by omega) t h (M := g-1) (by omega)
    (c := c) (fun m hm => div_nonneg (corr_general a ha (by omega : m+1 < g)).1 hs.le)
    hc1 (normalize_positive a (by omega) hs)
  have he := correction_last hr hg c
    (fun m hm => (div_le_one hs).mpr (corr_general a ha hm).2)
  rw [hcB, show r^g = r^(g-1)*r by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at he
  have hg' : 1 ≤ (g:ℝ)-1 := by have : 3 ≤ (g:ℝ) := (by exact_mod_cast hg); linarith
  have hfirst : ((g:ℝ)-1)/c 1 * (1-1/N) * r ≤ ((g:ℝ)-1)/c 1 * r :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (div_nonneg (by linarith) hc1.le) (by simp [hN.le])) hr'.le
  have hu := hm.trans (add_le_add hfirst (div_le_div_of_nonneg_right he (mul_pos hc1 hN).le))
  have hcalc : ((Fintype.card ι:ℝ)-4*R)*A ≤ (((g:ℝ)-1)*S+P*B)*r + L*P*S := by
    have h' := mul_le_mul_of_nonneg_right hu hA.le
    refine h'.trans_eq ?_
    change (((g:ℝ)-1)/(A/S)*r + (B/S*(r^(g-1)*r)+L*r^(g-1))/(A/S*N))*A = _
    change _ = (((g:ℝ)-1)*S+r^(g-1)/N*B)*r + L*(r^(g-1)/N)*S
    field_simp
    ring
  change ((Fintype.card ι:ℝ)-4*R)/(r+L*P)*A ≤ ((g:ℝ)-1)*S + P*B
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have haux : S ≤ ((g:ℝ)-1)*S + P*B := by nlinarith [mul_nonneg hP hB]
  linarith [mul_le_mul_of_nonneg_left haux (mul_nonneg hL hP)]

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
