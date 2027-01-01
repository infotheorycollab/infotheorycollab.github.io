module
public import InfoTheory.PaperProofs.HigherGenusMdsAgLengthsSupport.Upper

@[expose] public section
namespace InfoTheory.PaperProofs.HigherGenusMdsAgLengths
noncomputable section
open Finset Real

def lengthSq (a : ℕ → ℝ) (g : ℕ) := ∑ j ∈ range g, a j^2

/-- Homogeneous form of the test-vector inequality in equation (25).
The zero vector and vectors without adjacent mass can be omitted. -/
def Mix (g : ℕ) (P x : ℝ) : Prop :=
  ∀ a : ℕ → ℝ, (∀ i < g, 0 ≤ a i) → 0 < lengthSq a g →
    0 < corr a (g-1) 1 →
      x*corr a (g-1) 1 ≤ ((g:ℝ)-1)*lengthSq a g + P*(a 0*a (g-1))

def alpha (g : ℕ) := √(2/(g:ℝ)) * sin (π/(g:ℝ))
def nextLead (g : ℕ) := ((g:ℝ)-1)/cos (π/((g:ℝ)+1))
def nextRatio (g : ℕ) (P : ℝ) :=
  (((g:ℝ)-1) + 2*sin (π/((g:ℝ)+1))^2/((g:ℝ)+1)*P)/cos (π/((g:ℝ)+1))
def perturb (g : ℕ) (P : ℝ) :=
  lead g - max (lead g - P) 0 ^ 2 * alpha g^2 /
    (4*((g:ℝ)-1)*cos (π/(g:ℝ)) + 2 * max (lead g - P) 0 * alpha g^2)
def phi (g : ℕ) (P : ℝ) :=
  if g = 3 then min 4 (2*√(P/2+2))
  else if g = 4 then min (3*√2) (12/(√(1+24/(P+6))+1))
  else min (lead g) (min (nextRatio g P) (perturb g P))

variable {g : ℕ} {P x : ℝ}

lemma angle_next (hg : 1 ≤ g) : angle (g-1) = π/((g:ℝ)+1) := by
  rw [angle, Nat.cast_sub hg, Nat.cast_one, show (g:ℝ)-1+2=g+1 by ring]

lemma weight_end (M : ℕ) : weight M M = weight M 0 := by
  have he := (angle_spec M).2
  rw [weight, weight, show ((M:ℝ)+1)*angle M = π-angle M by linarith,
    sin_pi_sub, Nat.cast_zero, zero_add, one_mul]

lemma weight_zero (hg : 2 ≤ g) : weight (g-2) 0 = alpha g := by
  rw [weight, angle_shift hg, Nat.cast_sub hg, Nat.cast_ofNat, sub_add_cancel,
    Nat.cast_zero, zero_add, one_mul, alpha]

lemma Mix.next (h : Mix g P x) (hg : 3 ≤ g) : x ≤ nextRatio g P := by
  let M := g-1
  have hM : M+1 = g := Nat.sub_add_cancel (by omega)
  have ha : lengthSq (weight M) g = 1 := by
    simpa only [lengthSq, hM] using weight_normal M
  have hc := (corr_bound M 1 (by omega)).1
  have hu := h (weight M) (fun i hi => (weight_pos (by omega)).le) (by rw [ha]; norm_num) hc
  have hend := corr_last M
  rw [corr, show M+1-M=1 by omega, sum_range_one, zero_add] at hend
  change x*corr (weight M) M 1 ≤ ((g:ℝ)-1)*lengthSq (weight M) g + P*(weight M 0*weight M M) at hu
  rw [ha, mul_one, hend, corr_first] at hu
  dsimp [M] at hu hc
  rw [corr_first, angle_next (by omega)] at hc
  rw [angle_next (by omega), Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one,
    show (g:ℝ)-1+2=g+1 by ring] at hu
  rw [nextRatio, le_div_iff₀ hc]
  convert hu using 1
  ring

lemma Mix.variation (h : Mix g P x) (hg : 3 ≤ g) {t : ℝ} (ht : 0 ≤ t) :
    x*(cos (π/(g:ℝ)) + alpha g*t) ≤ ((g:ℝ)-1)*(1+t^2) + P*(alpha g*t) := by
  let M := g-2
  have hg' : 2 ≤ g := by omega
  have hm : M+1 = g-1 := by unfold M; omega
  have hm' : M+1+1=g := by omega
  let a (j : ℕ) := if j = M+1 then t else weight M j
  have ha (j : ℕ) (hj : j ≤ M) : a j = weight M j := ite_eq_right (by omega)
  have hb : a (M+1) = t := ite_eq_left rfl
  have he : a 0 = alpha g := (ha 0 (by omega)).trans (weight_zero hg')
  have hp (i : ℕ) (hi : i < g) : 0 ≤ a i := by
    by_cases h' : i = M+1
    · rw [h', hb]; exact ht
    rw [ha i (by omega)]
    exact (weight_pos (by omega)).le
  have hn : lengthSq a g = 1+t^2 := by
    rw [lengthSq, ← hm', sum_range_succ, hb, ← weight_normal M]
    congr 1
    exact sum_congr rfl fun j hj => by rw [ha _ (Nat.le_of_lt_succ (mem_range.mp hj))]
  have hc : corr a (g-1) 1 = cos (π/(g:ℝ)) + alpha g*t := by
    rw [← hm, corr, Nat.add_sub_cancel, sum_range_succ, hb, ha _ le_rfl, weight_end,
      ← angle_shift hg', ← corr_first, weight_zero hg']
    congr 1
    rw [corr, Nat.add_sub_cancel]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [ha j (by omega), ha (j+1) (by omega)]
  have hpos : 0 < corr a (g-1) 1 := by
    rw [hc, ← he]
    exact add_pos_of_pos_of_nonneg (cos_pos hg) (mul_nonneg (hp 0 (by omega)) ht)
  have hu := h a hp (by rw [hn]; positivity) hpos
  rwa [hc, hn, he, ← hm, hb] at hu

lemma Mix.basic (h : Mix g P x) (hg : 3 ≤ g) : x ≤ lead g := by
  rw [lead, le_div_iff₀ (cos_pos hg)]
  simpa using h.variation hg (le_refl 0)

lemma Mix.perturbed (h : Mix g P x) (hg : 3 ≤ g) : x ≤ perturb g P := by
  by_cases hP : lead g ≤ P
  · simpa [perturb, max_eq_right (sub_nonpos.mpr hP)] using h.basic hg
  have hG : 0 < (g:ℝ)-1 := by have : 3 ≤ (g:ℝ) := (by exact_mod_cast hg); linarith
  have hD : 0 < lead g-P := sub_pos.mpr (not_le.mp hP)
  have hc := cos_pos hg
  have ha : 0 < alpha g := by
    rw [← weight_zero (show 2 ≤ g by omega)]
    exact weight_pos (Nat.zero_le _)
  let t := (lead g-P)*alpha g / (2*((g:ℝ)-1))
  have ht : 0 < t := by unfold t; positivity
  have hu := h.variation hg ht.le
  have hf : lead g*cos (π/(g:ℝ)) = (g:ℝ)-1 := div_mul_cancel₀ _ hc.ne'
  rw [perturb, max_eq_left hD.le, le_sub_comm, div_le_iff₀ (by positivity)]
  have ht' : t*(2*((g:ℝ)-1)) = (lead g-P)*alpha g := div_mul_cancel₀ _ (by positivity)
  linear_combination 4*((g:ℝ)-1)*hu + ((lead g-P)*alpha g + t*(2*((g:ℝ)-1)) -
    2*(x-P)*alpha g) * ht' - 4*((g:ℝ)-1)*hf

lemma Mix.three (h : Mix 3 P x) (hP : 0 ≤ P) : x ≤ 2*√(P/2+2) := by
  let u := √(P/2+2)
  have hu : 0 < u := by unfold u; positivity
  have he : u^2 = P/2+2 := Real.sq_sqrt (by positivity)
  let a (i : ℕ) := if i=1 then u else (1:ℝ)
  have hh := h a (by intros; unfold a; split <;> positivity)
    (by norm_num [lengthSq, sum_range_succ, a]; positivity)
    (by norm_num [corr, sum_range_succ, a]; positivity)
  norm_num [corr, lengthSq, sum_range_succ, a] at hh
  change x ≤ 2*u
  apply le_of_mul_le_mul_right _ hu
  linarith

lemma Mix.four (h : Mix 4 P x) (hP : 0 ≤ P) : x ≤ 12/(√(1+24/(P+6))+1) := by
  let s := √(1+24/(P+6))
  have hs : 0 < s := by dsimp [s]; positivity
  have he : s^2 = 1+24/(P+6) := Real.sq_sqrt (by positivity)
  have h1 : 1 < s := by nlinarith [show 0 < 24/(P+6) by positivity]
  let u := (s-1)/2
  have hu : 0 < u := by unfold u; linarith
  have hr : (P+6)*u^2 + (P+6)*u = 6 := by
    unfold u
    field_simp at he
    linarith
  let a (i : ℕ) := if i=0 ∨ i=3 then u else 1
  have hh := h a (by intros; unfold a; split <;> positivity)
    (by norm_num [lengthSq, sum_range_succ, a]; positivity)
    (by norm_num [corr, sum_range_succ, a]; positivity)
  norm_num [corr, lengthSq, sum_range_succ, a] at hh
  have hx : x ≤ (P+6)*u := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+2*u by positivity)
    linarith
  refine hx.trans_eq ?_
  change (P+6)*u=12/(s+1)
  rw [eq_div_iff (by positivity)]
  unfold u at *
  linarith

lemma Mix.optimized (h : Mix g P x) (hg : 3 ≤ g) (hP : 0 ≤ P) : x ≤ phi g P := by
  have hb := h.basic hg
  unfold phi
  split_ifs with h3 h4
  · subst g
    exact le_min (by norm_num [lead, Real.cos_pi_div_three] at hb; linarith) (h.three hP)
  · subst g
    refine le_min ?_ (h.four hP)
    norm_num [lead, Real.cos_pi_div_four] at hb
    apply hb.trans_eq
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact le_min hb (le_min (h.next hg) (h.perturbed hg))

end
end InfoTheory.PaperProofs.HigherGenusMdsAgLengths
