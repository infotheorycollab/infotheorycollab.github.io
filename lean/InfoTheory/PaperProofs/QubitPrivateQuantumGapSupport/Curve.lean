import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.SplitBound

/-! Real-variable facts about the boundary curve along a spectral ray. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap

/-- `t ^ (3/2) (1 - t) ^ (1/2) - sqrt 3 t ^ 2` -/
def kk (t : ℝ) : ℝ := t * Real.sqrt (t * (1 - t)) - Real.sqrt 3 * t^2

def kk' (t : ℝ) : ℝ := Real.sqrt (t * (1 - t)) + t * ((1 - 2 * t) / (2 * Real.sqrt (t * (1 - t)))) -
  2 * Real.sqrt 3 * t

lemma root_deriv {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (fun t : ℝ => Real.sqrt (t * (1 - t))) ((1 - 2 * t) / (2 * Real.sqrt (t * (1 - t)))) t := by
  have h : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t) t := by
    have := (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)
    refine this.congr_deriv ?_
    simp; ring
  exact h.sqrt (mul_pos h0 (by linarith)).ne'

lemma kk_deriv {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : HasDerivAt kk (kk' t) t := by
  have h := ((hasDerivAt_id t).mul (root_deriv h0 h1)).sub
    (((hasDerivAt_pow 2 t)).const_mul (Real.sqrt 3))
  refine h.congr_deriv ?_
  simp [kk']; ring

lemma kk'_deriv {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : HasDerivAt kk'
    ((1 - 2 * t) / (2 * Real.sqrt (t * (1 - t))) + ((1 - 2 * t) / (2 * Real.sqrt (t * (1 - t))) +
      t * ((-2 * (2 * Real.sqrt (t * (1 - t))) - (1 - 2 * t) * (2 * ((1 - 2 * t) /
        (2 * Real.sqrt (t * (1 - t)))))) / (2 * Real.sqrt (t * (1 - t)))^2)) - 2 * Real.sqrt 3) t := by
  have hs : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr (mul_pos h0 (by linarith))
  have hr := root_deriv h0 h1
  have hn : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := by
    have := ((hasDerivAt_id t).const_mul 2).const_sub 1
    simpa using this
  have hq := hn.div (hr.const_mul 2) (by positivity)
  have h := (hr.add ((hasDerivAt_id t).mul hq)).sub ((hasDerivAt_id t).const_mul (2 * Real.sqrt 3))
  refine h.congr_deriv ?_
  simp

lemma kk_concave : ConcaveOn ℝ (Set.Icc (2/25) (1/2)) kk := by
  have hc : Continuous kk := by unfold kk; fun_prop
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) hc.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (kk_deriv (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    have hd : Set.EqOn (deriv kk) kk' (Set.Ioo (2/25) (1/2)) := fun t ht =>
      (kk_deriv (by linarith [ht.1]) (by linarith [ht.2])).deriv
    refine AntitoneOn.congr ?_ hd.symm
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
    · exact fun t ht => (kk'_deriv (by linarith [ht.1])
        (by linarith [ht.2])).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun t ht => (kk'_deriv (by linarith [ht.1])
        (by linarith [ht.2])).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro t ht
      have h0 : 0 < t := by linarith [ht.1]
      have h1 : t < 1 := by linarith [ht.2]
      rw [(kk'_deriv h0 h1).deriv]
      have hp : 0 < t * (1 - t) := mul_pos h0 (by linarith)
      have hs : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr hp
      have hs2 : Real.sqrt (t * (1 - t)) ^ 2 = t * (1 - t) := Real.sq_sqrt hp.le
      set s := Real.sqrt (t * (1 - t))
      have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h32 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hb : (1 - 3 * t) ≤ 2 * Real.sqrt 3 * s := by
        by_contra! hh
        have hpos : 0 ≤ 2 * Real.sqrt 3 * s := by positivity
        have h4 : (2 * Real.sqrt 3 * s)^2 < (1 - 3 * t)^2 := pow_lt_pow_left₀ hh hpos (by norm_num)
        have h5 : (2 * Real.sqrt 3 * s)^2 = 12 * (t * (1 - t)) := by
          rw [mul_pow, mul_pow, h32, hs2]; ring
        rw [h5] at h4
        nlinarith [ht.1, ht.2]
      have he : (1 - 2 * t) / (2 * s) + ((1 - 2 * t) / (2 * s) +
          t * ((-2 * (2 * s) - (1 - 2 * t) * (2 * ((1 - 2 * t) / (2 * s)))) / (2 * s)^2)) =
          (1 - 3 * t) / s - t * (1 - 2 * t)^2 / (4 * s^3) := by
        field_simp
        ring
      rw [he]
      have h6 : 0 ≤ t * (1 - 2 * t)^2 / (4 * s^3) := by positivity
      have h7 : (1 - 3 * t) / s ≤ 2 * Real.sqrt 3 := by rwa [div_le_iff₀ hs]
      linarith

/-- The three tail probabilities as squares, and the quantities built from them. -/
structure Tail where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  sum : a^2 + b^2 + c^2 = 1

namespace Tail
variable (q : Tail)

def r : ℝ := q.a + q.b + q.c
def m : ℝ := q.r^2
def A : ℝ := 1 / (1 + q.m)
def H : ℝ := negPLogP (q.a^2) + negPLogP (q.b^2) + negPLogP (q.c^2)
def ray (t : ℝ) : Fin 4 → ℝ := ![1 - t, t * q.a^2, t * q.b^2, t * q.c^2]

/-- Four times the receiver determinant at the extendibility boundary. -/
def y (t : ℝ) : ℝ := 2 * (1 - ((1-t)^2 + t^2 * (q.a^4 + q.b^4 + q.c^4)) +
  4 * (q.a * q.b * q.c * (t * Real.sqrt (t * (1 - t)))))

lemma r_nonneg : 0 ≤ q.r := add_nonneg (add_nonneg q.ha q.hb) q.hc

lemma m_ge : 1 ≤ q.m := by
  have := q.sum; have := mul_nonneg q.ha q.hb; have := mul_nonneg q.hb q.hc
  have := mul_nonneg q.ha q.hc
  unfold m r; nlinarith

lemma m_le : q.m ≤ 3 := by
  have := q.sum
  unfold m r
  nlinarith [sq_nonneg (q.a - q.b), sq_nonneg (q.b - q.c), sq_nonneg (q.a - q.c)]

lemma A_pos : 0 < q.A := by have := q.m_ge; unfold A; positivity
lemma A_le : q.A ≤ 1/2 := by
  have := q.m_ge
  unfold A; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma A_eq : q.A * (1 + q.m) = 1 := by
  have := q.m_ge; unfold A; field_simp

lemma y_A : q.y q.A = 1 := by
  have hA := q.A_eq
  have hp := q.A_pos
  have h1 : 1 - q.A = q.r^2 * q.A := by unfold m at hA; linarith
  have hs : Real.sqrt (q.A * (1 - q.A)) = q.r * q.A := by
    rw [h1, show q.A * (q.r^2 * q.A) = (q.r * q.A)^2 by ring]
    exact Real.sqrt_sq (mul_nonneg q.r_nonneg hp.le)
  unfold y
  rw [hs, h1]
  have hr : q.A^2 * (1 + q.r^2)^2 = 1 := by
    rw [← mul_pow]; unfold m at hA; rw [hA]; ring
  have hc : q.c^2 = 1 - q.a^2 - q.b^2 := by linarith [q.sum]
  have key : (1 + q.r^2)^2 = 2 * (q.r^4 + (q.a^4 + q.b^4 + q.c^4) - 4 * q.r * (q.a * q.b * q.c)) := by
    have h2 : (1 + q.r^2)^2 = ((q.a^2 + q.b^2 + q.c^2) + q.r^2)^2 := by rw [q.sum]
    rw [h2]; unfold r; ring
  rw [key] at hr
  linear_combination hr * (-1)

lemma y_ge {t : ℝ} (h0 : 0 ≤ t) : 4 * (t * (1 - t)) ≤ q.y t := by
  have h4 : q.a^4 + q.b^4 + q.c^4 ≤ 1 := by
    have h2 : (q.a^2 + q.b^2 + q.c^2)^2 = 1 := by rw [q.sum]; ring
    nlinarith [mul_nonneg (sq_nonneg q.a) (sq_nonneg q.b), mul_nonneg (sq_nonneg q.b) (sq_nonneg q.c),
      mul_nonneg (sq_nonneg q.a) (sq_nonneg q.c)]
  have h5 : 0 ≤ q.a * q.b * q.c * (t * Real.sqrt (t * (1 - t))) :=
    mul_nonneg (mul_nonneg (mul_nonneg q.ha q.hb) q.hc) (mul_nonneg h0 (Real.sqrt_nonneg _))
  unfold y
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg t)]

lemma cube_le : Real.sqrt 27 * (q.a * q.b * q.c) ≤ 1 := by
  have h3 : 27 * (q.a * q.b * q.c)^2 ≤ 1 := by
    have h := q.sum
    have hh : 27 * (q.a^2 * q.b^2 * q.c^2) ≤ (q.a^2 + q.b^2 + q.c^2)^3 := by
      nlinarith [mul_nonneg (sq_nonneg q.a) (sq_nonneg (q.b^2 - q.c^2)),
        mul_nonneg (sq_nonneg q.b) (sq_nonneg (q.a^2 - q.c^2)),
        mul_nonneg (sq_nonneg q.c) (sq_nonneg (q.a^2 - q.b^2)),
        mul_nonneg (add_nonneg (add_nonneg (sq_nonneg q.a) (sq_nonneg q.b)) (sq_nonneg q.c))
          (add_nonneg (add_nonneg (sq_nonneg (q.a^2 - q.b^2)) (sq_nonneg (q.b^2 - q.c^2)))
            (sq_nonneg (q.a^2 - q.c^2)))]
    rw [h] at hh; nlinarith
  have h4 : (Real.sqrt 27 * (q.a * q.b * q.c))^2 ≤ 1^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg q.ha q.hb) q.hc))
    zero_le_one).mp h4

lemma y_concave : ConcaveOn ℝ (Set.Icc (2/25) (1/2)) q.y := by
  set k := q.a * q.b * q.c with hk
  have hk0 : 0 ≤ k := mul_nonneg (mul_nonneg q.ha q.hb) q.hc
  have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    rw [show (27:ℝ) = 3^2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hk1 : 3 * Real.sqrt 3 * k ≤ 1 := by rw [← h27]; exact q.cube_le
  have hQ : 1/3 ≤ q.a^4 + q.b^4 + q.c^4 := by
    have h2 : (q.a^2 + q.b^2 + q.c^2)^2 = 1 := by rw [q.sum]; ring
    nlinarith [sq_nonneg (q.a^2 - q.b^2), sq_nonneg (q.b^2 - q.c^2), sq_nonneg (q.a^2 - q.c^2)]
  set Q := q.a^4 + q.b^4 + q.c^4 with hQd
  have hcoef : 0 ≤ 2 * (1 + Q) - 8 * k * Real.sqrt 3 := by nlinarith
  have h1 := kk_concave.smul (c := 8 * k) (by positivity)
  have h2 : ConcaveOn ℝ (Set.Icc (2/25:ℝ) (1/2))
      (fun t => 4 * t - (2 * (1 + Q) - 8 * k * Real.sqrt 3) * t^2) := by
    refine ⟨convex_Icc _ _, fun u _ v _ a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg hcoef (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v)))]
  refine (h1.add h2).congr fun t _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kk, y, ← hk, ← hQd]
  ring

/-- Below the vanishing point the boundary value is less than one only on the left of `A`. -/
lemma lt_A {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (hy : q.y t < 1) (ha : t * q.a^2 ≤ 1 - t)
    (hb : t * q.b^2 ≤ 1 - t) (hc : t * q.c^2 ≤ 1 - t) : t < q.A := by
  by_contra! hA
  apply hy.not_ge
  have hm : 1 ≤ t * (1 + q.m) := by
    have hm0 : (0:ℝ) ≤ 1 + q.m := by linarith [q.m_ge]
    have := mul_le_mul_of_nonneg_right hA hm0
    rwa [q.A_eq] at this
  set u := Real.sqrt t
  set v := Real.sqrt (1 - t)
  have hu : u^2 = t := Real.sq_sqrt h0.le
  have hv : v^2 = 1 - t := Real.sq_sqrt (by linarith)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hs : Real.sqrt (t * (1 - t)) = u * v := Real.sqrt_mul h0.le _
  have cmp {z : ℝ} (hz : 0 ≤ z) (h : t * z^2 ≤ 1 - t) : u * z ≤ v := by
    have : (u * z)^2 ≤ v^2 := by rw [mul_pow, hu, hv]; exact h
    exact (sq_le_sq₀ (mul_nonneg hu0 hz) hv0).mp this
  have h2 := cmp q.ha ha
  have h3 := cmp q.hb hb
  have h4 := cmp q.hc hc
  have h5 : v ≤ u * q.r := by
    have : v^2 ≤ (u * q.r)^2 := by rw [mul_pow, hu, hv]; unfold m at hm; linarith
    exact (sq_le_sq₀ hv0 (mul_nonneg hu0 q.r_nonneg)).mp this
  have a0 := mul_nonneg hu0 q.ha
  have b0 := mul_nonneg hu0 q.hb
  have c0 := mul_nonneg hu0 q.hc
  unfold r at h5
  have hprod : 0 ≤ (u * q.a + u * q.b + u * q.c - v) * (v - u * q.a + u * q.b + u * q.c) *
      ((v + u * q.a - u * q.b + u * q.c) * (v + u * q.a + u * q.b - u * q.c)) := by
    apply mul_nonneg <;> apply mul_nonneg <;> linarith
  have hone : v^2 + (u * q.a)^2 + (u * q.b)^2 + (u * q.c)^2 = 1 := by
    have := q.sum
    simp only [mul_pow, hu, hv]
    linear_combination t * this
  have heron : (u * q.a + u * q.b + u * q.c - v) * (v - u * q.a + u * q.b + u * q.c) *
      ((v + u * q.a - u * q.b + u * q.c) * (v + u * q.a + u * q.b - u * q.c)) =
      (v^2 + (u * q.a)^2 + (u * q.b)^2 + (u * q.c)^2)^2 -
        2 * (v^4 + (u * q.a)^4 + (u * q.b)^4 + (u * q.c)^4) +
        8 * (v * (u * q.a) * (u * q.b) * (u * q.c)) := by ring
  rw [heron, hone] at hprod
  have hyv : q.y t = 2 * (1 - (v^4 + (u * q.a)^4 + (u * q.b)^4 + (u * q.c)^4) +
      4 * (v * (u * q.a) * (u * q.b) * (u * q.c))) := by
    unfold y
    rw [hs, ← hv, ← hu]; ring
  rw [hyv]; linarith

end Tail
end InfoTheory.PaperProofs.QubitPrivateQuantumGap
