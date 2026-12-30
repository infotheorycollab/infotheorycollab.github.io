import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Dual
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Concentration

/-!
# Exponential order of `B_r` and `B'_r` for `n` channel uses

Upper bound by a Chernoff argument (`1 ∧ t ≤ t^s`), lower bound by exponential tilting to
the saddle-point law `V_{r,s}` and Chebyshev's inequality.
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Codebook size `M_n = ⌈2^{nR}⌉`. -/
noncomputable def Msize (R : ℝ) (n : ℕ) : ℕ := Nat.ceil ((2:ℝ) ^ ((n:ℝ) * R))

theorem Msize_ge (R : ℝ) (n : ℕ) : (2:ℝ) ^ ((n:ℝ) * R) ≤ Msize R n := Nat.le_ceil _

theorem Msize_le {R : ℝ} (hR : 0 ≤ R) (n : ℕ) : (Msize R n : ℝ) ≤ 2 * (2:ℝ) ^ ((n:ℝ) * R) := by
  have h1 : 1 ≤ (2:ℝ) ^ ((n:ℝ) * R) := one_le_rpow (by norm_num) (by positivity)
  have := Nat.ceil_lt_add_one (rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) ((n:ℝ) * R))
  unfold Msize; linarith

theorem Msize_pos (R : ℝ) (n : ℕ) : 0 < Msize R n :=
  Nat.ceil_pos.mpr (rpow_pos_of_pos (by norm_num) _)

theorem min_one_le_rpow {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : min 1 t ≤ t ^ s := by
  rcases le_total t 1 with h | h
  · rw [min_eq_right h]; exact self_le_rpow_of_le_one ht h hs1
  · rw [min_eq_left h]; exact one_le_rpow h hs0

theorem M_rpow_le {u M e : ℝ} (hu : 0 < u) (h1 : u ≤ M) (h2 : M ≤ 2 * u) (he : e ≤ 1) :
    M ^ e ≤ 2 * u ^ e := by
  have hue : 0 ≤ u ^ e := rpow_nonneg hu.le e
  rcases le_total 0 e with h | h
  · calc M ^ e ≤ (2 * u) ^ e := rpow_le_rpow (by linarith) h2 h
      _ = (2:ℝ) ^ e * u ^ e := mul_rpow (by norm_num) hu.le
      _ ≤ 2 * u ^ e := by
          apply mul_le_mul_of_nonneg_right _ hue
          calc (2:ℝ) ^ e ≤ (2:ℝ) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) he
            _ = 2 := rpow_one 2
  · calc M ^ e ≤ u ^ e := rpow_le_rpow_of_nonpos hu h1 h
      _ ≤ 2 * u ^ e := by linarith

section Exp

variable (P : X → ℝ) (hP : ∀ x, 0 < P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

theorem Zf_pow {r : ℝ} (hr : 2 ≤ r) (s : ℝ) (n : ℕ) :
    Zf P W r s ^ n = (2:ℝ) ^ ((n:ℝ) * Real.logb 2 (Zf P W r s)) := by
  rw [show (n:ℝ) * Real.logb 2 (Zf P W r s) = Real.logb 2 (Zf P W r s) * n from mul_comm _ _,
    rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
    (Zf_pos P hP hP1 W hW hW1 hν hr s), rpow_natCast]

/-- Chernoff upper bound: `B_r ≤ 2 · 2^{-n φ_r(s;R)}` for every `s ∈ [0,1]`. -/
theorem B_upper {r R : ℝ} (hr : 2 ≤ r) (hR : 0 ≤ R) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) :
    Bfun (prodP P n) (prodW W n) r (Msize R n) ≤ 2 * (2:ℝ) ^ (-((n:ℝ) * phi P W r R s)) := by
  set M : ℝ := ((Msize R n : ℕ) : ℝ)
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (Msize_pos R n)
  have ha := fun x => aMom_pos P hP hP1 W hW hW1 hν hr x
  rw [prod_Bfun P W hW hν]
  have hpt : ∀ x : Fin n → X, min 1 ((∏ k, aMom P W r (x k)) / M ^ r) ≤
      (1 / M ^ (r * s)) * ∏ k, aMom P W r (x k) ^ s := by
    intro x
    have hA : 0 ≤ ∏ k, aMom P W r (x k) := Finset.prod_nonneg fun k _ => (ha _).le
    calc min 1 ((∏ k, aMom P W r (x k)) / M ^ r)
        ≤ ((∏ k, aMom P W r (x k)) / M ^ r) ^ s :=
          min_one_le_rpow (div_nonneg hA (rpow_nonneg hM.le _)) hs.1 hs.2
      _ = _ := by
          rw [div_rpow hA (rpow_nonneg hM.le _), ← rpow_mul hM.le,
            Real.finsetProd_rpow _ _ (fun k _ => (ha _).le)]
          ring
  have hE := iidExp_mono P (fun x => (hP x).le) n hpt
  rw [iidExp_const_mul, iidExp_prod P n (fun _ x => aMom P W r x ^ s)] at hE
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hE
  change _ ≤ (1 / M ^ (r * s)) * Zf P W r s ^ n at hE
  have hu : (0:ℝ) < (2:ℝ) ^ ((n:ℝ) * R) := rpow_pos_of_pos (by norm_num) _
  have hMe := M_rpow_le hu (Msize_ge R n) (Msize_le hR n) (e := 1 - r * s)
    (by nlinarith [hs.1, hs.2])
  have hZ : 0 ≤ Zf P W r s ^ n := pow_nonneg (Zf_pos P hP hP1 W hW hW1 hν hr s).le n
  calc M * iidExp P n (fun x => min 1 ((∏ k, aMom P W r (x k)) / M ^ r))
      ≤ M * ((1 / M ^ (r * s)) * Zf P W r s ^ n) := mul_le_mul_of_nonneg_left hE hM.le
    _ = M ^ (1 - r * s) * Zf P W r s ^ n := by
        rw [rpow_sub hM, rpow_one]; ring
    _ ≤ 2 * ((2:ℝ) ^ ((n:ℝ) * R)) ^ (1 - r * s) * Zf P W r s ^ n :=
        mul_le_mul_of_nonneg_right hMe hZ
    _ = 2 * (2:ℝ) ^ (-((n:ℝ) * phi P W r R s)) := by
        rw [Zf_pow P hP hP1 W hW hW1 hν hr s n, ← rpow_mul (by norm_num), mul_assoc,
          ← rpow_add (by norm_num)]
        unfold phi
        congr 2; ring

/-- Change of measure to the tilted law. -/
theorem change_measure {r : ℝ} (hr : 2 ≤ r) (s : ℝ) (n : ℕ) (F : (Fin n → X) → ℝ) :
    iidExp P n F = Zf P W r s ^ n *
      iidExp (tilt P W r s) n (fun x => (∏ k, aMom P W r (x k) ^ (-s)) * F x) := by
  unfold iidExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hZ := Zf_pos P hP hP1 W hW hW1 hν hr s
  have hpt : ∀ k, P (x k) = Zf P W r s * tilt P W r s (x k) * aMom P W r (x k) ^ (-s) := by
    intro k
    have ha := aMom_pos P hP hP1 W hW hW1 hν hr (x k)
    unfold tilt
    rw [rpow_neg ha.le]
    field_simp [(rpow_pos_of_pos ha s).ne']
  have : ∏ k, P (x k) = Zf P W r s ^ n * ((∏ k, tilt P W r s (x k)) *
      ∏ k, aMom P W r (x k) ^ (-s)) := by
    simp_rw [hpt]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  rw [this]; ring

/-- Tilting lower bound on `B'_r` at a complementary-slackness point. -/
theorem Bprime_lower (hnd : NonDegenerate P W) {r R : ℝ} (hr : 2 ≤ r) (hR : 0 ≤ R) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hsl : max (r * R - hfun P W r (tilt P W r s)) 0 = s * (r * R - hfun P W r (tilt P W r s)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (1 / 2) * (2:ℝ) ^ (-r) * (2:ℝ) ^ (-((n:ℝ) * (phi P W r R s + 2 * δ))) ≤
      Bprime (prodP P n) (prodW W n) r (Msize R n) := by
  classical
  set V := tilt P W r s
  have hVpos := tilt_pos P hP hP1 W hW hW1 hν hr s
  have hV1 := tilt_sum P hP hP1 W hW hW1 hν hr s
  set h := hfun P W r V
  have hh : 0 < h := hfun_pos P hP hP1 W hW hW1 hν hr hnd hVpos
  set g : X → ℝ := fun x => Real.logb 2 (aMom P W r x)
  have hgm : ∑ x, V x * g x = h := rfl
  set Var := ∑ x, V x * (g x - ∑ x', V x' * g x') ^ 2
  have hVar : 0 ≤ Var := Finset.sum_nonneg fun x _ => mul_nonneg (hVpos x).le (sq_nonneg _)
  set δ1 := min δ (h / 2)
  have hδ1 : 0 < δ1 := lt_min hδ (by linarith)
  have hδ1δ : δ1 ≤ δ := min_le_left _ _
  have hδ1h : δ1 ≤ h / 2 := min_le_right _ _
  refine ⟨Nat.ceil (2 * Var / δ1 ^ 2) + Nat.ceil (4 * r / h) + 1, fun n hn => ?_⟩
  have hn1 : 0 < n := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast hn1
  have hnV : 2 * Var / δ1 ^ 2 ≤ n := by
    have := Nat.le_ceil (2 * Var / δ1 ^ 2)
    have : ((Nat.ceil (2 * Var / δ1 ^ 2) : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
    linarith
  have hnh : 4 * r / h ≤ n := by
    have := Nat.le_ceil (4 * r / h)
    have : ((Nat.ceil (4 * r / h) : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
    linarith
  have hnh' : 2 * r ≤ n * (h - δ1) := by
    rw [div_le_iff₀ hh] at hnh; nlinarith
  set M : ℝ := ((Msize R n : ℕ) : ℝ)
  have hM : (0:ℝ) < M := Nat.cast_pos.mpr (Msize_pos R n)
  have hMlo := Msize_ge R n
  have hMhi := Msize_le hR n
  have ha := fun x => aMom_pos P hP hP1 W hW hW1 hν hr x
  -- the event
  set E : (Fin n → X) → Prop := fun x => |∑ k, g (x k) - n * h| ≤ n * δ1
  have hProb : 1 / 2 ≤ iidExp V n (fun x => if E x then 1 else 0) := by
    have hc := chebyshev V (fun x => (hVpos x).le) hV1 g hδ1 hn1
    change 1 - Var / (n * δ1 ^ 2) ≤ iidExp V n (fun c => if E c then 1 else 0) at hc
    have hle : Var / (n * δ1 ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity : (0:ℝ) < δ1 ^ 2)).mp hnV
      nlinarith
    linarith
  -- pointwise bound on the tilted integrand
  set c0 : ℝ := (2:ℝ) ^ (-(s * (n * (h + δ1))) - r - n * max (r * R - h + δ1) 0)
  have hA : ∀ x : Fin n → X, ∏ k, aMom P W r (x k) = (2:ℝ) ^ (∑ k, g (x k)) := by
    intro x
    rw [rpow_sum_of_pos (by norm_num)]
    refine Finset.prod_congr rfl fun k _ => ?_
    exact (Real.rpow_logb (by norm_num) (by norm_num) (ha _)).symm
  have hpt : ∀ x : Fin n → X, c0 * (if E x then 1 else 0) ≤
      (∏ k, aMom P W r (x k) ^ (-s)) *
        (if (4:ℝ) ^ r ≤ ∏ k, aMom P W r (x k) then
          min 1 ((∏ k, aMom P W r (x k)) / M ^ r) else 0) := by
    intro x
    have hA0 : 0 ≤ ∏ k, aMom P W r (x k) := Finset.prod_nonneg fun k _ => (ha _).le
    have hneg : ∏ k, aMom P W r (x k) ^ (-s) = (2:ℝ) ^ (-(s * ∑ k, g (x k))) := by
      rw [Real.finsetProd_rpow _ _ (fun k _ => (ha _).le), hA, ← rpow_mul (by norm_num)]
      ring_nf
    have hnn : 0 ≤ (∏ k, aMom P W r (x k) ^ (-s)) *
        (if (4:ℝ) ^ r ≤ ∏ k, aMom P W r (x k) then
          min 1 ((∏ k, aMom P W r (x k)) / M ^ r) else 0) := by
      apply mul_nonneg (Finset.prod_nonneg fun k _ => rpow_nonneg (ha _).le _)
      split_ifs
      · exact le_min zero_le_one (div_nonneg hA0 (rpow_nonneg hM.le _))
      · exact le_rfl
    by_cases hE : E x
    · simp only [hE, if_true, mul_one]
      have hlo : n * h - n * δ1 ≤ ∑ k, g (x k) := by
        have := (abs_le.mp hE).1; linarith
      have hhi : ∑ k, g (x k) ≤ n * h + n * δ1 := by
        have := (abs_le.mp hE).2; linarith
      have h4 : (4:ℝ) ^ r ≤ ∏ k, aMom P W r (x k) := by
        rw [hA, show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]
        exact rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      rw [if_pos h4, hneg]
      -- lower bound on the truncated ratio
      have hMr : M ^ r ≤ (2:ℝ) ^ (r + r * (n * R)) := by
        calc M ^ r ≤ (2 * (2:ℝ) ^ ((n:ℝ) * R)) ^ r := rpow_le_rpow hM.le hMhi (by linarith)
          _ = (2:ℝ) ^ (r + r * (n * R)) := by
              rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul (by norm_num),
                rpow_add (by norm_num)]
              ring_nf
      have hmin : (2:ℝ) ^ (-r - n * max (r * R - h + δ1) 0) ≤
          min 1 ((∏ k, aMom P W r (x k)) / M ^ r) := by
        apply le_min
        · apply rpow_le_one_of_one_le_of_nonpos (by norm_num)
          have : 0 ≤ n * max (r * R - h + δ1) 0 := mul_nonneg hnr.le (le_max_right _ _)
          linarith
        · rw [le_div_iff₀ (rpow_pos_of_pos hM _)]
          calc (2:ℝ) ^ (-r - n * max (r * R - h + δ1) 0) * M ^ r
              ≤ (2:ℝ) ^ (-r - n * max (r * R - h + δ1) 0) * (2:ℝ) ^ (r + r * (n * R)) :=
                mul_le_mul_of_nonneg_left hMr (rpow_nonneg (by norm_num) _)
            _ = (2:ℝ) ^ (-r - n * max (r * R - h + δ1) 0 + (r + r * (n * R))) :=
                (rpow_add (by norm_num) _ _).symm
            _ ≤ (2:ℝ) ^ (∑ k, g (x k)) := by
                apply rpow_le_rpow_of_exponent_le (by norm_num)
                have : r * R - h + δ1 ≤ max (r * R - h + δ1) 0 := le_max_left _ _
                nlinarith
            _ = ∏ k, aMom P W r (x k) := (hA x).symm
      calc c0 = (2:ℝ) ^ (-(s * (n * (h + δ1)))) * (2:ℝ) ^ (-r - n * max (r * R - h + δ1) 0) := by
            simp only [c0]; rw [← rpow_add (by norm_num)]; ring_nf
        _ ≤ (2:ℝ) ^ (-(s * ∑ k, g (x k))) * min 1 ((∏ k, aMom P W r (x k)) / M ^ r) := by
            apply mul_le_mul _ hmin (rpow_nonneg (by norm_num) _) (rpow_nonneg (by norm_num) _)
            apply rpow_le_rpow_of_exponent_le (by norm_num)
            nlinarith [hs.1]
    · simp only [hE, if_false, mul_zero]; exact hnn
  -- assemble
  rw [prod_Bprime P W hW hν, change_measure P hP hP1 W hW hW1 hν hr s n]
  have hint := iidExp_mono V (fun x => (hVpos x).le) n hpt
  rw [iidExp_const_mul] at hint
  have hc0 : 0 ≤ c0 := rpow_nonneg (by norm_num) _
  have hZn := Zf_pow P hP hP1 W hW hW1 hν hr s n
  have hZ0 : 0 ≤ Zf P W r s ^ n := pow_nonneg (Zf_pos P hP hP1 W hW hW1 hν hr s).le n
  have hstep : (2:ℝ) ^ ((n:ℝ) * R) * Zf P W r s ^ n * (c0 * (1 / 2)) ≤
      M * (Zf P W r s ^ n * iidExp V n (fun x => (∏ k, aMom P W r (x k) ^ (-s)) *
        (if (4:ℝ) ^ r ≤ ∏ k, aMom P W r (x k) then
          min 1 ((∏ k, aMom P W r (x k)) / M ^ r) else 0))) := by
    have h1 : c0 * (1 / 2) ≤ iidExp V n (fun x => (∏ k, aMom P W r (x k) ^ (-s)) *
        (if (4:ℝ) ^ r ≤ ∏ k, aMom P W r (x k) then
          min 1 ((∏ k, aMom P W r (x k)) / M ^ r) else 0)) :=
      le_trans (mul_le_mul_of_nonneg_left hProb hc0) hint
    have h2 : 0 ≤ c0 * (1 / 2) := by positivity
    calc (2:ℝ) ^ ((n:ℝ) * R) * Zf P W r s ^ n * (c0 * (1 / 2))
        ≤ M * Zf P W r s ^ n * (c0 * (1 / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMlo hZ0) h2
      _ ≤ M * Zf P W r s ^ n * iidExp V n _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg hM.le hZ0)
      _ = _ := by ring
  refine le_trans ?_ hstep
  -- exponent bookkeeping
  have hmax : max (r * R - h + δ1) 0 ≤ s * (r * R - h) + δ1 := by
    have : max (r * R - h + δ1) 0 ≤ max (r * R - h) 0 + δ1 := by
      rcases le_total (r * R - h + δ1) 0 with h' | h'
      · rw [max_eq_right h']; linarith [le_max_right (r * R - h) 0]
      · rw [max_eq_left h']; linarith [le_max_left (r * R - h) 0]
    rw [hsl] at this; exact this
  rw [hZn]
  have e1 : (1 / 2) * (2:ℝ) ^ (-r) * (2:ℝ) ^ (-((n:ℝ) * (phi P W r R s + 2 * δ))) =
      (2:ℝ) ^ (-1 - r - (n:ℝ) * (phi P W r R s + 2 * δ)) := by
    rw [show -1 - r - (n:ℝ) * (phi P W r R s + 2 * δ) =
        (-1) + (-r) + (-((n:ℝ) * (phi P W r R s + 2 * δ))) by ring,
      rpow_add (by norm_num), rpow_add (by norm_num), rpow_neg_one]
    ring
  have e2 : (2:ℝ) ^ ((n:ℝ) * R) * (2:ℝ) ^ ((n:ℝ) * Real.logb 2 (Zf P W r s)) * (c0 * (1 / 2)) =
      (2:ℝ) ^ ((n:ℝ) * R + (n:ℝ) * Real.logb 2 (Zf P W r s) +
        (-(s * (n * (h + δ1))) - r - n * max (r * R - h + δ1) 0) + (-1)) := by
    rw [rpow_add (by norm_num), rpow_add (by norm_num), rpow_add (by norm_num), rpow_neg_one]
    simp only [c0]
    ring
  rw [e1, e2]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  unfold phi
  have hsn : 0 ≤ (n:ℝ) * s := mul_nonneg hnr.le hs.1
  nlinarith [mul_le_mul_of_nonneg_left hmax hnr.le, mul_le_mul_of_nonneg_left hδ1δ hnr.le,
    mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hnr.le hδ1.le)]

end Exp

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
