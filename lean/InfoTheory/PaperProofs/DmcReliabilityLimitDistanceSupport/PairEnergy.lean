import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.TripleGainMain
import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.RankMoment

/-!
# Pair energy and the codebook-level bounds behind Theorem 2

* `pairEnergy C = (1/M) ∑_{i<j} w(x_i, x_j)` (`S(C)`), `w` symmetric;
* `c_n S ≤ T₂ ≤ S` (Lemma 2);
* `T₃ ≤ (1/2) M^κ S^{2-κ}` with `κ = 2 - 3a` (Theorem 1, trace-cube bound, power mean);
* `P_e^{ML}(C) ≥ (1/2) c_n² min{S, (S/M)^κ}` (Lemma 1).
-/

open scoped BigOperators
open Filter Topology Set

universe uα uβ

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory

variable {α : Type uα} {β : Type uβ} [Fintype α] [Fintype β]

/-- Normalized pair energy `S(C) = (1/M) ∑_{i<j} w(x_i, x_j)`. -/
noncomputable def pairEnergy (W : DMC α β) {n M : ℕ} (C : Fin M → Fin n → α) : ℝ :=
  (1 / (M : ℝ)) * ∑ i, ∑ j, if i < j then chernoffCoeff W (C i) (C j) else 0

lemma chernoffFun_symm (W : DMC α β) {n : ℕ} (u v : Fin n → α) (s : ℝ) :
    chernoffFun W u v s = chernoffFun W v u (1 - s) := by
  unfold chernoffFun
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sub_sub_cancel, mul_comm]

lemma chernoffCoeff_symm (W : DMC α β) {n : ℕ} (u v : Fin n → α) :
    chernoffCoeff W u v = chernoffCoeff W v u := by
  unfold chernoffCoeff
  congr 1
  ext z
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    exact ⟨1 - s, ⟨by linarith, by linarith⟩, (chernoffFun_symm W u v s).symm⟩
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    exact ⟨1 - s, ⟨by linarith, by linarith⟩, (chernoffFun_symm W v u s).symm⟩

lemma pairEnergy_eq_ne (W : DMC α β) {n M : ℕ} [NeZero M] (C : Fin M → Fin n → α) :
    pairEnergy W C = (1 / (2 * (M : ℝ))) *
      ∑ i, ∑ j, if i ≠ j then chernoffCoeff W (C i) (C j) else 0 := by
  unfold pairEnergy
  rw [sum_ne_eq_two_sum_lt _ (fun i j => chernoffCoeff_symm W _ _)]
  have : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp

lemma pairEnergy_pos (W : DMC α β) [Nonempty β] (hW : W.IsPositive) {n M : ℕ} (hM : 2 ≤ M)
    (C : Fin M → Fin n → α) : 0 < pairEnergy W C := by
  unfold pairEnergy
  have hMr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  apply mul_pos (by positivity)
  have h01 : (⟨0, by omega⟩ : Fin M) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact (chernoffCoeff_pos W hW _ _).le
    · exact le_rfl) (Finset.mem_univ (⟨0, by omega⟩ : Fin M)))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => by
    split_ifs
    · exact (chernoffCoeff_pos W hW _ _).le
    · exact le_rfl) (Finset.mem_univ (⟨1, by omega⟩ : Fin M)))
  rw [if_pos h01]; exact chernoffCoeff_pos W hW _ _

/-- `c_n S(C) ≤ T₂(C) ≤ S(C)`. -/
lemma T2_sandwich (hTC : TypeClassLowerBound.{0, uβ}) [DecidableEq α] [DecidableEq β]
    [Nonempty α] [Nonempty β] (W : DMC α β) (hW : W.IsPositive) {n M : ℕ} [NeZero M]
    (C : Fin M → Fin n → α) :
    cn W n * pairEnergy W C ≤ T2 W C ∧ T2 W C ≤ pairEnergy W C := by
  rw [pairEnergy_eq_ne]
  have hM : (0 : ℝ) < 2 * M := by
    have : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    linarith
  unfold T2
  constructor
  · rw [← mul_assoc, mul_comm (cn W n), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact (poly_overlap hTC W hW (C i) (C j)).1
    · simp
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · exact (poly_overlap hTC W hW (C i) (C j)).2
    · exact le_rfl

/-- Trace-cube bound `∑_{i,j,k} A_ij A_ik A_jk ≤ (∑ A_ij²)^{3/2}` for symmetric nonnegative `A`. -/
lemma trace_cube_le {M : ℕ} (A : Fin M → Fin M → ℝ) (hA : ∀ i j, A i j = A j i)
    (hA0 : ∀ i j, 0 ≤ A i j) :
    ∑ i, ∑ j, ∑ k, A i j * A i k * A j k ≤ (∑ i, ∑ j, A i j ^ 2) ^ (3 / 2 : ℝ) := by
  set F := ∑ i, ∑ j, A i j ^ 2 with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  set B : Fin M → Fin M → ℝ := fun i k => ∑ j, A i j * A j k
  have hL : ∑ i, ∑ j, ∑ k, A i j * A i k * A j k = ∑ i, ∑ k, A i k * B i k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [B, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hB2 : ∀ i k, B i k ^ 2 ≤ (∑ j, A i j ^ 2) * (∑ j, A k j ^ 2) := by
    intro i k
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => A j k)
    simp only [B]
    calc (∑ j, A i j * A j k) ^ 2 ≤ (∑ j, A i j ^ 2) * ∑ j, A j k ^ 2 := this
      _ = _ := by simp_rw [hA _ k]
  have hBsum : ∑ i, ∑ k, B i k ^ 2 ≤ F ^ 2 := by
    calc ∑ i, ∑ k, B i k ^ 2 ≤ ∑ i, ∑ k, (∑ j, A i j ^ 2) * (∑ j, A k j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hB2 i k
      _ = F ^ 2 := by rw [hF, sq, Finset.sum_mul_sum]
  have hCS : (∑ i, ∑ k, A i k * B i k) ^ 2 ≤ F * F ^ 2 := by
    simp_rw [← Fintype.sum_prod_type']
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M × Fin M))
      (fun p => A p.1 p.2) (fun p => B p.1 p.2)
    refine this.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hF0)
    · rw [Fintype.sum_prod_type]
    · rw [Fintype.sum_prod_type]; exact hBsum
  rw [hL]
  have h3 : (F ^ (3 / 2 : ℝ)) ^ 2 = F * F ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hF0]; norm_num
    ring
  have hpos : 0 ≤ F ^ (3 / 2 : ℝ) := Real.rpow_nonneg hF0 _
  nlinarith [sq_nonneg (∑ i, ∑ k, A i k * B i k - F ^ (3 / 2 : ℝ)),
    sq_nonneg (∑ i, ∑ k, A i k * B i k + F ^ (3 / 2 : ℝ))]

/-- Power mean: `∑_{k ∈ s} x_k^p ≤ |s|^{1-p} (∑ x_k)^p` for `0 < p ≤ 1`, `x ≥ 0`. -/
lemma sum_rpow_le_card {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑ k ∈ s, x k ^ p ≤ (s.card : ℝ) ^ (1 - p) * (∑ k ∈ s, x k) ^ p := by
  have hq : 1 ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
  have h := Real.rpow_sum_le_const_mul_sum_rpow (s := s) (f := fun k => x k ^ p) hq
  simp only [abs_of_nonneg (Real.rpow_nonneg (hx _) _)] at h
  have hxp : ∀ k, (x k ^ p) ^ (1 / p) = x k := fun k => by
    rw [← Real.rpow_mul (hx k), mul_one_div_cancel hp0.ne', Real.rpow_one]
  simp_rw [hxp] at h
  set Sp := ∑ k ∈ s, x k ^ p
  have hSp0 : 0 ≤ Sp := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hx k) _
  have hc0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have := Real.rpow_le_rpow (Real.rpow_nonneg hSp0 _) h hp0.le
  rw [← Real.rpow_mul hSp0, one_div_mul_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hc0 _) (Finset.sum_nonneg fun k _ => hx k),
    ← Real.rpow_mul hc0] at this
  have e : (1 / p - 1) * p = 1 - p := by rw [sub_mul, one_div_mul_cancel hp0.ne', one_mul]
  rwa [e] at this

/-- `T₃(C) ≤ (1/2) M^κ S(C)^{2-κ}` with `κ = 2 - 3a`. -/
lemma T3_le (W : DMC α β) [Nonempty β] (hW : W.IsPositive) {a : ℝ} (ha1 : 1 / 3 < a)
    (ha2 : a ≤ 1 / 2)
    (hgain : ∀ (n : ℕ) (x₁ x₂ x₃ : Fin n → α), overlap3 W x₁ x₂ x₃ ≤
      (chernoffCoeff W x₁ x₂ * chernoffCoeff W x₁ x₃ * chernoffCoeff W x₂ x₃) ^ a)
    {n M : ℕ} [NeZero M] (C : Fin M → Fin n → α) :
    T3 W C ≤ (1 / 2) * (M : ℝ) ^ (2 - 3 * a) * pairEnergy W C ^ (3 * a) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  set w : Fin M → Fin M → ℝ := fun i j => chernoffCoeff W (C i) (C j) with hw
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => (chernoffCoeff_pos W hW _ _).le
  set A : Fin M → Fin M → ℝ := fun i j => if i = j then 0 else w i j ^ a with hA
  have hA0 : ∀ i j, 0 ≤ A i j := fun i j => by
    simp only [hA]; split_ifs; exact le_rfl; exact Real.rpow_nonneg (hw0 i j) _
  have hAs : ∀ i j, A i j = A j i := fun i j => by
    simp only [hA, hw]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [chernoffCoeff_symm]
  -- step 1: termwise triple gain
  have hstep1 : T3 W C ≤ (1 / (6 * (M : ℝ))) * ∑ i, ∑ j, ∑ k, A i j * A i k * A j k := by
    unfold T3
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum
      fun j _ => Finset.sum_le_sum fun k _ => ?_) (by positivity)
    split_ifs with hd
    · obtain ⟨hij, hjk, hik⟩ := hd
      simp only [hA, hij, hjk, hik, if_false]
      calc _ = overlap3 W (C i) (C j) (C k) := rfl
        _ ≤ (w i j * w i k * w j k) ^ a := hgain n _ _ _
        _ = _ := by
          rw [Real.mul_rpow (mul_nonneg (hw0 _ _) (hw0 _ _)) (hw0 _ _),
            Real.mul_rpow (hw0 _ _) (hw0 _ _)]
    · exact mul_nonneg (mul_nonneg (hA0 _ _) (hA0 _ _)) (hA0 _ _)
  -- step 2: trace-cube
  have hstep2 := trace_cube_le A hAs hA0
  -- step 3: power mean on off-diagonal entries
  set Soff := ∑ i, ∑ j, if i ≠ j then w i j else 0 with hSoff
  have hSoffS : Soff = 2 * M * pairEnergy W C := by
    rw [pairEnergy_eq_ne]; field_simp; try rfl
  have hF : ∑ i, ∑ j, A i j ^ 2 ≤ ((M : ℝ) ^ 2) ^ (1 - 2 * a) * Soff ^ (2 * a) := by
    set off := (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 ≠ p.2)
    have hA2 : ∑ i, ∑ j, A i j ^ 2 = ∑ p ∈ off, w p.1 p.2 ^ (2 * a) := by
      rw [Finset.sum_filter, ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p.1 = p.2
      · simp [hA, h]
      · simp only [hA, h, if_false, ne_eq, not_false_eq_true, if_true, ite_true, ite_false]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hw0 _ _)]
        congr 1; push_cast; ring
    have hSo : Soff = ∑ p ∈ off, w p.1 p.2 := by
      rw [hSoff, Finset.sum_filter, ← Fintype.sum_prod_type']
    have hcard : (off.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have : off.card ≤ M ^ 2 := by
        calc off.card ≤ (Finset.univ : Finset (Fin M × Fin M)).card := Finset.card_filter_le _ _
          _ = M ^ 2 := by simp [sq]
      exact_mod_cast this
    rw [hA2, hSo]
    have hpm := sum_rpow_le_card off (fun p => w p.1 p.2) (fun p => hw0 _ _)
      (p := 2 * a) (by linarith) (by linarith)
    refine hpm.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg
      (Finset.sum_nonneg fun p _ => hw0 _ _) _))
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by linarith)
  -- assemble
  have hS0 : 0 ≤ pairEnergy W C := by
    rw [pairEnergy_eq_ne]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs; exact hw0 _ _; exact le_rfl)
  set S := pairEnergy W C
  have hFS : ((M : ℝ) ^ 2) ^ (1 - 2 * a) * Soff ^ (2 * a) =
      (2 : ℝ) ^ (2 * a) * (M : ℝ) ^ (2 - 2 * a) * S ^ (2 * a) := by
    rw [hSoffS, Real.mul_rpow (by positivity) hS0, Real.mul_rpow (by norm_num) hMpos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    have : (M : ℝ) ^ ((2 : ℕ) * (1 - 2 * a) : ℝ) * (M : ℝ) ^ (2 * a) = (M : ℝ) ^ (2 - 2 * a) := by
      rw [← Real.rpow_add hMpos]; congr 1; push_cast; ring
    rw [← this]; ring
  have hF0 : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hpow : (∑ i, ∑ j, A i j ^ 2) ^ (3 / 2 : ℝ) ≤
      ((2 : ℝ) ^ (2 * a) * (M : ℝ) ^ (2 - 2 * a) * S ^ (2 * a)) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow hF0 (hFS ▸ hF) (by norm_num)
  have hexp : ((2 : ℝ) ^ (2 * a) * (M : ℝ) ^ (2 - 2 * a) * S ^ (2 * a)) ^ (3 / 2 : ℝ) =
      (2 : ℝ) ^ (3 * a) * (M : ℝ) ^ (3 - 3 * a) * S ^ (3 * a) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hS0 _),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul hMpos.le, ← Real.rpow_mul hS0]
    have e1 : 2 * a * (3 / 2 : ℝ) = 3 * a := by ring
    have e2 : (2 - 2 * a) * (3 / 2 : ℝ) = 3 - 3 * a := by ring
    rw [e1, e2]
  have h23 : (2 : ℝ) ^ (3 * a) ≤ 3 := by
    calc (2 : ℝ) ^ (3 * a) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 3 := by
          have h : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (3 / 2 : ℝ)]
  calc T3 W C ≤ (1 / (6 * (M : ℝ))) * ∑ i, ∑ j, ∑ k, A i j * A i k * A j k := hstep1
    _ ≤ (1 / (6 * (M : ℝ))) * ((2 : ℝ) ^ (3 * a) * (M : ℝ) ^ (3 - 3 * a) * S ^ (3 * a)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hexp]; exact hstep2.trans hpow
    _ = ((2 : ℝ) ^ (3 * a) / 6) * ((M : ℝ) ^ (3 - 3 * a) / M) * S ^ (3 * a) := by ring
    _ = ((2 : ℝ) ^ (3 * a) / 6) * (M : ℝ) ^ (2 - 3 * a) * S ^ (3 * a) := by
        congr 2
        rw [show (3 - 3 * a) = (2 - 3 * a) + 1 by ring, Real.rpow_add hMpos, Real.rpow_one]
        field_simp
    _ ≤ (1 / 2) * (M : ℝ) ^ (2 - 3 * a) * S ^ (3 * a) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hS0 _)
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hMpos.le _)
        linarith

/-- `P_e^{ML}(C) ≥ (1/2) c² min{S, (S/M)^κ}` given `T₂ ≥ c S`, the rank moments and the
`T₃` bound. -/
lemma mlError_ge_of_bounds {P T₂ T₃ S M c κ : ℝ} (hS : 0 < S) (hM : 0 < M) (hc0 : 0 < c)
    (hc1 : c ≤ 1) (hκ0 : 0 < κ) (hrank : T₂ ^ 2 ≤ P * (T₂ + 2 * T₃)) (hT2 : c * S ≤ T₂)
    (hT3 : T₃ ≤ (1 / 2) * M ^ κ * S ^ (2 - κ)) (hT3' : 0 ≤ T₃) :
    (1 / 2) * c ^ 2 * min S ((S / M) ^ κ) ≤ P := by
  have hT2pos : 0 < T₂ := lt_of_lt_of_le (mul_pos hc0 hS) hT2
  have hden : 0 < T₂ + 2 * T₃ := by linarith
  have hP : T₂ ^ 2 / (T₂ + 2 * T₃) ≤ P := by rw [div_le_iff₀ hden]; exact hrank
  set D := M ^ κ * S ^ (2 - κ)
  have hD : 0 < D := by positivity
  have h2T3 : 2 * T₃ ≤ D := by simp only [D]; linarith
  -- monotonicity of x ↦ x²/(x + D)
  have hmono : (c * S) ^ 2 / (c * S + D) ≤ T₂ ^ 2 / (T₂ + 2 * T₃) := by
    calc (c * S) ^ 2 / (c * S + D) ≤ T₂ ^ 2 / (T₂ + D) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hcS : 0 < c * S := mul_pos hc0 hS
          nlinarith [mul_nonneg (mul_nonneg hcS.le hT2pos.le) (sub_nonneg.mpr hT2),
            mul_nonneg hD.le (mul_nonneg (sub_nonneg.mpr hT2) (by linarith : 0 ≤ T₂ + c * S))]
      _ ≤ T₂ ^ 2 / (T₂ + 2 * T₃) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden (by linarith)
  have hkey : (c * S) ^ 2 / (c * S + D) ≥ (1 / 2) * min (c * S) (c ^ 2 * S ^ 2 / D) := by
    rcases le_total D (c * S) with h | h
    · calc (1 / 2) * min (c * S) (c ^ 2 * S ^ 2 / D) ≤ (1 / 2) * (c * S) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
        _ ≤ (c * S) ^ 2 / (c * S + D) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith [mul_pos hc0 hS]
    · calc (1 / 2) * min (c * S) (c ^ 2 * S ^ 2 / D) ≤ (1 / 2) * (c ^ 2 * S ^ 2 / D) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ ≤ (c * S) ^ 2 / (c * S + D) := by
            rw [show (1 / 2 : ℝ) * (c ^ 2 * S ^ 2 / D) = c ^ 2 * S ^ 2 / (2 * D) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg (c * S), mul_pos hc0 hS]
  have hDexp : c ^ 2 * S ^ 2 / D = c ^ 2 * (S / M) ^ κ := by
    simp only [D]
    rw [Real.div_rpow hS.le hM.le, Real.rpow_sub hS, Real.rpow_two]
    field_simp
  have hmin : c ^ 2 * min S ((S / M) ^ κ) ≤ min (c * S) (c ^ 2 * (S / M) ^ κ) := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg c)]
    exact min_le_min (by nlinarith [mul_pos hc0 hS]) le_rfl
  rw [hDexp] at hkey
  calc (1 / 2) * c ^ 2 * min S ((S / M) ^ κ) = (1 / 2) * (c ^ 2 * min S ((S / M) ^ κ)) := by ring
    _ ≤ (1 / 2) * min (c * S) (c ^ 2 * (S / M) ^ κ) :=
        mul_le_mul_of_nonneg_left hmin (by norm_num)
    _ ≤ (c * S) ^ 2 / (c * S + D) := hkey
    _ ≤ _ := hmono.trans hP

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
