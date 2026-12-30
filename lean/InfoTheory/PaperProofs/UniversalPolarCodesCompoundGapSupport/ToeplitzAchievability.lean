import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.ToeplitzTree
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.TwoChannel

/-!
# Theorem 2: achievability with one stream-major Toeplitz kernel

For `0 < H < 1`, radix `b ≥ 2`, `ℓ ≥ b + 2` and `J ≥ 1` with `‖b^j H‖ > 0` for
`1 ≤ j ≤ J`, one polarizing kernel of size `ℓ` satisfies, for every family of
channels of entropy `H` and every SC decoder with arbitrary ties, the printed
bounds. `KSUTheorem9` (Korada–Şaşoğlu–Urbanke, Theorem 9) is a hypothesis.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Toeplitz

open InfoTheory.Solutions.PolarCodeScalingExponent InfoTheory.Bridge
open InfoTheory.Problems.PolarCodeScalingExponent

/-- `‖y‖`, the distance from `y` to the nearest integer. -/
noncomputable def dnorm (y : ℝ) : ℝ := |y - round y|

theorem dnorm_eq (y : ℝ) : dnorm y = min (Int.fract y) (1 - Int.fract y) := abs_sub_round_eq_min y

theorem dnorm_nonneg (y : ℝ) : 0 ≤ dnorm y := abs_nonneg _

theorem dnorm_le_half (y : ℝ) : dnorm y ≤ 1 / 2 := abs_sub_round y

/-- `Σ_{j=1}^J b^{1-j} / ‖b^j H‖`, summed over `j - 1`. -/
noncomputable def radixSum (b : ℕ) (H : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, ((b : ℝ) ^ j)⁻¹ / dnorm ((b : ℝ) ^ (j + 1) * H)

theorem radixSum_nonneg (b : ℕ) (H : ℝ) (J : ℕ) : 0 ≤ radixSum b H J :=
  Finset.sum_nonneg fun _ _ => div_nonneg (by positivity) (dnorm_nonneg _)

/-- **Lemma 6(2), printed form:** `E D_G(BSC(q)) ≤ 28 b / ‖b x‖`, `x = h₂(q)`. -/
theorem EB_DG_le_dnorm {b T L : ℕ} {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2) (hb : 2 ≤ b) {r : ℕ}
    (hr : r < b) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hx : b * binaryEntropy q = r + z) :
    EB b T (fun B => DG L B T (Rb q h0.le h1) r) ≤ 28 * b / dnorm (b * binaryEntropy q) := by
  refine (EB_DG_le h0 h1 hb hr hz0 hz1 hx).trans ?_
  have hf : Int.fract (b * binaryEntropy q) = z := by
    rw [hx, Int.fract_natCast_add, Int.fract_eq_self.2 ⟨hz0.le, hz1⟩]
  rw [dnorm_eq, hf]
  have hz1' : 0 < 1 - z := by linarith
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hm : 0 < min z (1 - z) := lt_min hz0 hz1'
  have e : 14 * (b : ℝ) / z + 14 * b / (1 - z) = 14 * b / (z * (1 - z)) := by
    field_simp; ring
  rw [e, div_le_div_iff₀ (mul_pos hz0 hz1') hm]
  have h2 : min z (1 - z) ≤ 2 * (z * (1 - z)) := by
    rcases le_total z (1 - z) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 14 * b)]

/-! ### The rate bound from the entropy profile -/

variable {ℓ : ℕ}

theorem rate_ge (hKSU : KSUTheorem9) (hℓ : 0 < ℓ) {G : Fin ℓ → Fin ℓ → ZMod 2}
    (hpol : IsPolarizing ℓ G) {F : Finset FiniteBMS} (hF : F.Nonempty) (D : DecoderFamily ℓ)
    (hD : ∀ W m A, IsSCDecision hℓ G W (D W m A)) {u : ℝ} (J : ℕ)
    (h : ∀ m, maxEntMean G F hF (J + m) ≤ u) :
    1 - u ≤ compoundRate ℓ ↑F (scError hℓ G D) := by
  have hsup : ⨆ k, maxEntMean G F hF k ≤ u := ciSup_le fun k => by
    rcases le_total J k with hk | hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; exact h m
    · exact (maxEntMean_monotone hℓ G hpol.1 hF hk).trans (h 0)
  have hle : 1 - u ≤ 1 - ⨆ k, maxEntMean G F hF k := by linarith
  refine hle.trans (le_of_forall_lt_imp_le_of_dense fun R hR => ?_)
  have h0 : 0 ≤ compoundRate ℓ ↑F (scError hℓ G D) :=
    le_compoundRate le_rfl (compoundAchievable_zero fun W m => (seqBlockError_empty hℓ G W _).le)
  rcases lt_or_ge R 0 with hneg | hnn
  · linarith
  · exact le_compoundRate hnn (compoundAchievable_of_polarizing hKSU hℓ G hpol hF D hD hR)

/-! ### The radix orbit -/

/-- `x_j = {b^j H}`. -/
noncomputable def orb (b : ℕ) (H : ℝ) (j : ℕ) : ℝ := Int.fract ((b : ℝ) ^ j * H)

/-- `r_j = ⌊b x_j⌋`. -/
noncomputable def dig (b : ℕ) (H : ℝ) (j : ℕ) : ℕ := ⌊(b : ℝ) * orb b H j⌋₊

theorem orb_step (b : ℕ) (H : ℝ) (j : ℕ) :
    (b : ℝ) * orb b H j = dig b H j + orb b H (j + 1) := by
  have h0 : 0 ≤ (b : ℝ) * orb b H j := mul_nonneg (Nat.cast_nonneg b) (Int.fract_nonneg _)
  have h1 : orb b H (j + 1) = Int.fract ((b : ℝ) * orb b H j) := by
    have : (b : ℝ) * orb b H j = (b : ℝ) ^ (j + 1) * H - ((b * ⌊(b : ℝ) ^ j * H⌋ : ℤ) : ℝ) := by
      unfold orb Int.fract; push_cast; ring
    rw [this, Int.fract_sub_intCast]; rfl
  rw [h1, dig, natCast_floor_eq_intCast_floor h0]
  exact (Int.floor_add_fract _).symm

theorem dig_lt {b : ℕ} (hb : 0 < b) (H : ℝ) (j : ℕ) : dig b H j < b := by
  have h0 : 0 ≤ (b : ℝ) * orb b H j := mul_nonneg (Nat.cast_nonneg b) (Int.fract_nonneg _)
  rw [dig, Nat.floor_lt h0]
  have : orb b H j < 1 := Int.fract_lt_one _
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  nlinarith

theorem orb_pos {b : ℕ} {H : ℝ} {j : ℕ} (h : 0 < dnorm ((b : ℝ) ^ j * H)) : 0 < orb b H j := by
  rw [dnorm_eq] at h; exact (lt_min_iff.1 h).1

/-- Next ideal state. -/
def nxt (b T L r : ℕ) (a : Fin (b * T + L)) : Option ℝ :=
  match (I b T L).symm a with
  | Sum.inl x => if x.1.val < r then some 1 else if x.1.val = r then none else some 0
  | Sum.inr _ => some 0

theorem nxt_ok (b T L r : ℕ) (a : Fin (b * T + L)) : OK (nxt b T L r a) := by
  unfold nxt OK
  split
  · split_ifs <;> simp
  · simp

theorem nxt_getD (b T L r : ℕ) (z : ℝ) (a : Fin (b * T + L)) :
    (nxt b T L r a).getD z = ideal b T L r z a := by
  unfold nxt ideal idealStream
  rcases (I b T L).symm a with x | t
  · dsimp only; split_ifs <;> rfl
  · rfl

theorem nxt_count {b T L r : ℕ} (hr : r < b) :
    (∑ a, if nxt b T L r a = none then (1 : ℝ) else 0) = T := by
  rw [← (I b T L).sum_comp, Fintype.sum_sum_type]
  have h1 : ∀ t : Fin L, nxt b T L r (I b T L (Sum.inr t)) = some 0 := fun t => by simp [nxt]
  have h2 : ∀ x : Fin b × Fin T, (nxt b T L r (I b T L (Sum.inl x)) = none) ↔ x.1 = ⟨r, hr⟩ := by
    intro x
    rw [Fin.ext_iff]
    simp only [nxt, Equiv.symm_apply_apply]
    split_ifs with h h'
    · simp; omega
    · simp [h']
    · simp [h']
  simp only [h1, h2, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨r, hr⟩ : Fin b)]
  · simp
  · intro m _ hm; simp [hm]
  · simp

/-! ### Theorem 2 -/

theorem inv_pow_sum_le {b : ℕ} (hb : 2 ≤ b) (J : ℕ) :
    ∑ j ∈ Finset.range J, ((b : ℝ) ^ j)⁻¹ ≤ 2 := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h : ∀ J : ℕ, ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j)⁻¹ = 2 - 2 * ((2 : ℝ) ^ J)⁻¹ := by
    intro J
    induction J with
    | zero => simp
    | succ J ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
  calc _ ≤ ∑ j ∈ Finset.range J, ((2 : ℝ) ^ j)⁻¹ :=
        Finset.sum_le_sum fun j _ => inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hbR j)
    _ ≤ 2 := by rw [h]; have : (0 : ℝ) < ((2 : ℝ) ^ J)⁻¹ := by positivity
                linarith

/-- **The kernel of Theorem 2**, with its error against the ideal tree. The same
kernel serves every channel of entropy `H`. -/
theorem exists_good_kernel {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {b J : ℕ} (hb : 2 ≤ b)
    (hℓ : b + 2 ≤ ℓ) (hz : ∀ j, 1 ≤ j → j ≤ J → 0 < dnorm ((b : ℝ) ^ j * H)) :
    ∃ (G : Fin ℓ → Fin ℓ → ZMod 2) (nx : ℕ → Fin ℓ → Option ℝ) (X : ℕ → ℝ) (T : ℕ),
      IsPolarizing ℓ G ∧ (∀ a i, OK (nx a i)) ∧
      (∀ a, (∑ i, if nx a i = none then (1 : ℝ) else 0) = T) ∧
      (T : ℝ) ^ J ≤ ℓ ^ J * ((b : ℝ) ^ J)⁻¹ ∧
      ∀ W : FiniteBMS, W.entropy = H → Err G nx X J 0 none W ≤
        ℓ ^ J * (b / ℓ * (3 + 56 * radixSum b H J)) := by
  have hb0 : 0 < b := by omega
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  -- the shape `ℓ = b T + L`
  obtain ⟨T, L, hT, hL2, hLb, rfl⟩ : ∃ T L, 1 ≤ T ∧ 2 ≤ L ∧ L ≤ b + 1 ∧ ℓ = b * T + L := by
    refine ⟨(ℓ - 2) / b, (ℓ - 2) % b + 2, ?_, by omega, ?_, ?_⟩
    · exact (Nat.one_le_div_iff hb0).2 (by omega)
    · have := Nat.mod_lt (ℓ - 2) hb0; omega
    · have := Nat.div_add_mod (ℓ - 2) b; omega
  have hℓpos : (0 : ℝ) < ((b * T + L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b * T + L)
  -- radix orbit
  have horb0 : orb b H 0 = H := by
    unfold orb; rw [pow_zero, one_mul, Int.fract_eq_self.2 ⟨hH0.le, hH1⟩]
  have hpos : ∀ j, j ≤ J → 0 < orb b H j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [horb0]; exact hH0
    · exact orb_pos (hz j h hj)
  have hlt : ∀ j, orb b H j < 1 := fun j => Int.fract_lt_one _
  -- the BSCs of the interior entropies
  let q : ℕ → ℝ := fun j => invBinaryEntropy (orb b H j)
  have hqI : ∀ j, 0 ≤ q j ∧ q j ≤ 1 / 2 := fun j =>
    invBinaryEntropy_mem_Icc (Int.fract_nonneg _) (hlt j).le
  have hqh : ∀ j, binaryEntropy (q j) = orb b H j := fun j =>
    binaryEntropy_invBinaryEntropy (Int.fract_nonneg _) (hlt j).le
  have hqpos : ∀ j ≤ J, 0 < q j := by
    intro j hj
    refine lt_of_le_of_ne (hqI j).1 fun h => ?_
    have h2 := hqh j
    rw [← h, entropy_zero] at h2
    exact (hpos j hj).ne h2
  -- average over the random Toeplitz map
  let Φ : (ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) → ℝ := fun B =>
    ∑ j ∈ Finset.range J, ((b : ℝ) ^ j)⁻¹ *
      (2 * DG L B T (Rb (q j) (hqI j).1 (hqI j).2) (dig b H j))
  have hΦ : EB b T Φ ≤ 56 * b * radixSum b H J := by
    have h1 : EB b T Φ = ∑ j ∈ Finset.range J, ((b : ℝ) ^ j)⁻¹ *
        (2 * EB b T fun B => DG L B T (Rb (q j) (hqI j).1 (hqI j).2) (dig b H j)) := by
      simp only [Φ]
      unfold EB
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    unfold radixSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjJ := Finset.mem_range.1 hj
    have hstep := orb_step b H j
    have h2 := EB_DG_le_dnorm (T := T) (L := L) (hqpos j hjJ.le) (hqI j).2 hb (dig_lt hb0 H j)
      (hpos (j + 1) hjJ) (hlt (j + 1)) (by rw [hqh]; exact hstep)
    have h3 : dnorm (b * binaryEntropy (q j)) = dnorm ((b : ℝ) ^ (j + 1) * H) := by
      rw [dnorm_eq, dnorm_eq, hqh, hstep, Int.fract_natCast_add]
      unfold orb
      rw [Int.fract_fract]
    rw [h3] at h2
    calc ((b : ℝ) ^ j)⁻¹ * (2 * _) ≤ ((b : ℝ) ^ j)⁻¹ *
          (2 * (28 * b / dnorm ((b : ℝ) ^ (j + 1) * H))) := by gcongr
      _ = _ := by ring
  obtain ⟨B, hBu, hBΦ⟩ := EB_exists (by omega : 0 < T) hΦ
  obtain ⟨G, hpol, hG⟩ := exists_kernel (T := T) hL2 hBu
  let cost : ℕ → ℝ := fun j => 2 * DG L B T (Rb (q j) (hqI j).1 (hqI j).2) (dig b H j) + L
  have hTcount : ∀ a, (∑ i, if nxt b T L (dig b H a) i = none then (1 : ℝ) else 0) = T :=
    fun a => nxt_count (dig_lt hb0 H a)
  have hTb : (T : ℝ) / ((b * T + L : ℕ) : ℝ) ≤ (b : ℝ)⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hℓpos (by linarith)]
    push_cast; nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hTpow : ∀ j : ℕ, (T : ℝ) ^ j ≤ ((b * T + L : ℕ) : ℝ) ^ j * ((b : ℝ) ^ j)⁻¹ := by
    intro j
    have := pow_le_pow_left₀ (by positivity) hTb j
    rw [div_pow, div_le_iff₀ (by positivity), inv_pow] at this
    linarith
  refine ⟨G, fun a => nxt b T L (dig b H a), orb b H, T, hpol, fun a i => nxt_ok _ _ _ _ _, hTcount,
    hTpow J, fun W hW => ?_⟩
  have hcost0 : ∀ j < J, 0 ≤ cost j := by
    intro j hj
    have h := profile_bound (Rb (q j) (hqI j).1 (hqI j).2) hG (dig_lt hb0 H j)
      (z := orb b H (j + 1)) (by rw [Rb_entropy, hqh]; exact orb_step b H j)
    exact (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h
  have hErr := Err_le hpol.1 (fun a i => nxt_ok b T L (dig b H a) i) (X := orb b H) (cost := cost)
    hTcount J (fun a ha W => by
      simp only [nxt_getD]
      exact one_step hL2 hBu hG W (hqI a).1 (hqI a).2 (hqh a) (hpos a ha.le) (hlt a)
        (dig_lt hb0 H a) (orb_step b H a)) J 0 (by omega) W
  rw [hW, horb0, sub_self, abs_zero, mul_zero, zero_add] at hErr
  refine hErr.trans ?_
  have h1 : ∑ j ∈ Finset.range J, (T : ℝ) ^ j * ((b * T + L : ℕ) : ℝ) ^ (J - 1 - j) * cost (0 + j) ≤
      ∑ j ∈ Finset.range J, ((b * T + L : ℕ) : ℝ) ^ J / ((b * T + L : ℕ) : ℝ) *
        (((b : ℝ) ^ j)⁻¹ * cost j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjJ := Finset.mem_range.1 hj
    rw [zero_add]
    have h2 : ((b * T + L : ℕ) : ℝ) ^ J / ((b * T + L : ℕ) : ℝ) =
        ((b * T + L : ℕ) : ℝ) ^ j * ((b * T + L : ℕ) : ℝ) ^ (J - 1 - j) := by
      rw [← pow_add, div_eq_iff hℓpos.ne', ← pow_succ]
      congr 1; omega
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right (hTpow j)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ ((b * T + L : ℕ) : ℝ) ^ (J - 1 - j)) (hcost0 j hjJ))
    calc _ = (T : ℝ) ^ j * (((b * T + L : ℕ) : ℝ) ^ (J - 1 - j) * cost j) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  have h4 : ∑ j ∈ Finset.range J, ((b : ℝ) ^ j)⁻¹ * cost j =
      Φ B + (∑ j ∈ Finset.range J, ((b : ℝ) ^ j)⁻¹) * L := by
    simp only [Φ, cost]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hLR : (L : ℝ) ≤ 3 / 2 * b := by
    have : (L : ℝ) ≤ b + 1 := by exact_mod_cast hLb
    linarith
  have h5 : ∑ j ∈ Finset.range J, ((b : ℝ) ^ j)⁻¹ * cost j ≤ b * (3 + 56 * radixSum b H J) := by
    rw [h4]
    have := mul_le_mul (inv_pow_sum_le hb J) hLR (Nat.cast_nonneg L) (by norm_num)
    linarith
  calc _ ≤ ((b * T + L : ℕ) : ℝ) ^ J / ((b * T + L : ℕ) : ℝ) * (b * (3 + 56 * radixSum b H J)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- **Theorem 2, stream-major causal Toeplitz achievability.** For `C = 1 - H`:
one polarizing kernel `G` of size `ℓ` gives, for arbitrary SC tie-breaking,
`C - R_G({S,E}) ≤ b^{-J} + (56 b/ℓ)(1 + Σ_{j=1}^J b^{1-j}/‖b^j H‖)` for every pair,
and the same bound with `56 k b/ℓ` for every finite family of `k` channels of
capacity `C`. -/
theorem toeplitz_achievability (hKSU : KSUTheorem9) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {b J : ℕ}
    (hb : 2 ≤ b) (hℓ : b + 2 ≤ ℓ)
    (hz : ∀ j, 1 ≤ j → j ≤ J → 0 < dnorm ((b : ℝ) ^ j * H)) :
    ∃ G : Fin ℓ → Fin ℓ → ZMod 2, IsPolarizing ℓ G ∧
      ∀ D : DecoderFamily ℓ, (∀ W m A, IsSCDecision (by omega : 0 < ℓ) G W (D W m A)) →
        (∀ S E : FiniteBMS, S.entropy = H → E.entropy = H →
          (1 - H) - compoundRate ℓ {S, E} (scError (by omega : 0 < ℓ) G D) ≤
            ((b : ℝ) ^ J)⁻¹ + 56 * b / ℓ * (1 + radixSum b H J)) ∧
        ∀ F : Finset FiniteBMS, F.Nonempty → (∀ W ∈ F, W.entropy = H) →
          (1 - H) - compoundRate ℓ ↑F (scError (by omega : 0 < ℓ) G D) ≤
            ((b : ℝ) ^ J)⁻¹ + 56 * F.card * b / ℓ * (1 + radixSum b H J) := by
  classical
  have hℓ0 : 0 < ℓ := by omega
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  obtain ⟨G, nx, X, T, hpol, hok, hT, hTJ, hErr⟩ := exists_good_kernel hH0 hH1 hb hℓ hz
  have hrs := radixSum_nonneg b H J
  have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hbℓ : 0 ≤ (b : ℝ) / ℓ := by positivity
  set c := (b : ℝ) / ℓ * (3 + 56 * radixSum b H J) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 56 * b / ℓ * (1 + radixSum b H J) := by
    have : 56 * (b : ℝ) / ℓ * (1 + radixSum b H J) = c + b / ℓ * 53 := by rw [hc]; ring
    rw [this]; linarith [mul_nonneg hbℓ (by norm_num : (0 : ℝ) ≤ 53)]
  have hbJ : (0 : ℝ) ≤ ((b : ℝ) ^ J)⁻¹ := by positivity
  refine ⟨G, hpol, fun D hD => ⟨fun S E hS hE => ?_, fun F hF hFH => ?_⟩⟩
  · have hrate := rate_ge hKSU hℓ0 hpol (Finset.insert_nonempty S {E}) D hD J
      (u := H + (((b : ℝ) ^ J)⁻¹ + c)) fun m => by
        rw [maxEntMean_pair hℓ0 G hpol.1 S E (hS.trans hE.symm), hS]
        refine add_le_add le_rfl ?_
        unfold halfMeanAbsGap
        have h1 := pair_sum_le hpol.1 hok (X := X) hT S E J m
        have h2 : ∑ v, |(descend (FiniteBMS.child G) (J + m) S v).entropy -
            (descend (FiniteBMS.child G) (J + m) E v).entropy| ≤
            (ℓ : ℝ) ^ (J + m) * (2 * (((b : ℝ) ^ J)⁻¹ + c)) := by
          refine h1.trans ?_
          have h3 : Err G nx X J 0 none S + Err G nx X J 0 none E + (T : ℝ) ^ J ≤
              ℓ ^ J * (2 * (((b : ℝ) ^ J)⁻¹ + c)) := by
            have a1 := hErr S hS
            have a2 := hErr E hE
            have a3 : 0 ≤ (ℓ : ℝ) ^ J * ((b : ℝ) ^ J)⁻¹ := by positivity
            linarith
          rw [pow_add, mul_comm ((ℓ : ℝ) ^ J), mul_assoc]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
        have hp : (0 : ℝ) < (ℓ : ℝ) ^ (J + m) := by positivity
        rw [← inv_mul_le_iff₀ hp] at h2
        linarith
    rw [Finset.coe_pair] at hrate
    linarith
  · have hrate := rate_ge hKSU hℓ0 hpol hF D hD J
      (u := H + (((b : ℝ) ^ J)⁻¹ + F.card * c)) fun m => by
        have h1 := family_sum_le hpol.1 hok (X := X) hT hF hFH J m
        have h2 : ∑ W ∈ F, Err G nx X J 0 none W ≤ F.card * (ℓ ^ J * c) := by
          rw [← nsmul_eq_mul]
          exact Finset.sum_le_card_nsmul F _ _ fun W hW => hErr W (hFH W hW)
        have hp : (0 : ℝ) < (ℓ : ℝ) ^ (J + m) := by positivity
        unfold maxEntMean
        rw [inv_mul_le_iff₀ hp]
        refine h1.trans ?_
        have h3 : (∑ W ∈ F, Err G nx X J 0 none W) + (T : ℝ) ^ J ≤
            ℓ ^ J * (((b : ℝ) ^ J)⁻¹ + F.card * c) := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ m)
        have h5 : (ℓ : ℝ) ^ m * (ℓ ^ J * (((b : ℝ) ^ J)⁻¹ + F.card * c)) =
            ℓ ^ (J + m) * (((b : ℝ) ^ J)⁻¹ + F.card * c) := by rw [pow_add]; ring
        rw [h5] at h4
        linarith
    have h6 := mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg F.card : (0 : ℝ) ≤ F.card)
    have h7 : (F.card : ℝ) * (56 * b / ℓ * (1 + radixSum b H J)) =
        56 * F.card * b / ℓ * (1 + radixSum b H J) := by ring
    rw [h7] at h6
    linarith

end Toeplitz
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
