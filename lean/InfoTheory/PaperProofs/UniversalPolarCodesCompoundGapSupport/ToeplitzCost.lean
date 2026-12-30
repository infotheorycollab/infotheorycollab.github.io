import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.MoreCapable
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.Collision
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.WalkMax
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.Surprisal

/-!
# Lemma 6(2): the expected profile defect of the BSC

`E_B D_G(BSC(q)) ≤ 14 b/z + 14 b/(1-z)`, independently of the horizon `T`,
where `b h₂(q) = r + z`, `0 < z < 1`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Toeplitz

open InfoTheory.Solutions.PolarCodeScalingExponent InfoTheory.Bridge NoiseEntropy
open WalkMax
open Classical

variable {b T L k : ℕ}

/-- Law of one noise bit of `BSC(q)`. -/
noncomputable def nu (q : ℝ) (v : ZMod 2) : ℝ := if v = 0 then 1 - q else q

/-- Law of one column of noise bits. -/
noncomputable def cl (b : ℕ) (q : ℝ) (c : Fin b → ZMod 2) : ℝ := ∏ i, nu q (c i)

theorem nu_pos {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2) (v : ZMod 2) : 0 < nu q v := by
  unfold nu; split_ifs <;> linarith

theorem nu_sum (q : ℝ) : ∑ v, nu q v = 1 := by
  rw [zmodTwo_sum]; simp [nu]

theorem cl_pos {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2) (c : Fin b → ZMod 2) : 0 < cl b q c :=
  Finset.prod_pos fun _ _ => nu_pos h0 h1 _

theorem cl_sum (q : ℝ) : ∑ c, cl b q c = 1 := by
  unfold cl
  rw [← Fintype.prod_sum fun (_ : Fin b) v => nu q v]
  simp [nu_sum]

/-! ### The noise word in columns -/

/-- Columns of a word. -/
def colsOf (b T L : ℕ) (z : Fin (b * T + L) → ZMod 2) (s : Fin T) (i : Fin b) : ZMod 2 := z (ix L i s)

/-- A word is its columns and its tail. -/
def splitEquiv (b T L : ℕ) :
    (Fin T → Fin b → ZMod 2) × (Fin L → ZMod 2) ≃ (Fin (b * T + L) → ZMod 2) where
  toFun c := fun j => Sum.elim (fun x : Fin b × Fin T => c.1 x.2 x.1) c.2 ((I b T L).symm j)
  invFun z := (colsOf b T L z, fun t => z (I b T L (Sum.inr t)))
  left_inv c := by
    refine Prod.ext ?_ ?_
    · funext s i; simp [colsOf, ix]
    · funext t; simp
  right_inv z := by
    funext j
    obtain ⟨x, rfl⟩ := (I b T L).surjective j
    rcases x with ⟨i, s⟩ | t <;> simp [colsOf, ix]

theorem sum_word (q : ℝ) (Φ : (Fin T → Fin b → ZMod 2) → ℝ) :
    ∑ z : Fin (b * T + L) → ZMod 2, (∏ j, nu q (z j)) * Φ (colsOf b T L z) =
      Ex (cl b q) T Φ := by
  rw [← (splitEquiv b T L).sum_comp, Fintype.sum_prod_type]
  unfold Ex
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcols : ∀ t, colsOf b T L (splitEquiv b T L (c, t)) = c := fun t =>
    congrArg Prod.fst ((splitEquiv b T L).left_inv (c, t))
  have hprod : ∀ t : Fin L → ZMod 2, ∏ j, nu q (splitEquiv b T L (c, t) j) =
      (∏ s, cl b q (c s)) * ∏ i, nu q (t i) := by
    intro t
    rw [← (I b T L).prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type_right]
    simp [splitEquiv, cl]
  simp only [hcols, hprod]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Fintype.prod_sum fun (_ : Fin L) v => nu q v]
  simp [nu_sum]

theorem V_eq_Vc (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) (m : Fin b) (s : Fin T)
    (z : Fin (b * T + L) → ZMod 2) : V L B m s z = Vc B (colsOf b T L z) s m := by
  unfold V Vc
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rfl
  · rfl

/-! ### Entropy as an expected log-mass -/

theorem shannonEntropy_map_eq {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α)
    (f : α → β) : shannonEntropy (P.map f) =
      ∑ a, P.pmf a * -Real.logb 2 (∑ a', P.pmf a' * if f a' = f a then 1 else 0) := by
  have hmass : ∀ y, (P.map f).pmf y = ∑ a, if f a = y then P.pmf a else 0 := fun y => by
    unfold ProbDist.map; dsimp only
  have hneg : ∀ y, negPLogP ((P.map f).pmf y) =
      ∑ a, if f a = y then P.pmf a * -Real.logb 2 ((P.map f).pmf (f a)) else 0 := by
    intro y
    have h1 : negPLogP ((P.map f).pmf y) = (P.map f).pmf y * -Real.logb 2 ((P.map f).pmf y) := by
      unfold negPLogP
      split_ifs with h
      · rw [le_antisymm h ((P.map f).nonneg y), zero_mul]
      · rw [log2, Real.logb]; ring
    rw [h1, hmass y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h, hmass y]
    · rw [zero_mul]
  unfold shannonEntropy
  rw [Finset.sum_congr rfl fun y _ => hneg y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (f a)]
  simp only [Finset.mem_univ, if_true, hmass]
  congr 3
  exact Finset.sum_congr rfl fun a' _ => by split_ifs <;> simp

/-- Posterior mass of the columns matching the first `k` streams. -/
noncomputable def Mk (hk : k ≤ b) (q : ℝ) (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2))
    (c : Fin T → Fin b → ZMod 2) : ℝ :=
  Ex (cl b q) T fun c' => if ∀ s, low hk (Vc B (c' + c) s) = 0 then 1 else 0

variable {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2)
include h0 h1

theorem F_eq_mass (hk : k ≤ b) (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) :
    F L B T (Rb q h0.le h1) k T = Ex (cl b q) T fun c => -Real.logb 2 (Mk hk q B c) := by
  unfold F Hc
  rw [Fintype.sum_eq_single (fun _ => ()) fun ls hls => absurd (Subsingleton.elim _ _) hls]
  have hw : ((Rb q h0.le h1).labelWordLaw (b * T + L)).pmf (fun _ => ()) = 1 := by
    change ∏ _i : Fin (b * T + L), (1 : ℝ) = 1
    simp
  rw [hw, one_mul, shannonEntropy_map_eq, ← sum_word (L := L)]
  have hp : ∀ z : Fin (b * T + L) → ZMod 2,
      ((Rb q h0.le h1).physicalNoise fun _ => ()).pmf z = ∏ j, nu q (z j) := fun z => rfl
  simp only [hp]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 3
  unfold Mk
  rw [← sum_word (L := L)]
  refine Finset.sum_congr rfl fun z' _ => ?_
  congr 1
  have hiff : (blk (T := T) L B (fun m q => m.val < k ∧ q.val < T) z' =
      blk L B (fun m q => m.val < k ∧ q.val < T) z) ↔
      ∀ s, low hk (Vc B (colsOf b T L z' + colsOf b T L z) s) = 0 := by
    have hz : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
    rw [blk_eq_iff]
    constructor
    · intro h s
      rw [low_eq_zero]
      intro m hm
      rw [Vc_add, Pi.add_apply, hz, ← V_eq_Vc, ← V_eq_Vc]
      exact h m s ⟨hm, s.2⟩
    · rintro h m s ⟨hm, -⟩
      have := (low_eq_zero hk _).1 (h s) m hm
      rwa [Vc_add, Pi.add_apply, hz, ← V_eq_Vc, ← V_eq_Vc] at this
  simp only [hiff]

theorem Mk_pos (hk : k ≤ b) (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2))
    (c : Fin T → Fin b → ZMod 2) : 0 < Mk hk q B c := by
  unfold Mk Ex
  refine Finset.sum_pos' (fun c' _ => mul_nonneg
    (Finset.prod_nonneg fun _ _ => (cl_pos h0 h1 _).le) (by positivity)) ⟨c, Finset.mem_univ _, ?_⟩
  have h2 : c + c = 0 := by
    have : ∀ x : ZMod 2, x + x = 0 := by decide
    funext s i; exact this _
  have h3 : ∀ s, low hk (Vc B (c + c) s) = 0 := fun s => by
    rw [h2]; unfold Vc low; funext m; simp
  beta_reduce
  rw [ite_eq_left h3, mul_one]
  exact Finset.prod_pos fun _ _ => cl_pos h0 h1 _

/-- The averaged mass bound `Σ_q 2^{-k(T-q)} Π_{s<q} P(c_s)`. -/
noncomputable def Qk (b k T : ℕ) (q : ℝ) (c : Fin T → Fin b → ZMod 2) : ℝ :=
  ∑ n ∈ Finset.range (T + 1), ((1 / 2 : ℝ) ^ k) ^ (T - n) *
    ∏ s : Fin T, if s.val < n then cl b q (c s) else 1

omit h0 h1 in
theorem agree_mass (n : ℕ) (c : Fin T → Fin b → ZMod 2) :
    (Ex (cl b q) T fun c' => if ∀ s : Fin T, s.val < n → (c' + c) s = 0 then 1 else 0) =
      ∏ s : Fin T, if s.val < n then cl b q (c s) else 1 := by
  have hz : ∀ v w : Fin b → ZMod 2, v + w = 0 ↔ v = w := by
    have : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
    intro v w
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply, this]
  have hterm : ∀ c' : Fin T → Fin b → ZMod 2, (∏ s, cl b q (c' s)) *
      (if ∀ s : Fin T, s.val < n → (c' + c) s = 0 then (1 : ℝ) else 0) =
      ∏ s : Fin T, cl b q (c' s) * (if s.val < n then (if c' s = c s then 1 else 0) else 1) := by
    intro c'
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ s : Fin T, s.val < n → (c' + c) s = 0
    · rw [ite_eq_left h]
      refine (Finset.prod_eq_one fun s _ => ?_).symm
      split_ifs with h2 h3
      · rfl
      · exact absurd ((hz _ _).1 (h s h2)) h3
      · rfl
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨s, h2, h3⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ s) ?_).symm
      rw [ite_eq_left h2, ite_eq_right fun h4 => h3 ((hz _ _).2 h4)]
  unfold Ex
  rw [Finset.sum_congr rfl fun c' _ => hterm c', ← Fintype.prod_sum fun (s : Fin T) x =>
    cl b q x * (if s.val < n then (if x = c s then 1 else 0) else 1)]
  refine Finset.prod_congr rfl fun s _ => ?_
  split_ifs
  · simp
  · simp [cl_sum]

theorem EB_Mk_le (hk : k ≤ b) (c : Fin T → Fin b → ZMod 2) :
    EB b T (fun B => Mk hk q B c) ≤ Qk b k T q c := by
  have hswap : EB b T (fun B => Mk hk q B c) = Ex (cl b q) T fun c' =>
      EB b T fun B => if ∀ s, low hk (Vc B (c' + c) s) = 0 then 1 else 0 := by
    unfold EB Mk Ex
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap]
  refine (Ex_mono (fun a => (cl_pos h0 h1 a).le) fun c' => collision_le hk (c' + c)).trans ?_
  unfold Qk
  simp only [← agree_mass]
  unfold Ex
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- **Jensen.** `E_B F_k(T) ≥ -E log₂ Q_k`. -/
theorem EB_F_ge (hk : k ≤ b) :
    Ex (cl b q) T (fun c => -Real.logb 2 (Qk b k T q c)) ≤
      EB b T fun B => F L B T (Rb q h0.le h1) k T := by
  have hswap : EB b T (fun B => F L B T (Rb q h0.le h1) k T) = Ex (cl b q) T fun c =>
      EB b T fun B => -Real.logb 2 (Mk hk q B c) := by
    simp_rw [F_eq_mass h0 h1 hk]
    unfold EB Ex
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap]
  refine Ex_mono (fun a => (cl_pos h0 h1 a).le) fun c => ?_
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := (Finset.univ : Finset (Fin T → Matrix (Fin b) (Fin b) (ZMod 2))))
    (w := fun B => ∏ j, matLaw b j.val (B j)) (p := fun B => Mk hk q (extz B) c)
    (fun B _ => Finset.prod_nonneg fun _ _ => matLaw_nonneg _ _) (EB_weights T)
    (fun B _ => Mk_pos h0 h1 hk _ c)
  simp only [smul_eq_mul] at hJ
  have hpos : 0 < EB b T fun B => Mk hk q B c := by
    unfold EB
    have h2 := EB_weights (b := b) T
    obtain ⟨B, -, hB⟩ : ∃ B ∈ (Finset.univ : Finset (Fin T → Matrix (Fin b) (Fin b) (ZMod 2))),
        0 < ∏ j, matLaw b j.val (B j) := by
      refine Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) ?_
      rw [h2]; simp
    exact Finset.sum_pos' (fun B _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => matLaw_nonneg _ _) (Mk_pos h0 h1 hk _ c).le)
      ⟨B, Finset.mem_univ _, mul_pos hB (Mk_pos h0 h1 hk _ c)⟩
  have h3 := Real.log_le_log hpos (EB_Mk_le h0 h1 hk c)
  have h4 : EB b T (fun B => -Real.logb 2 (Mk hk q B c)) =
      -((∑ B : Fin T → Matrix (Fin b) (Fin b) (ZMod 2), (∏ j, matLaw b j.val (B j)) *
        Real.log (Mk hk q (extz B) c)) / Real.log 2) := by
    unfold EB Real.logb
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h4, neg_le_neg_iff, Real.logb, div_le_div_iff_of_pos_right hl]
  exact hJ.trans h3

/-! ### Column surprisals -/

/-- `ξ` for the defect `d`: `r + log₂ P(c)`. -/
noncomputable def xiD (b : ℕ) (q : ℝ) (r : ℕ) (c : Fin b → ZMod 2) : ℝ := r + Real.logb 2 (cl b q c)

/-- `ξ` for the defect `e`: `-log₂ P(c) - (r+1)`. -/
noncomputable def xiE (b : ℕ) (q : ℝ) (r : ℕ) (c : Fin b → ZMod 2) : ℝ :=
  -Real.logb 2 (cl b q c) - (r + 1)

theorem two_rpow_xiD (r : ℕ) (c : Fin b → ZMod 2) :
    (2 : ℝ) ^ xiD b q r c = 2 ^ r * cl b q c := by
  unfold xiD
  rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_logb two_pos (by norm_num) (cl_pos h0 h1 c)]

theorem two_rpow_xiE (r : ℕ) (c : Fin b → ZMod 2) :
    (2 : ℝ) ^ xiE b q r c = (1 / 2) ^ (r + 1) * (cl b q c)⁻¹ := by
  unfold xiE
  rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg two_pos.le, Real.rpow_neg two_pos.le,
    Real.rpow_logb two_pos (by norm_num) (cl_pos h0 h1 c),
    show ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, one_div_pow,
    one_div, mul_comm]

theorem LS_xiD (r : ℕ) (c : Fin T → Fin b → ZMod 2) :
    LS (fun x => (2 : ℝ) ^ xiD b q r x) T c = 2 ^ (r * T) * Qk b r T q c := by
  unfold LS Qk
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ T := by have := Finset.mem_range.1 hn; omega
  have hcard : (Finset.univ.filter fun i : Fin T => i.val < n).card = n := by
    have : Finset.univ.filter (fun i : Fin T => i.val < n) =
        Finset.univ.map (Fin.castLEEmb hn') := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨a, rfl⟩; exact a.2
    rw [this, Finset.card_map]; simp
  have hprod : (∏ i : Fin T, if i.val < n then (2 : ℝ) ^ xiD b q r (c i) else 1) =
      (2 ^ r) ^ n * ∏ s : Fin T, if s.val < n then cl b q (c s) else 1 := by
    rw [← Finset.prod_filter, ← Finset.prod_filter]
    simp_rw [two_rpow_xiD h0 h1]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [hprod, ← mul_assoc]
  congr 1
  have h2 : (2 : ℝ) ^ (r * T) = (2 ^ r) ^ n * (2 ^ r) ^ (T - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hn', pow_mul]
  rw [h2, mul_assoc, ← mul_pow, ← mul_pow]
  norm_num

theorem LS_xiE (r : ℕ) (c : Fin T → Fin b → ZMod 2) :
    LS (fun x => (2 : ℝ) ^ xiE b q r x) T (c ∘ Fin.rev) * ∏ s, cl b q (c s) =
      Qk b (r + 1) T q c := by
  unfold LS Qk
  rw [Finset.sum_mul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ T := by have := Finset.mem_range.1 hn; omega
  have hidx : T + 1 - 1 - n = T - n := by omega
  rw [hidx]
  have hre : (∏ i : Fin T, if i.val < T - n then (2 : ℝ) ^ xiE b q r ((c ∘ Fin.rev) i) else 1) =
      ∏ s : Fin T, if s.val < n then 1 else (2 : ℝ) ^ xiE b q r (c s) := by
    rw [← Equiv.prod_comp (Fin.revPerm (n := T))]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, Fin.val_rev]
    have hs := s.2
    by_cases h : s.val < n
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]
  have hcard : (Finset.univ.filter fun i : Fin T => ¬ i.val < n).card = T - n := by
    have h2 : (Finset.univ.filter fun i : Fin T => i.val < n).card = n := by
      have : Finset.univ.filter (fun i : Fin T => i.val < n) =
          Finset.univ.map (Fin.castLEEmb hn') := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨a, rfl⟩; exact a.2
      rw [this, Finset.card_map]; simp
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
      (fun i : Fin T => i.val < n)
    rw [h2, Finset.card_univ, Fintype.card_fin] at h3
    omega
  have hconst : ((1 / 2 : ℝ) ^ (r + 1)) ^ (T - n) =
      ∏ s : Fin T, if s.val < n then 1 else (1 / 2 : ℝ) ^ (r + 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard]
  rw [hre, hconst, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · rw [two_rpow_xiE h0 h1, mul_assoc, inv_mul_cancel₀ (cl_pos h0 h1 _).ne', mul_one]

/-! ### Moments of the surprisal -/

theorem uniformExpect_surprisal (g : ℝ → ℝ) :
    uniformExpect (Rb q h0.le h1).channel.channel
        (fun x y => g (surprisal (Rb q h0.le h1).channel.channel x y)) =
      ∑ v, nu q v * g (-Real.logb 2 (nu q v)) := by
  have htr : ∀ x v : ZMod 2, (Rb q h0.le h1).channel.channel.trans x (v, ()) = nu q (v + x) := by
    intro x v
    rw [ReliabilityLabels.channel_trans]
    change 1 * nu q (v + x) = _
    rw [one_mul]
  have hs : ∀ x v : ZMod 2, surprisal (Rb q h0.le h1).channel.channel x (v, ()) =
      -Real.logb 2 (nu q (v + x)) := by
    intro x v
    unfold surprisal posterior
    rw [htr, htr, htr]
    have : nu q (v + 0) + nu q (v + 1) = 1 := by
      have h2 : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
      rcases h2 v with rfl | rfl <;> simp [nu, show (1 : ZMod 2) + 1 = 0 by decide]
    rw [this, div_one]; rfl
  unfold uniformExpect
  change ∑ x : ZMod 2, ∑ y : ZMod 2 × Unit, _ = _
  simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
  have hx : ∀ x : ZMod 2, ∑ v : ZMod 2, 1 / 2 * (Rb q h0.le h1).channel.channel.trans x (v, ()) *
      g (surprisal (Rb q h0.le h1).channel.channel x (v, ())) =
      1 / 2 * ∑ v, nu q v * g (-Real.logb 2 (nu q v)) := by
    intro x
    simp only [htr, hs]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight x)
      fun v => 1 / 2 * (nu q v * g (-Real.logb 2 (nu q v)))]
    exact Finset.sum_congr rfl fun v _ => by rw [Equiv.coe_addRight]; ring
  calc _ = ∑ _x : ZMod 2, 1 / 2 * ∑ v, nu q v * g (-Real.logb 2 (nu q v)) :=
        Finset.sum_congr rfl fun x _ => hx x
    _ = _ := by rw [zmodTwo_sum]; ring

theorem nu_mean : ∑ v, nu q v * -Real.logb 2 (nu q v) = binaryEntropy q := by
  rw [zmodTwo_sum]
  unfold binaryEntropy negPLogP
  rw [if_neg (by linarith), if_neg (by linarith)]
  simp only [nu, if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false, log2, Real.logb]
  ring

theorem nu_mgf {θ : ℝ} (hθ : |θ| ≤ Real.log 2 / 4) :
    ∑ v, nu q v * Real.exp (θ * (-Real.logb 2 (nu q v) - binaryEntropy q)) ≤
      Real.exp (6 * θ ^ 2) := by
  have hm : surprisalMean (Rb q h0.le h1).channel.channel = binaryEntropy q := by
    rw [← nu_mean h0 h1]; exact uniformExpect_surprisal h0 h1 fun x => x
  have h := surprisal_logMGF_le (Rb q h0.le h1).channel.channel hθ
  rw [hm, uniformExpect_surprisal h0 h1 fun x => Real.exp (θ * (x - binaryEntropy q))] at h
  have hpos : 0 < ∑ v, nu q v * Real.exp (θ * (-Real.logb 2 (nu q v) - binaryEntropy q)) :=
    Finset.sum_pos (fun v _ => mul_pos (nu_pos h0 h1 v) (Real.exp_pos _)) Finset.univ_nonempty
  exact (Real.log_le_iff_le_exp hpos).1 h

theorem logb_cl (c : Fin b → ZMod 2) : Real.logb 2 (cl b q c) = ∑ i, Real.logb 2 (nu q (c i)) := by
  unfold cl
  rw [Real.logb_prod _ _ fun i _ => (nu_pos h0 h1 _).ne']

/-- MGF of a centered column surprisal. -/
theorem cl_mgf {θ : ℝ} (hθ : |θ| ≤ Real.log 2 / 4) :
    ∑ c, cl b q c * Real.exp (θ * (-Real.logb 2 (cl b q c) - b * binaryEntropy q)) ≤
      Real.exp (6 * b * θ ^ 2) := by
  have hterm : ∀ c : Fin b → ZMod 2,
      cl b q c * Real.exp (θ * (-Real.logb 2 (cl b q c) - b * binaryEntropy q)) =
      ∏ i, nu q (c i) * Real.exp (θ * (-Real.logb 2 (nu q (c i)) - binaryEntropy q)) := by
    intro c
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, logb_cl h0 h1]
    congr 2
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp
  rw [Finset.sum_congr rfl fun c _ => hterm c, ← Fintype.prod_sum fun (_ : Fin b) v =>
    nu q v * Real.exp (θ * (-Real.logb 2 (nu q v) - binaryEntropy q))]
  calc _ ≤ ∏ _i : Fin b, Real.exp (6 * θ ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun v _ =>
          mul_nonneg (nu_pos h0 h1 v).le (Real.exp_pos _).le) fun _ _ => nu_mgf h0 h1 hθ
    _ = Real.exp (6 * b * θ ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1; ring

theorem cl_mean : ∑ c, cl b q c * -Real.logb 2 (cl b q c) = b * binaryEntropy q := by
  simp_rw [logb_cl h0 h1, ← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ i : Fin b, ∑ c : Fin b → ZMod 2, cl b q c * -Real.logb 2 (nu q (c i)) =
      binaryEntropy q := fun i => by
    rw [← nu_mean h0 h1]
    exact sum_prod_marginal (fun _ : Fin b => nu q) (fun _ => nu_sum q) i
      fun v => -Real.logb 2 (nu q v)
  rw [Finset.sum_congr rfl fun i _ => h i]
  simp

theorem Ex_total : Ex (cl b q) T (fun c => -Real.logb 2 (∏ s, cl b q (c s))) =
    b * binaryEntropy q * T := by
  have h2 : ∀ c : Fin T → Fin b → ZMod 2, -Real.logb 2 (∏ s, cl b q (c s)) =
      ∑ s, -Real.logb 2 (cl b q (c s)) := fun c => by
    rw [Real.logb_prod _ _ fun s _ => (cl_pos h0 h1 _).ne', Finset.sum_neg_distrib]
  unfold Ex
  simp_rw [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ s : Fin T, ∑ c : Fin T → Fin b → ZMod 2, (∏ j, cl b q (c j)) *
      -Real.logb 2 (cl b q (c s)) = b * binaryEntropy q := fun s => by
    rw [← cl_mean h0 h1]
    exact sum_prod_marginal (fun _ : Fin T => cl b q) (fun _ => cl_sum q) s
      fun v => -Real.logb 2 (cl b q v)
  rw [Finset.sum_congr rfl fun s _ => h s]
  simp [mul_comm]

theorem Qk_pos (c : Fin T → Fin b → ZMod 2) : 0 < Qk b k T q c := by
  unfold Qk
  refine Finset.sum_pos (fun n _ => mul_pos (by positivity) (Finset.prod_pos fun s _ => ?_))
    ⟨0, by simp⟩
  split_ifs
  · exact cl_pos h0 h1 _
  · exact one_pos

/-- A walk with drift `-δ` and MGF `6 b θ²`, at `θ = δ/(12 b)`. -/
theorem walk_bound (hb : 2 ≤ b) {ξ : (Fin b → ZMod 2) → ℝ} {δ σ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hσ : σ = 1 ∨ σ = -1)
    (hξ : ∀ c, ξ c = σ * (-Real.logb 2 (cl b q c) - b * binaryEntropy q) - δ) (T : ℕ) :
    Ex (cl b q) T (fun w => Real.logb 2 (LS (fun x => (2 : ℝ) ^ ξ x) T w)) ≤ 14 * b / δ := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hl := Real.log_two_gt_d9
  set θ := δ / (12 * b) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 24 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have habs : |σ * θ| ≤ Real.log 2 / 4 := by
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos hθ0]; linarith
    · rw [neg_one_mul, abs_neg, abs_of_pos hθ0]; linarith
  have hσ2 : (σ * θ) ^ 2 = θ ^ 2 := by rcases hσ with rfl | rfl <;> ring
  have hmgf : ∑ c, cl b q c * Real.exp (θ * (ξ c + δ / 2)) ≤ 1 := by
    have h := cl_mgf (b := b) h0 h1 habs
    have hterm : ∀ c, cl b q c * Real.exp (θ * (ξ c + δ / 2)) =
        Real.exp (-(θ * δ / 2)) * (cl b q c *
          Real.exp (σ * θ * (-Real.logb 2 (cl b q c) - b * binaryEntropy q))) := by
      intro c
      rw [hξ c, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    rw [Finset.sum_congr rfl fun c _ => hterm c, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, hσ2]
    have : -(θ * δ / 2) + 6 * b * θ ^ 2 = 0 := by rw [hθ]; field_simp; ring
    rw [this, Real.exp_zero]
  refine (Ex_logb_LS_le (fun a => (cl_pos h0 h1 a).le) (cl_sum q) hθ0 hδ hδ1 hmgf T).trans ?_
  have : 1 / θ = 12 * b / δ := by rw [hθ, one_div_div]
  rw [this, ← add_div, div_le_div_iff_of_pos_right hδ]
  linarith

theorem EB_sub_F (hk : k ≤ b) (a : ℝ) :
    EB b T (fun B => a - F L B T (Rb q h0.le h1) k T) ≤
      a + Ex (cl b q) T fun c => Real.logb 2 (Qk b k T q c) := by
  have h := EB_F_ge (L := L) (T := T) h0 h1 hk
  have h2 : EB b T (fun B => a - F L B T (Rb q h0.le h1) k T) =
      a - EB b T fun B => F L B T (Rb q h0.le h1) k T := by
    unfold EB
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, EB_weights, one_mul]
  have h3 : Ex (cl b q) T (fun c => -Real.logb 2 (Qk b k T q c)) =
      -Ex (cl b q) T fun c => Real.logb 2 (Qk b k T q c) := by
    unfold Ex; simp [Finset.sum_neg_distrib]
  rw [h2]; rw [h3] at h; linarith

/-- **Lemma 6(2).** The mean defect of `BSC(q)` over the random Toeplitz map. -/
theorem EB_DG_le (hb : 2 ≤ b) {r : ℕ} (hr : r < b) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hx : b * binaryEntropy q = r + z) :
    EB b T (fun B => DG L B T (Rb q h0.le h1) r) ≤ 14 * b / z + 14 * b / (1 - z) := by
  have hsplit : EB b T (fun B => DG L B T (Rb q h0.le h1) r) =
      EB b T (fun B => (r * T : ℝ) - F L B T (Rb q h0.le h1) r T) +
      EB b T fun B => (b * binaryEntropy q * T : ℝ) - F L B T (Rb q h0.le h1) (r + 1) T := by
    unfold EB DG
    rw [← Finset.sum_add_distrib, Rb_entropy]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit]
  refine add_le_add ?_ ?_
  · refine (EB_sub_F h0 h1 hr.le _).trans ?_
    refine le_trans (le_of_eq ?_) (walk_bound h0 h1 hb (ξ := xiD b q r) (σ := -1) hz0 hz1
      (Or.inr rfl) (fun c => ?_) T)
    · rw [← Ex_add_const (cl_sum q)]
      congr 1
      funext c
      rw [LS_xiD h0 h1, Real.logb_mul (by positivity) (Qk_pos h0 h1 c).ne', Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]
      push_cast; ring
    · unfold xiD; rw [hx]; ring
  · refine (EB_sub_F h0 h1 (Nat.succ_le_of_lt hr) _).trans ?_
    refine le_trans (le_of_eq ?_) (walk_bound h0 h1 hb (ξ := xiE b q r) (σ := 1)
      (sub_pos.2 hz1) (by linarith) (Or.inl rfl) (fun c => ?_) T)
    · rw [← Ex_total h0 h1, ← Ex_rev fun w => Real.logb 2 (LS _ T w)]
      unfold Ex
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← mul_add]
      congr 1
      beta_reduce
      have hP : 0 < ∏ s, cl b q (c s) := Finset.prod_pos fun _ _ => cl_pos h0 h1 _
      have hLS := zero_lt_one.trans_le (LS_ge_one (a := fun x => (2 : ℝ) ^ xiE b q r x)
        (fun x => by positivity) T (c ∘ Fin.rev))
      rw [Nat.succ_eq_add_one, ← LS_xiE h0 h1 r c, Real.logb_mul hLS.ne' hP.ne']
      ring
    · unfold xiE; rw [hx]; ring

end Toeplitz
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
