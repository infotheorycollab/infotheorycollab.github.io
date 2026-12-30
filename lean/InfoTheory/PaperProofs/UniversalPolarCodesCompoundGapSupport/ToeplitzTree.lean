import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.ToeplitzCost
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.PolarizingLimit

/-!
# Theorem 2: the ideal entropy tree of the stream-major Toeplitz kernel

* `one_step`: from a node of entropy `y`, the children of the kernel are within
  `ℓ |y - x| + 2 D_G(BSC(q_x)) + L` of the ideal profile of `x` in `ℓ¹`. The
  mismatch `y ≠ x` is absorbed by a flagged erasure or revelation mixture.
* `Err_le`: induction over the depth of the tree.
* `family_sum_le`, `pair_sum_le`: from the ideal tree at depth `J` to all
  deeper levels.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Toeplitz

open InfoTheory.Solutions.PolarCodeScalingExponent InfoTheory.Bridge NoiseEntropy
open InfoTheory.Problems.PolarCodeScalingExponent
open UniversalConverse

/-! ### Flagged mixtures -/

section Mixture

variable {K : Type} [Fintype K]

/-- With probability `ε` the output is replaced by a flagged use of `BSC(c)`. -/
noncomputable def flagMix (R : ReliabilityLabels K) (ε c : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (c0 : 0 ≤ c)
    (c1 : c ≤ 1 / 2) : ReliabilityLabels (Option K) where
  law := ⟨fun o => o.elim ε fun l => (1 - ε) * R.law.pmf l, fun o => by
      cases o with
      | none => exact h0
      | some l => exact mul_nonneg (by linarith) (R.law.nonneg l),
    by rw [Fintype.sum_option]; simp only [Option.elim]; rw [← Finset.mul_sum, R.law.sum_one]; ring⟩
  crossover o := o.elim c R.crossover
  crossover_nonneg o := by cases o <;> simp [c0, R.crossover_nonneg]
  crossover_le_half o := by
    cases o with
    | none => exact c1
    | some l => exact R.crossover_le_half l

variable (R : ReliabilityLabels K) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)

theorem flagMix_entropy {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1 / 2) :
    (flagMix R ε c h0 h1 c0 c1).channel.entropy =
      ε * binaryEntropy c + (1 - ε) * R.channel.entropy := by
  rw [ReliabilityLabels.entropy_channel, ReliabilityLabels.entropy_channel, Fintype.sum_option,
    Finset.mul_sum]
  simp only [flagMix, Option.elim, mul_assoc]

/-- Flagged erasure degrades the channel. -/
theorem flagMix_erasure :
    R.channel.DegradesTo (flagMix R ε (1 / 2) h0 h1 (by norm_num) le_rfl).channel := by
  classical
  refine ReliabilityLabels.degradesTo_of_label_kernel R _
    ⟨fun l o => o.elim ε fun l' => if l' = l then 1 - ε else 0, fun l o => by
      cases o with
      | none => exact h0
      | some l' => simp only [Option.elim]; split_ifs <;> linarith,
    fun l => by rw [Fintype.sum_option]; simp⟩ ?_ ?_
  · intro o
    cases o with
    | none => simp only [Option.elim, flagMix]; rw [← Finset.sum_mul, R.law.sum_one, one_mul]
    | some l => simp [flagMix, mul_comm]
  · intro l o h
    cases o with
    | none => exact R.crossover_le_half l
    | some l' =>
      by_cases hl : l' = l
      · subst hl; exact le_rfl
      · simp [hl] at h

/-- Flagged revelation improves the channel. -/
theorem flagMix_revelation :
    (flagMix R ε 0 h0 h1 le_rfl (by norm_num)).channel.DegradesTo R.channel := by
  classical
  refine ReliabilityLabels.degradesTo_of_label_kernel _ R
    ⟨fun o l => o.elim (R.law.pmf l) fun l' => if l = l' then 1 else 0, fun o l => by
      cases o with
      | none => exact R.law.nonneg l
      | some l' => simp only [Option.elim]; positivity,
    fun o => by
      cases o with
      | none => exact R.law.sum_one
      | some l' => simp⟩ ?_ ?_
  · intro l
    rw [Fintype.sum_option]
    simp [flagMix]; ring
  · intro o l h
    cases o with
    | none => exact R.crossover_nonneg l
    | some l' =>
      by_cases hl : l = l'
      · subst hl; exact le_rfl
      · simp [hl] at h

theorem entropy_zero : binaryEntropy 0 = 0 := binaryEntropy_zero'

/-- A channel of prescribed entropy `x ∈ (0,1)`, comparable to `R` in the
degradation order. -/
theorem exists_mixture {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ R' : ReliabilityLabels (Option K), R'.channel.entropy = x ∧
      (R.channel.DegradesTo R'.channel ∨ R'.channel.DegradesTo R.channel) := by
  have hy := FiniteBMS.entropy_mem_Icc R.channel
  set y := R.channel.entropy with hydef
  rcases le_total y x with h | h
  · have h1y : 0 < 1 - y := by linarith
    have e0 : 0 ≤ (x - y) / (1 - y) := div_nonneg (by linarith) h1y.le
    have e1 : (x - y) / (1 - y) ≤ 1 := (div_le_one h1y).2 (by linarith)
    refine ⟨flagMix R _ (1 / 2) e0 e1 (by norm_num) le_rfl, ?_, Or.inl (flagMix_erasure R e0 e1)⟩
    rw [flagMix_entropy, binaryEntropy_half', ← hydef]
    field_simp; ring
  · have hy0 : 0 < y := by linarith
    have e0 : 0 ≤ (y - x) / y := div_nonneg (by linarith) hy0.le
    have e1 : (y - x) / y ≤ 1 := (div_le_one hy0).2 (by linarith)
    refine ⟨flagMix R _ 0 e0 e1 le_rfl (by norm_num), ?_, Or.inr (flagMix_revelation R e0 e1)⟩
    rw [flagMix_entropy, entropy_zero, ← hydef]
    field_simp; ring

end Mixture

/-! ### One step -/

section OneStep

variable {ℓ : ℕ}

/-- Ordered channels: the first-level entropies differ by `ℓ |H(W) - H(V)|` in
total. -/
theorem sum_abs_child_sub {G M : Fin ℓ → Fin ℓ → ZMod 2}
    (hM : Function.LeftInverse (kernelWord M) (kernelWord G)) {W V : FiniteBMS}
    (h : W.DegradesTo V ∨ V.DegradesTo W) :
    ∑ a, |(W.child G a).entropy - (V.child G a).entropy| = ℓ * |W.entropy - V.entropy| := by
  have hW := FiniteBMS.child_entropy_sum G M hM W
  have hV := FiniteBMS.child_entropy_sum G M hM V
  rcases h with h | h
  · have h2 := FiniteBMS.entropy_le_of_degradesTo h
    have hle := fun a => FiniteBMS.entropy_le_of_degradesTo (FiniteBMS.child_degradesTo h G a)
    rw [Finset.sum_congr rfl fun a _ => abs_of_nonpos (sub_nonpos.2 (hle a)),
      abs_of_nonpos (sub_nonpos.2 h2), Finset.sum_neg_distrib, Finset.sum_sub_distrib, hW, hV]
    ring
  · have h2 := FiniteBMS.entropy_le_of_degradesTo h
    have hle := fun a => FiniteBMS.entropy_le_of_degradesTo (FiniteBMS.child_degradesTo h G a)
    rw [Finset.sum_congr rfl fun a _ => abs_of_nonneg (sub_nonneg.2 (hle a)),
      abs_of_nonneg (sub_nonneg.2 h2), Finset.sum_sub_distrib, hW, hV]
    ring

variable {b T L : ℕ} {B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)}

theorem one_step (hL : 2 ≤ L) (hB : IsUnit (B 0))
    {G : Fin (b * T + L) → Fin (b * T + L) → ZMod 2}
    (hG : Function.LeftInverse (kernelWord (KT L B T)) (kernelWord G)) (W : FiniteBMS)
    {q x z : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1 / 2) (hq : binaryEntropy q = x) (hx0 : 0 < x) (hx1 : x < 1)
    {r : ℕ} (hr : r < b) (hx : b * x = r + z) :
    ∑ a, |(W.child G a).entropy - ideal b T L r z a| ≤
      ((b * T + L : ℕ) : ℝ) * |W.entropy - x| + (2 * DG L B T (Rb q q0 q1) r + L) := by
  have hWR := chEquiv_reliability W
  obtain ⟨R', hR', hcomp⟩ := exists_mixture W.reliability hx0 hx1
  have h1 := sum_abs_child_sub hG hcomp
  have h2 := profile_bound R' hG hr (by rw [hR']; exact hx)
  have h3 := DG_le_bsc (L := L) (T := T) R' q q0 q1 (hR'.trans hq.symm) hL hB hr
  rw [hR', ← hWR.entropy_eq] at h1
  rw [← h1]
  refine le_trans (Finset.sum_le_sum fun a _ => ?_)
    (le_trans (le_of_eq Finset.sum_add_distrib) (add_le_add le_rfl (h2.trans (by linarith))))
  rw [(hWR.child G a).entropy_eq]
  exact abs_sub_le _ _ _

end OneStep

/-! ### The ideal tree -/

section Tree

variable {ℓ : ℕ}

/-- State of the ideal tree at depth `J`, started at depth `a` in state `s`:
`none` is the interior state, `some e` an absorbed endpoint. -/
def endState (nx : ℕ → Fin ℓ → Option ℝ) : (J : ℕ) → ℕ → Option ℝ → (Fin J → Fin ℓ) → Option ℝ
  | 0, _, s, _ => s
  | J + 1, a, s, v => endState nx J (a + 1) (s.elim (nx a (v 0)) some) fun i => v i.succ

theorem sum_cons {J : ℕ} (f : (Fin (J + 1) → Fin ℓ) → ℝ) :
    ∑ v, f v = ∑ i : Fin ℓ, ∑ w : Fin J → Fin ℓ, f (Fin.cons i w) := by
  rw [← (Fin.consEquiv fun _ : Fin (J + 1) => Fin ℓ).sum_comp, Fintype.sum_prod_type]
  rfl

theorem endState_some (nx : ℕ → Fin ℓ → Option ℝ) (e : ℝ) :
    ∀ (J a : ℕ) (v : Fin J → Fin ℓ), endState nx J a (some e) v = some e
  | 0, _, _ => rfl
  | J + 1, a, v => endState_some nx e J (a + 1) _

/-- Admissible states: interior, `0` or `1`. -/
def OK (s : Option ℝ) : Prop := s = none ∨ s = some 0 ∨ s = some 1

theorem endState_ok {nx : ℕ → Fin ℓ → Option ℝ} (h : ∀ a i, OK (nx a i)) :
    ∀ (J a : ℕ) (s : Option ℝ) (v : Fin J → Fin ℓ), OK s → OK (endState nx J a s v)
  | 0, _, _, _, hs => hs
  | J + 1, a, s, v, hs => by
    refine endState_ok h J (a + 1) _ _ ?_
    cases s with
    | none => exact h _ _
    | some e => exact hs

/-- The interior fraction. -/
theorem interior_count {nx : ℕ → Fin ℓ → Option ℝ} {T : ℕ}
    (hT : ∀ a, (∑ i, if nx a i = none then (1 : ℝ) else 0) = T) (J : ℕ) :
    ∀ a, (∑ v, if endState nx J a none v = none then (1 : ℝ) else 0) = T ^ J := by
  induction J with
  | zero => intro a; simp [endState]
  | succ J ih =>
    intro a
    rw [sum_cons]
    have h : ∀ i : Fin ℓ, (∑ w : Fin J → Fin ℓ,
        if endState nx (J + 1) a none (Fin.cons i w) = none then (1 : ℝ) else 0) =
        T ^ J * if nx a i = none then 1 else 0 := by
      intro i
      simp only [endState, Fin.cons_zero, Fin.cons_succ, Option.elim]
      cases hs : nx a i with
      | none => simpa using ih (a + 1)
      | some e => simp [endState_some]
    rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, hT, pow_succ]

/-- Total error against the ideal tree. -/
noncomputable def Err (G : Fin ℓ → Fin ℓ → ZMod 2) (nx : ℕ → Fin ℓ → Option ℝ) (X : ℕ → ℝ)
    (J a : ℕ) (s : Option ℝ) (W : FiniteBMS) : ℝ :=
  ∑ v : Fin J → Fin ℓ, |(descend (FiniteBMS.child G) J W v).entropy -
    (endState nx J a s v).getD (X (a + J))|

theorem Err_succ (G : Fin ℓ → Fin ℓ → ZMod 2) (nx : ℕ → Fin ℓ → Option ℝ) (X : ℕ → ℝ)
    (J a : ℕ) (s : Option ℝ) (W : FiniteBMS) :
    Err G nx X (J + 1) a s W = ∑ i, Err G nx X J (a + 1) (s.elim (nx a i) some) (W.child G i) := by
  unfold Err
  rw [sum_cons]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [descend, endState, Fin.cons_zero, Fin.cons_succ]
  rw [show a + (J + 1) = a + 1 + J by ring]

theorem Err_endpoint {G : Fin ℓ → Fin ℓ → ZMod 2} (hG : IsInvertibleKernel ℓ G)
    (nx : ℕ → Fin ℓ → Option ℝ) (X : ℕ → ℝ) {e : ℝ} (he : e = 0 ∨ e = 1) (J a : ℕ)
    (W : FiniteBMS) : Err G nx X J a (some e) W = ℓ ^ J * |W.entropy - e| := by
  unfold Err
  simp only [endState_some, Option.getD_some]
  have hs := sum_descend_entropy G hG J W
  have hI := fun v => FiniteBMS.entropy_mem_Icc (descend (FiniteBMS.child G) J W v)
  have hW := FiniteBMS.entropy_mem_Icc W
  rcases he with rfl | rfl
  · simp only [sub_zero]
    rw [Finset.sum_congr rfl fun v _ => abs_of_nonneg (hI v).1, hs, abs_of_nonneg hW.1]
  · rw [Finset.sum_congr rfl fun v _ => abs_of_nonpos (sub_nonpos.2 (hI v).2),
      abs_of_nonpos (sub_nonpos.2 hW.2), Finset.sum_neg_distrib, Finset.sum_sub_distrib, hs]
    simp [Fintype.card_pi]; ring

/-- **Error propagation through the tree.** -/
theorem Err_le {G : Fin ℓ → Fin ℓ → ZMod 2} (hG : IsInvertibleKernel ℓ G)
    {nx : ℕ → Fin ℓ → Option ℝ} (hok : ∀ a i, OK (nx a i)) {X cost : ℕ → ℝ} {T : ℕ}
    (hT : ∀ a, (∑ i, if nx a i = none then (1 : ℝ) else 0) = T) (N : ℕ)
    (hstep : ∀ a < N, ∀ W : FiniteBMS, ∑ i, |(W.child G i).entropy - (nx a i).getD (X (a + 1))| ≤
      ℓ * |W.entropy - X a| + cost a) (J : ℕ) :
    ∀ a, a + J ≤ N → ∀ W, Err G nx X J a none W ≤
      ℓ ^ J * |W.entropy - X a| +
        ∑ j ∈ Finset.range J, (T : ℝ) ^ j * ℓ ^ (J - 1 - j) * cost (a + j) := by
  induction J with
  | zero =>
    intro a _ W
    unfold Err
    rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Fin ℓ)
      fun w hw => absurd (Subsingleton.elim _ _) hw]
    simp [endState, descend]
  | succ J ih =>
    intro a ha W
    rw [Err_succ]
    set S := ∑ j ∈ Finset.range J, (T : ℝ) ^ j * ℓ ^ (J - 1 - j) * cost (a + 1 + j) with hS
    have hi : ∀ i, Err G nx X J (a + 1) ((none : Option ℝ).elim (nx a i) some) (W.child G i) ≤
        ℓ ^ J * |(W.child G i).entropy - (nx a i).getD (X (a + 1))| +
          S * if nx a i = none then 1 else 0 := by
      intro i
      simp only [Option.elim]
      rcases hok a i with h | h | h
      · rw [h]; simpa using ih (a + 1) (by omega) (W.child G i)
      · rw [h, Err_endpoint hG nx X (Or.inl rfl)]; simp
      · rw [h, Err_endpoint hG nx X (Or.inr rfl)]; simp
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hT]
    have h1 := mul_le_mul_of_nonneg_left (hstep a (by omega) W)
      (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ J)
    have h2 : ∑ j ∈ Finset.range (J + 1), (T : ℝ) ^ j * ℓ ^ (J + 1 - 1 - j) * cost (a + j) =
        ℓ ^ J * cost a + S * T := by
      rw [Finset.sum_range_succ', hS, Finset.sum_mul, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show J + 1 - 1 - (j + 1) = J - 1 - j by omega, show a + (j + 1) = a + 1 + j by ring,
          pow_succ]
        ring
    rw [h2, pow_succ]
    linarith

/-! ### From depth `J` to every deeper level -/

theorem family_sum_le {G : Fin ℓ → Fin ℓ → ZMod 2} (hG : IsInvertibleKernel ℓ G)
    {nx : ℕ → Fin ℓ → Option ℝ} (hok : ∀ a i, OK (nx a i)) {X : ℕ → ℝ} {T : ℕ}
    (hT : ∀ a, (∑ i, if nx a i = none then (1 : ℝ) else 0) = T) {F : Finset FiniteBMS}
    (hF : F.Nonempty) {H : ℝ} (hH : ∀ W ∈ F, W.entropy = H) (J m : ℕ) :
    ∑ v, maxEnt G F hF (J + m) v ≤
      ℓ ^ (J + m) * H + ℓ ^ m * ((∑ W ∈ F, Err G nx X J 0 none W) + T ^ J) := by
  obtain ⟨W₁, hW₁⟩ := hF
  let g : (Fin J → Fin ℓ) → (Fin m → Fin ℓ) → ℝ := fun v w => F.sup' ⟨W₁, hW₁⟩ fun W =>
    (descend (FiniteBMS.child G) m (descend (FiniteBMS.child G) J W v) w).entropy
  have hg : ∀ v : Fin (J + m) → Fin ℓ, maxEnt G F ⟨W₁, hW₁⟩ (J + m) v =
      g (pathPrefix v) (pathSuffix v) := by
    intro v
    unfold maxEnt
    simp only [g]
    congr 1
    funext W
    rw [descend_split]
  simp_rw [hg]
  rw [sum_paths_split g]
  have hI := fun (V : FiniteBMS) => FiniteBMS.entropy_mem_Icc V
  have hcard : ∑ _w : Fin m → Fin ℓ, (1 : ℝ) = ℓ ^ m := by simp [Fintype.card_pi]
  have hv : ∀ v : Fin J → Fin ℓ, ∑ w, g v w ≤
      ℓ ^ m * (descend (FiniteBMS.child G) J W₁ v).entropy +
      ℓ ^ m * ((∑ W ∈ F, |(descend (FiniteBMS.child G) J W v).entropy -
        (endState nx J 0 none v).getD (X (0 + J))|) +
          if endState nx J 0 none v = none then 1 else 0) := by
    intro v
    have hg1 : ∀ w, g v w ≤ 1 := fun w => Finset.sup'_le _ _ fun W _ => (hI _).2
    have hsum1 : ∑ w, g v w ≤ ℓ ^ m := by
      rw [← hcard]; exact Finset.sum_le_sum fun w _ => hg1 w
    have hpow : (0 : ℝ) ≤ (ℓ : ℝ) ^ m := by positivity
    have hW1 := hI (descend (FiniteBMS.child G) J W₁ v)
    rcases endState_ok hok J 0 none v (Or.inl rfl) with h | h | h
    · rw [h]
      have h2 : 0 ≤ ∑ W ∈ F, |(descend (FiniteBMS.child G) J W v).entropy -
          (none : Option ℝ).getD (X (0 + J))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [if_pos rfl]
      nlinarith [mul_nonneg hpow hW1.1, mul_nonneg hpow h2]
    · rw [h]
      simp only [Option.getD_some, sub_zero, reduceCtorEq, if_false, add_zero]
      have h3 : ∑ w, g v w ≤ ∑ w, ∑ W ∈ F, (descend (FiniteBMS.child G) m
          (descend (FiniteBMS.child G) J W v) w).entropy :=
        Finset.sum_le_sum fun w _ => Finset.sup'_le _ _ fun W hW =>
          Finset.single_le_sum (f := fun W => (descend (FiniteBMS.child G) m
            (descend (FiniteBMS.child G) J W v) w).entropy) (fun W _ => (hI _).1) hW
      rw [Finset.sum_comm, Finset.sum_congr rfl fun W _ => sum_descend_entropy G hG m _,
        ← Finset.mul_sum] at h3
      rw [Finset.sum_congr rfl fun W _ => abs_of_nonneg (hI _).1]
      linarith [mul_nonneg hpow hW1.1]
    · rw [h]
      simp only [Option.getD_some, reduceCtorEq, if_false, add_zero]
      have h3 : 1 - (descend (FiniteBMS.child G) J W₁ v).entropy ≤
          ∑ W ∈ F, |(descend (FiniteBMS.child G) J W v).entropy - 1| := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun W =>
          |(descend (FiniteBMS.child G) J W v).entropy - 1|) (fun _ _ => abs_nonneg _) hW₁)
        rw [abs_sub_comm]; exact le_abs_self _
      have := mul_le_mul_of_nonneg_left h3 hpow
      linarith
  refine (Finset.sum_le_sum fun v _ => hv v).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    interior_count hT, Finset.sum_comm, sum_descend_entropy G hG J W₁, hH W₁ hW₁, pow_add]
  unfold Err
  ring

theorem pair_sum_le {G : Fin ℓ → Fin ℓ → ZMod 2} (hG : IsInvertibleKernel ℓ G)
    {nx : ℕ → Fin ℓ → Option ℝ} (hok : ∀ a i, OK (nx a i)) {X : ℕ → ℝ} {T : ℕ}
    (hT : ∀ a, (∑ i, if nx a i = none then (1 : ℝ) else 0) = T) (S E : FiniteBMS) (J m : ℕ) :
    ∑ v, |(descend (FiniteBMS.child G) (J + m) S v).entropy -
        (descend (FiniteBMS.child G) (J + m) E v).entropy| ≤
      ℓ ^ m * (Err G nx X J 0 none S + Err G nx X J 0 none E + T ^ J) := by
  let g : (Fin J → Fin ℓ) → (Fin m → Fin ℓ) → ℝ := fun v w =>
    |(descend (FiniteBMS.child G) m (descend (FiniteBMS.child G) J S v) w).entropy -
      (descend (FiniteBMS.child G) m (descend (FiniteBMS.child G) J E v) w).entropy|
  have hg : ∀ v : Fin (J + m) → Fin ℓ, |(descend (FiniteBMS.child G) (J + m) S v).entropy -
      (descend (FiniteBMS.child G) (J + m) E v).entropy| = g (pathPrefix v) (pathSuffix v) := by
    intro v; simp only [g]; rw [descend_split, descend_split]
  simp_rw [hg]
  rw [sum_paths_split g]
  have hI := fun (V : FiniteBMS) => FiniteBMS.entropy_mem_Icc V
  have hcard : ∑ _w : Fin m → Fin ℓ, (1 : ℝ) = ℓ ^ m := by simp [Fintype.card_pi]
  have hpow : (0 : ℝ) ≤ (ℓ : ℝ) ^ m := by positivity
  have hv : ∀ v : Fin J → Fin ℓ, ∑ w, g v w ≤ ℓ ^ m *
      (|(descend (FiniteBMS.child G) J S v).entropy - (endState nx J 0 none v).getD (X (0 + J))| +
        |(descend (FiniteBMS.child G) J E v).entropy - (endState nx J 0 none v).getD (X (0 + J))| +
        if endState nx J 0 none v = none then 1 else 0) := by
    intro v
    set S' := descend (FiniteBMS.child G) J S v
    set E' := descend (FiniteBMS.child G) J E v
    have hS := sum_descend_entropy G hG m S'
    have hE := sum_descend_entropy G hG m E'
    rcases endState_ok hok J 0 none v (Or.inl rfl) with h | h | h
    · rw [h, if_pos rfl]
      have h1 : ∑ w, g v w ≤ ℓ ^ m := by
        rw [← hcard]
        refine Finset.sum_le_sum fun w _ => ?_
        have a1 := hI (descend (FiniteBMS.child G) m S' w)
        have a2 := hI (descend (FiniteBMS.child G) m E' w)
        exact abs_sub_le_iff.2 ⟨by linarith [a1.2, a2.1], by linarith [a1.1, a2.2]⟩
      have h2 := mul_nonneg hpow (add_nonneg
        (abs_nonneg (S'.entropy - (none : Option ℝ).getD (X (0 + J))))
        (abs_nonneg (E'.entropy - (none : Option ℝ).getD (X (0 + J)))))
      linarith
    · rw [h]
      simp only [Option.getD_some, sub_zero, reduceCtorEq, if_false, add_zero]
      rw [abs_of_nonneg (hI S').1, abs_of_nonneg (hI E').1, mul_add, ← hS, ← hE,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have a1 := hI (descend (FiniteBMS.child G) m S' w)
      have a2 := hI (descend (FiniteBMS.child G) m E' w)
      exact abs_sub_le_iff.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.1, a2.1]⟩
    · rw [h]
      simp only [Option.getD_some, reduceCtorEq, if_false, add_zero]
      rw [abs_of_nonpos (sub_nonpos.2 (hI S').2), abs_of_nonpos (sub_nonpos.2 (hI E').2)]
      have : (ℓ : ℝ) ^ m * (-(S'.entropy - 1) + -(E'.entropy - 1)) =
          ∑ w : Fin m → Fin ℓ, ((1 - (descend (FiniteBMS.child G) m S' w).entropy) +
            (1 - (descend (FiniteBMS.child G) m E' w).entropy)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hS, hE, hcard]
        ring
      rw [this]
      refine Finset.sum_le_sum fun w _ => ?_
      have a1 := hI (descend (FiniteBMS.child G) m S' w)
      have a2 := hI (descend (FiniteBMS.child G) m E' w)
      exact abs_sub_le_iff.2 ⟨by linarith [a1.2, a2.2], by linarith [a1.2, a2.2]⟩
  refine (Finset.sum_le_sum fun v _ => hv v).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, interior_count hT]
  rfl

end Tree

end Toeplitz
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
