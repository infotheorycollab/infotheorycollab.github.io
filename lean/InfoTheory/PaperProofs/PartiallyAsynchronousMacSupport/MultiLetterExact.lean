import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.MultiLetterAchievability3
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.AxisAchievability
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.SeparateConcavity

/-!
# Theorem 1: Exact Multi-Letter Capacity Region, Rational Ray Formula, and Lower Semicomputability

Completes Theorem 1 (`thm:multiletter`) in `main.tex`:
1. `theorem1_interior_achievable`: every strict interior point `(R₁, R₂)` of a multi-letter
   pentagon satisfies `IsPartAsyncMacAchievable W α R₁ R₂`.
2. `theorem1_achievability` & `theorem1_exact`: `C_α(W) = M_α(W)` for every `α ∈ (0, 1)`.
3. `theorem1_rat_ray`: eq. (7) for rational `α = a / b ∈ (0, 1)`.
4. `theorem1_lower_semicomputable`: monotone sequence of rational lower bounds converging to
   `C_ray(W, a / b, w₁, w₂)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private lemma mle_probDist_ext {α : Type*} [Fintype α] {p q : ProbDist α}
    (h : ∀ x, p.pmf x = q.pmf x) : p = q := by
  cases p; cases q; congr 1; funext x; exact h x

private lemma shortMinJ_S_le {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) (S : SubsetId)
    {e₁ e₂ : ℕ} (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) :
    shortMinJ_S W hd P₁ P₂ S ≤ shortJ_S W hd P₁ P₂ S e₁ e₂ he₁ he₂ := by
  let f : Fin (d_m + 1) × Fin (d_m + 1) → ℝ := fun e =>
    shortJ_S W hd P₁ P₂ S e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)
  change Finset.univ.inf' Finset.univ_nonempty f ≤ f (⟨e₁, Nat.lt_succ_of_le he₁⟩, ⟨e₂, Nat.lt_succ_of_le he₂⟩)
  exact Finset.inf'_le f (Finset.mem_univ _)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### 1. Interior Achievability (`0 < R₁, 0 < R₂`) -/

/-- Symmetry helper: `exists_distinguishable_sender2` from `shortJ_S .s2 > 0`. -/
lemma exists_distinguishable_sender2 {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hm : 1 ≤ m) (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    {e₁ e₂ : ℕ} (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m)
    (hpos : 0 < shortJ_S W hd P₁ P₂ .s2 e₁ e₂ he₁ he₂) :
    ∃ (a₂ : X₁) (b₂ b₂' : X₂), W.trans (a₂, b₂) ≠ W.trans (a₂, b₂') := by
  classical
  let Wswap : MACChannel X₂ X₁ Y :=
    { trans := fun p y => W.trans (p.2, p.1) y
      nonneg := fun p y => W.nonneg (p.2, p.1) y
      sum_one := fun p => W.sum_one (p.2, p.1) }
  have hswap_J : shortJ_S Wswap hd P₂ P₁ .s1 e₂ e₁ he₂ he₁ = shortJ_S W hd P₁ P₂ .s2 e₁ e₂ he₁ he₂ := by
    unfold shortJ_S
    have hmap : (shortBlockJoint Wswap hd P₂ P₁ e₂ e₁ he₂ he₁).map (fun t => (t.1, t.2.2, t.2.1)) =
        (shortBlockJoint W hd P₁ P₂ e₁ e₂ he₁ he₂).map (fun t => (t.2.1, t.2.2, t.1)) := by
      unfold shortBlockJoint
      rw [map_comp_eq, map_comp_eq]
      apply mle_probDist_ext; rintro ⟨u₂, z, u₁⟩
      unfold shortBlockFullJoint ProbDist.map; dsimp only
      let e : (((Fin m → X₂) × (Fin m → X₂) × (Fin m → X₂)) × ((Fin m → X₁) × (Fin m → X₁) × (Fin m → X₁)) × (Fin (m + d_m) → Y)) ≃
          (((Fin m → X₁) × (Fin m → X₁) × (Fin m → X₁)) × ((Fin m → X₂) × (Fin m → X₂) × (Fin m → X₂)) × (Fin (m + d_m) → Y)) :=
        { toFun := fun t => (t.2.1, t.1, t.2.2), invFun := fun t => (t.2.1, t.1, t.2.2)
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨_, _, _⟩ => rfl }
      exact Fintype.sum_equiv e _ _ (fun t => by
        dsimp only [e, Equiv.coe_fn_mk, Wswap, DMC.power, Function.comp]
        rw [mul_comm ((tripleProd P₂).pmf t.1)])
    dsimp only; rw [hmap]
  obtain ⟨b₂, b₂', a₂, hne⟩ := exists_distinguishable_sender1 Wswap hd P₂ P₁ he₂ he₁ (hswap_J.symm ▸ hpos)
  exact ⟨a₂, b₂, b₂', fun h => hne (mle_probDist_ext fun y => congrFun h y)⟩

private lemma condMutualInfo_le_shannonEntropy_mid {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (Q : ProbDist (A × B × C)) :
    condMutualInfo Q ≤ shannonEntropy (Q.map (fun t => t.2.1)) := by
  unfold condMutualInfo
  have hsub : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) -
      shannonEntropy (Q.map (fun t => t.2.2)) ≤ shannonEntropy (Q.map (fun t => t.2.1)) := by
    have := shannonEntropy_subadd (Q.map (fun t => (t.2.1, t.2.2)))
    rw [← probDist_map_fst, ← probDist_map_snd, map_comp_eq, map_comp_eq] at this
    change shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) ≤
      shannonEntropy (Q.map (fun t => t.2.1)) + shannonEntropy (Q.map (fun t => t.2.2)) at this
    linarith
  have hmon : shannonEntropy (Q.map (fun t => (t.1, t.2.2))) ≤ shannonEntropy Q := by
    let e : (A × B × C) ≃ (B × (A × C)) :=
      ⟨fun t => (t.2.1, (t.1, t.2.2)), fun t => (t.2.1, t.1, t.2.2), fun ⟨_, _, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
    have h := condEntropy_nonneg (Q.map e)
    unfold condEntropy at h
    rw [shannonEntropy_map_equiv e, ← probDist_map_snd, map_comp_eq] at h
    change 0 ≤ shannonEntropy Q - shannonEntropy (Q.map (fun t => (t.1, t.2.2))) at h
    linarith
  linarith

/-- Upper bound `shortJ_S W hd P₁ P₂ S 0 0 ≤ m * log2 |Y|` (at `e = (0, 0)`, coordinates `[m, m + d_m)`
    depend only on next-block words independent of `(U₁, U₂)`). -/
lemma shortJ_S_le_m_log_cardY {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) (S : SubsetId) :
    shortMinJ_S W hd P₁ P₂ S ≤ ((m + d_m : ℕ) : ℝ) * log2 (Fintype.card Y : ℝ) := by
  have hle0 : shortMinJ_S W hd P₁ P₂ S ≤ shortJ_S W hd P₁ P₂ S 0 0 (Nat.zero_le _) (Nat.zero_le _) :=
    shortMinJ_S_le W hd P₁ P₂ S (Nat.zero_le _) (Nat.zero_le _)
  refine le_trans hle0 ?_
  have hcard : (Fintype.card (Fin (m + d_m) → Y) : ℝ) = (Fintype.card Y : ℝ) ^ (m + d_m) := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hlog : log2 (Fintype.card (Fin (m + d_m) → Y) : ℝ) = ((m + d_m : ℕ) : ℝ) * log2 (Fintype.card Y : ℝ) := by
    rw [hcard]; unfold log2; rw [Real.log_pow, mul_div_assoc]
  rw [← hlog]
  let J := shortBlockJoint W hd P₁ P₂ 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have : Nonempty (Fin (m + d_m) → Y) := by
    by_contra h; rw [not_nonempty_iff] at h
    have h0 : ∑ x, J.pmf x = 0 := by rw [Finset.univ_eq_empty]; exact Finset.sum_empty
    linarith [J.sum_one]
  cases S with
  | s1 =>
    dsimp only [shortJ_S]
    exact le_trans (condMutualInfo_le_shannonEntropy_mid _) (shannonEntropy_le_log2_card _)
  | s2 =>
    dsimp only [shortJ_S]
    exact le_trans (condMutualInfo_le_shannonEntropy_mid _) (shannonEntropy_le_log2_card _)
  | s12 =>
    dsimp only [shortJ_S]
    calc mutualInfo (J.map (fun t => ((t.1, t.2.1), t.2.2)))
        ≤ shannonEntropy (J.map (fun t => ((t.1, t.2.1), t.2.2))).snd := by
          unfold mutualInfo
          let P := J.map (fun t => ((t.1, t.2.1), t.2.2))
          have h := condEntropy_nonneg (P.map (Equiv.prodComm _ _))
          unfold condEntropy at h
          rw [shannonEntropy_map_equiv (Equiv.prodComm _ _), ← probDist_map_snd, map_comp_eq] at h
          have hfst : P.map (Prod.snd ∘ ⇑(Equiv.prodComm ((Fin m → X₁) × (Fin m → X₂)) (Fin (m + d_m) → Y))) = P.fst := by
            rw [← probDist_map_fst]; rfl
          rw [hfst] at h
          linarith
      _ ≤ log2 (Fintype.card (Fin (m + d_m) → Y) : ℝ) := shannonEntropy_le_log2_card _

private lemma shortBlockEffDMC_expect_eq {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d_m : ℕ} (hd_m : d_m < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂)) (S : SubsetId)
    {e₁ e₂ : ℕ} (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m) :
    distExpect ((shortBlockEffDMC W hd_m P₁ P₂ e₁ e₂ he₁ he₂).joint (P₁.prod P₂))
      (fun t => colInfoDensity (shortBlockEffDMC W hd_m P₁ P₂ e₁ e₂ he₁ he₂) P₁ P₂ S t.1.1 t.1.2 t.2) =
    shortJ_S W hd_m P₁ P₂ S e₁ e₂ he₁ he₂ := by
  classical
  rw [colInfoDensity_expect_eq]
  have hjoint_eq : (shortBlockEffDMC W hd_m P₁ P₂ e₁ e₂ he₁ he₂).joint (P₁.prod P₂) =
      (shortBlockJoint W hd_m P₁ P₂ e₁ e₂ he₁ he₂).map (fun t => ((t.1, t.2.1), t.2.2)) := by
    unfold shortBlockJoint
    rw [map_comp_eq]
    apply mle_probDist_ext; rintro ⟨⟨u₁, u₂⟩, z⟩
    unfold shortBlockFullJoint shortBlockEffDMC DMC.joint ProbDist.prod ProbDist.map tripleProd
    dsimp only [Function.comp]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁p _ => ?_
    rw [Finset.sum_eq_single u₁]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₁n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u₂p _ => ?_
      rw [Finset.sum_eq_single u₂]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₂n _ => ?_
        rw [Finset.sum_eq_single z]
        · simp only [ProbDist.prod, ↓reduceIte]; ring
        · intro z' _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u₂c _ hu2; exact Finset.sum_eq_zero fun u₂n _ => Finset.sum_eq_zero fun z' _ => by simp [hu2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u₁c _ hu1; exact Finset.sum_eq_zero fun u₁n _ => Finset.sum_eq_zero fun u₂p _ =>
        Finset.sum_eq_zero fun u₂c _ => Finset.sum_eq_zero fun u₂n _ => Finset.sum_eq_zero fun z' _ => by simp [hu1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hjoint_eq]
  cases S with
  | s1 =>
    dsimp only [shortJ_S]
    rw [map_comp_eq]; rfl
  | s2 =>
    dsimp only [shortJ_S]
    rw [map_comp_eq]; rfl
  | s12 => rfl

set_option maxHeartbeats 3200000 in
/-- **Theorem 1 Interior Achievability:** For any `m ≥ 1`, `P₁, P₂`, and `(R₁, R₂)` strictly inside
    the multi-letter pentagon `{0 < R₁, 0 < R₂, R(S) < F_S(m, P₁, P₂)}`,
    `IsPartAsyncMacAchievable W α R₁ R₂` holds! -/
theorem theorem1_interior_achievable (hmc : McDiarmid1989Input)
    {X₁ X₂ Y : Type} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y]
    (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {m : ℕ} (hm : 1 ≤ m) (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    {R₁ R₂ : ℝ} (hR₁_pos : 0 < R₁) (hR₂_pos : 0 < R₂)
    (hF1 : R₁ < shortF_S W α hα0 hα1 m hm P₁ P₂ .s1)
    (hF2 : R₂ < shortF_S W α hα0 hα1 m hm P₁ P₂ .s2)
    (hF12 : R₁ + R₂ < shortF_S W α hα0 hα1 m hm P₁ P₂ .s12) :
    IsPartAsyncMacAchievable W α R₁ R₂ := by
  classical
  have hm_pos : 0 < m := by omega
  let d_m := Nat.floor (α * (m : ℝ))
  have hd_m : d_m < m := (Nat.floor_lt (by positivity)).mpr (by nlinarith [show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm_pos])
  let θ_m := α * (m : ℝ) - (d_m : ℝ)
  have hθ_nn : 0 ≤ θ_m := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hθ_lt : θ_m < 1 := by linarith [Nat.lt_floor_add_one (α * (m : ℝ))]
  -- Step 1: Extract distinguishing pilot pairs for both senders from `F_{.s1} > 0, F_{.s2} > 0`!
  have hmin1_pos : 0 < shortMinJ_S W hd_m P₁ P₂ .s1 := by
    have hF1_pos : 0 < shortF_S W α hα0 hα1 m hm P₁ P₂ .s1 := lt_trans hR₁_pos hF1
    unfold shortF_S at hF1_pos
    have hcoeff : 0 < (1 - θ_m) / (m : ℝ) := div_pos (by linarith) (by exact_mod_cast hm_pos)
    exact pos_of_mul_pos_right hF1_pos hcoeff.le
  have hmin2_pos : 0 < shortMinJ_S W hd_m P₁ P₂ .s2 := by
    have hF2_pos : 0 < shortF_S W α hα0 hα1 m hm P₁ P₂ .s2 := lt_trans hR₂_pos hF2
    unfold shortF_S at hF2_pos
    have hcoeff : 0 < (1 - θ_m) / (m : ℝ) := div_pos (by linarith) (by exact_mod_cast hm_pos)
    exact pos_of_mul_pos_right hF2_pos hcoeff.le
  have hJ1_pos : 0 < shortJ_S W hd_m P₁ P₂ .s1 0 0 (Nat.zero_le _) (Nat.zero_le _) :=
    lt_of_lt_of_le hmin1_pos (shortMinJ_S_le W hd_m P₁ P₂ .s1 (Nat.zero_le _) (Nat.zero_le _))
  have hJ2_pos : 0 < shortJ_S W hd_m P₁ P₂ .s2 0 0 (Nat.zero_le _) (Nat.zero_le _) :=
    lt_of_lt_of_le hmin2_pos (shortMinJ_S_le W hd_m P₁ P₂ .s2 (Nat.zero_le _) (Nat.zero_le _))
  obtain ⟨a₁, a₁', b₁, hne1⟩ := exists_distinguishable_sender1 W hd_m P₁ P₂ (Nat.zero_le _) (Nat.zero_le _) hJ1_pos
  obtain ⟨a₂, b₂, b₂', hne2⟩ := exists_distinguishable_sender2 W hm hd_m P₁ P₂ (Nat.zero_le _) (Nat.zero_le _) hJ2_pos
  let γ : ℝ := max (1 / 2) (max (bhattCoeff (macOutDist W a₁ b₁) (macOutDist W a₁' b₁))
                                (bhattCoeff (macOutDist W a₂ b₂) (macOutDist W a₂ b₂')))
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hγ_lt : γ < 1 := by
    apply max_lt (by norm_num) (max_lt _ _)
    · exact bhattCoeff_lt_one_of_ne hne1
    · exact bhattCoeff_lt_one_of_ne fun h => hne2 (funext fun y => congrArg (fun p : ProbDist Y => p.pmf y) h)
  have hb1 : bhattCoeff (macOutDist W a₁ b₁) (macOutDist W a₁' b₁) ≤ γ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hb2 : bhattCoeff (macOutDist W a₂ b₂) (macOutDist W a₂ b₂') ≤ γ := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Step 2: Choose `ζ, η, ρ, κ`!
  let ζ : ℝ := min (shortF_S W α hα0 hα1 m hm P₁ P₂ .s1 - R₁)
    (min (shortF_S W α hα0 hα1 m hm P₁ P₂ .s2 - R₂) (shortF_S W α hα0 hα1 m hm P₁ P₂ .s12 - (R₁ + R₂))) / 4
  have hζ : 0 < ζ := by
    dsimp only [ζ]; apply div_pos (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (by norm_num)
  let η : ℝ := ζ
  let M_Y : ℝ := ((m + d_m : ℕ) : ℝ) * log2 (Fintype.card Y : ℝ) + 1
  have hMY_pos : 0 < M_Y := by
    have hcardY : 1 ≤ Fintype.card Y := by
      by_contra h0; push_neg at h0
      haveI : IsEmpty Y := Fintype.card_eq_zero_iff.mp (by omega)
      exact hne1 (mle_probDist_ext fun y => isEmptyElim y)
    have hlog_nn : 0 ≤ log2 (Fintype.card Y : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast hcardY)) (Real.log_pos (by norm_num)).le
    dsimp only [M_Y]; positivity
  let ρ : ℝ := min (1 / 4) (min ((1 - θ_m) / (24 * (m : ℝ))) (ζ / (24 * M_Y)))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (lt_min (div_pos (by linarith) (by positivity)) (by positivity))
  have hρ_le1 : ρ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  -- Uniform finite bound `K_bd > 0` on `|colInfoDensity|` over all `(S, e₁, e₂)`
  let K_bd : ℝ := 1 + ∑ S : SubsetId,
    colInfoMax (fun e : Fin (d_m + 1) × Fin (d_m + 1) =>
      shortBlockEffDMC W hd_m P₁ P₂ e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)) P₁ P₂ S
  have hcolMax_nn : ∀ S : SubsetId,
      0 ≤ colInfoMax (fun e : Fin (d_m + 1) × Fin (d_m + 1) =>
        shortBlockEffDMC W hd_m P₁ P₂ e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)) P₁ P₂ S :=
    fun S => by
      unfold colInfoMax
      exact add_nonneg zero_le_one
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hK_bd_pos : 0 < K_bd := by
    have : 0 ≤ ∑ S : SubsetId, colInfoMax (fun e : Fin (d_m + 1) × Fin (d_m + 1) =>
        shortBlockEffDMC W hd_m P₁ P₂ e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)) P₁ P₂ S :=
      Finset.sum_nonneg fun S _ => hcolMax_nn S
    linarith
  have hK_bd : ∀ (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m)
      (u₁ : Fin m → X₁) (u₂ : Fin m → X₂) (z : Fin (m + d_m) → Y),
      |colInfoDensity (shortBlockEffDMC W hd_m P₁ P₂ e₁ e₂ he₁ he₂) P₁ P₂ S u₁ u₂ z| ≤ K_bd := by
    intro S e₁ e₂ he₁ he₂ u₁ u₂ z
    have h1 := abs_colInfoDensity_le_colInfoMax
      (fun e : Fin (d_m + 1) × Fin (d_m + 1) =>
        shortBlockEffDMC W hd_m P₁ P₂ e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt))
      P₁ P₂ S (⟨e₁, Nat.lt_succ_of_le he₁⟩, ⟨e₂, Nat.lt_succ_of_le he₂⟩) u₁ u₂ z
    have h2 : colInfoMax (fun e : Fin (d_m + 1) × Fin (d_m + 1) =>
        shortBlockEffDMC W hd_m P₁ P₂ e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)) P₁ P₂ S ≤
      ∑ S' : SubsetId, colInfoMax (fun e : Fin (d_m + 1) × Fin (d_m + 1) =>
        shortBlockEffDMC W hd_m P₁ P₂ e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)) P₁ P₂ S' :=
      Finset.single_le_sum (fun S' _ => hcolMax_nn S') (Finset.mem_univ S)
    dsimp only [K_bd]; linarith
  -- Choose `κ > 0` small enough for all exponential bounds!
  let c_mc2 : ℝ := 2 * ((ρ ^ 4 / 162) * (1 - α)) ^ 2 / 16
  let c_pil : ℝ := (ρ ^ 4 / 162) * (1 - α) * (-Real.log γ)
  have hc_mc2 : 0 < c_mc2 := by positivity
  have hc_pil : 0 < c_pil := by
    have : 0 < -Real.log γ := by linarith [Real.log_neg hγ_pos hγ_lt]
    positivity
  let κ : ℝ := min (min (R₁ / 2) (R₂ / 2)) (min (c_mc2 / (16 * Real.log 2)) (c_pil / (16 * Real.log 2)))
  have hκ : 0 < κ := by
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  -- Now prove `IsPartAsyncMacAchievable W α R₁ R₂`!
  refine ⟨hR₁_pos.le, hR₂_pos.le, fun ε hε => ?_⟩
  let c_mc1 : ℝ := 2 * ρ ^ 2
  let c_miss : ℝ := 2 * ζ ^ 2 / ((2 * K_bd) ^ 2)
  let c_fa : ℝ := ζ * Real.log 2
  let c_col : ℝ := κ * Real.log 2
  have hc_mc1 : 0 < c_mc1 := by positivity
  have hc_miss : 0 < c_miss := by positivity
  have hc_fa : 0 < c_fa := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  have hc_col : 0 < c_col := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
  let c_all : ℝ := min (min (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)) (min c_fa c_col) / 2
  have hc_all : 0 < c_all := by
    have : 0 < min (min (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)) (min c_fa c_col) :=
      lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min hc_mc1 hc_miss)) (lt_min hc_fa hc_col)
    positivity
  obtain ⟨X₀, hX₀⟩ := poly3_mul_exp_lt_one hc_all (show (0 : ℝ) < 256 / min 1 ε by positivity)
  let N₀ : ℕ := max (max (4 * m + 10) (Nat.ceil (max X₀ (64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ)) + 10))
    (Nat.ceil (16 * (m : ℝ) ^ 2 / ((1 - θ_m) / 2)) + 10)
  refine ⟨N₀, by omega, fun n hn => ?_⟩
  let D := min ⌊α * (n : ℝ)⌋₊ (n - 1)
  let M₁ := max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊
  let M₂ := max 1 ⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊
  let B := n / m
  let r := n % m
  have hn_eq : n = m * B + r := by rw [mul_comm]; exact (Nat.div_add_mod' n m).symm
  have hr_lt : r < m := Nat.mod_lt n hm_pos
  have hD : D < n := Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hB_pos : 0 < B := Nat.div_pos (by omega) hm_pos
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hD_eq : D = ⌊α * (n : ℝ)⌋₊ := min_eq_left (by
    have hlt : α * (n : ℝ) < (n : ℝ) := by have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); nlinarith
    have := (Nat.floor_lt (by positivity)).mpr hlt; omega)
  have hwindow : d_m * B ≤ D := by
    rw [hD_eq]
    have h1 : ((d_m * B : ℕ) : ℝ) ≤ α * (n : ℝ) := by
      have hdm_le : (d_m : ℝ) ≤ α * (m : ℝ) := Nat.floor_le (by positivity)
      have hBm_le : (B : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n m
      push_cast; nlinarith
    exact Nat.le_floor h1
  let C := max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * κ)⌉₊
  have hC_pos : 0 < C := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  -- Exponential decay helpers from `hX₀`
  have hn_ge_X0 : X₀ ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (Nat.le_ceil _))
      (by exact_mod_cast (show Nat.ceil (max X₀ (64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ)) ≤ n by omega))
  have hsmall3 : (n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)) < min 1 ε / 256 := by
    have h1 : (256 / min 1 ε) * ((n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ))) < 1 := by linarith [hX₀ (n : ℝ) hn_ge_X0]
    have hmin_pos : 0 < min 1 ε := lt_min zero_lt_one hε
    have h2 := mul_lt_mul_of_pos_left h1 (show 0 < min 1 ε / 256 by positivity)
    have hcancel : (min 1 ε / 256) * (256 / min 1 ε) = 1 := by field_simp
    linarith [show (min 1 ε / 256) * ((256 / min 1 ε) * ((n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)))) =
      (n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)) by rw [← mul_assoc, hcancel, one_mul]]
  have hsmall6 : (n : ℝ) ^ 6 * Real.exp (-(2 * c_all) * (n : ℝ)) < (min 1 ε / 256) ^ 2 := by
    have hsq : ((n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ))) ^ 2 = (n : ℝ) ^ 6 * Real.exp (-(2 * c_all) * (n : ℝ)) := by
      rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]; congr 2; ring
    rw [← hsq]; exact pow_lt_pow_left₀ hsmall3 (by positivity) (by norm_num)
  have hnd_ge : (1 - α) * (n : ℝ) ≤ ((n - D : ℕ) : ℝ) := by
    have hD_le : (D : ℝ) ≤ α * (n : ℝ) := by rw [hD_eq]; exact Nat.floor_le (by positivity)
    rw [Nat.cast_sub hD.le]; linarith
  have hC_ub : (C : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * κ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * κ) := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : (⌈(2 : ℝ) ^ ((n : ℝ) * κ)⌉₊ : ℝ) < (2 : ℝ) ^ ((n : ℝ) * κ) + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [C]; rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
  have hC_lb : (2 : ℝ) ^ ((n : ℝ) * κ) ≤ (C : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈(2 : ℝ) ^ ((n : ℝ) * κ)⌉₊)
  -- Step 3: Select deterministic pilot draw `ω` via `exists_good_pilot_draw`!
  have hgood_pil : ∃ ω : Fin n → PhasePilotDraw C,
      ((maskSize1 ω : ℝ) < 2 * ρ * (n : ℝ)) ∧
      ((maskSize2 ω : ℝ) < 2 * ρ * (n : ℝ)) ∧
      (∀ H H' : PilotHyp D C, H ≠ H' → (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ) < (distPilotCount hD.le ω H H' : ℝ)) := by
    apply exists_good_pilot_draw hmc (by omega) hD hρ_pos hρ_le1
    have hcard_hyp : (Fintype.card (PilotHyp D C) : ℝ) ≤ (n : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (2 * (n : ℝ) * κ)) := by
      have : Fintype.card (PilotHyp D C) = (D + 1) * (D + 1) * C * C := by
        simp [PilotHyp, Fintype.card_prod, Fintype.card_fin]; ring
      rw [this]; push_cast
      have hD1 : (D + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hD
      have hC2 : (C : ℝ) * (C : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * (n : ℝ) * κ) := by
        have h1 : (C : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * κ)) ^ 2 := pow_le_pow_left₀ (by positivity) hC_ub 2
        have h2 : ((2 : ℝ) ^ ((n : ℝ) * κ)) ^ 2 = (2 : ℝ) ^ (2 * (n : ℝ) * κ) := by
          rw [sq, ← Real.rpow_add (by norm_num)]; congr 1; ring
        nlinarith
      have hD2 : (D + 1 : ℝ) * (D + 1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc (D + 1 : ℝ) * (D + 1 : ℝ) * (C : ℝ) * (C : ℝ)
          = ((D + 1 : ℝ) * (D + 1 : ℝ)) * ((C : ℝ) * (C : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (2 * (n : ℝ) * κ)) := mul_le_mul hD2 hC2 (by positivity) (by positivity)
    have h2pow_eq : (2 : ℝ) ^ (4 * (n : ℝ) * κ) = Real.exp (4 * κ * Real.log 2 * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    have h4κ_le : 4 * κ * Real.log 2 ≤ c_mc2 / 2 := by
      have h1 : κ ≤ c_mc2 / (16 * Real.log 2) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2 := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hc_mc1_ge : c_all ≤ c_mc1 := by
      dsimp only [c_all]; have := min_le_left (min (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)) (min c_fa c_col)
      have := min_le_right (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)
      have := min_le_left c_mc1 c_miss; linarith
    have hc_mc2_ge : 2 * c_all ≤ c_mc2 / 2 := by
      dsimp only [c_all]; have := min_le_left (min (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)) (min c_fa c_col)
      have := min_le_left (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)
      have := min_le_left (c_mc2 / 2) (c_pil / 2); linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hmin1 : min 1 ε ≤ 1 := min_le_left _ _
    have ht1 : 2 * Real.exp (-2 * (ρ * (n : ℝ)) ^ 2 / (n : ℝ)) < 1 / 2 := by
      have heq : -2 * (ρ * (n : ℝ)) ^ 2 / (n : ℝ) = -c_mc1 * (n : ℝ) := by
        dsimp only [c_mc1]; have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp
      rw [heq]
      have h1 : Real.exp (-c_mc1 * (n : ℝ)) ≤ (n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ)) := by
        have : Real.exp (-c_mc1 * (n : ℝ)) ≤ Real.exp (-c_all * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
        have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
        nlinarith [Real.exp_pos (-c_all * (n : ℝ))]
      linarith
    have ht2 : (Fintype.card (PilotHyp D C) : ℝ) ^ 2 *
        Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ))) < 1 / 2 := by
      have hexp_le : Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ))) ≤
          Real.exp (-c_mc2 * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hsq : ((ρ ^ 4 / 162) * (1 - α) * (n : ℝ)) ^ 2 ≤ ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) ^ 2 := by
          have h1 : (ρ ^ 4 / 162) * (1 - α) * (n : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnd_ge (by positivity)
          exact pow_le_pow_left₀ (by positivity) h1 2
        have h1 : -2 * ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ)) ≤
            -2 * ((ρ ^ 4 / 162) * (1 - α) * (n : ℝ)) ^ 2 / (16 * (n : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have h2 : -2 * ((ρ ^ 4 / 162) * (1 - α) * (n : ℝ)) ^ 2 / (16 * (n : ℝ)) = -c_mc2 * (n : ℝ) := by
          dsimp only [c_mc2]; have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp
        linarith
      have hcard2 : (Fintype.card (PilotHyp D C) : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (n : ℝ) * κ) := by
        have h1 : (Fintype.card (PilotHyp D C) : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (2 * (n : ℝ) * κ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcard_hyp 2
        have h2 : ((2 : ℝ) ^ (2 * (n : ℝ) * κ)) ^ 2 = (2 : ℝ) ^ (4 * (n : ℝ) * κ) := by
          rw [sq, ← Real.rpow_add (by norm_num)]; congr 1; ring
        calc (Fintype.card (PilotHyp D C) : ℝ) ^ 2
            ≤ ((n : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (2 * (n : ℝ) * κ))) ^ 2 := h1
          _ = 16 * (n : ℝ) ^ 4 * ((2 : ℝ) ^ (2 * (n : ℝ) * κ)) ^ 2 := by ring
          _ = 16 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (4 * (n : ℝ) * κ) := by rw [h2]
      have hmul : (Fintype.card (PilotHyp D C) : ℝ) ^ 2 *
          Real.exp (-2 * ((ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)) ^ 2 / (16 * (n : ℝ))) ≤
          16 * ((n : ℝ) ^ 6 * Real.exp (-(2 * c_all) * (n : ℝ))) := by
        have h1 := mul_le_mul hcard2 hexp_le (Real.exp_pos _).le (by positivity)
        rw [h2pow_eq, mul_assoc, ← Real.exp_add] at h1
        have h2 : Real.exp (4 * κ * Real.log 2 * (n : ℝ) + -c_mc2 * (n : ℝ)) ≤ Real.exp (-(2 * c_all) * (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hcoef : 4 * κ * Real.log 2 - c_mc2 ≤ -(2 * c_all) := by linarith
          have hmuln := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) n)
          linarith
        have h46 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by omega)
        calc _ ≤ 16 * (n : ℝ) ^ 4 * Real.exp (-(2 * c_all) * (n : ℝ)) :=
              le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ ≤ 16 * ((n : ℝ) ^ 6 * Real.exp (-(2 * c_all) * (n : ℝ))) := by
              have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h46 (by norm_num : (0 : ℝ) ≤ 16)) (Real.exp_pos (-(2 * c_all) * (n : ℝ))).le
              linarith
      have hbound : 16 * (min 1 ε / 256) ^ 2 < 1 / 2 := by
        have hmin_nn : 0 ≤ min 1 ε := le_min zero_le_one hε.le
        have hle1 : min 1 ε / 256 ≤ 1 / 256 := by linarith
        have hsq_le : (min 1 ε / 256) ^ 2 ≤ (1 / 256 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hle1 2
        norm_num at hsq_le; linarith
      linarith
    linarith
  obtain ⟨ω, hmask1, hmask2, hdist_cnt⟩ := hgood_pil
  -- Step 4: Invoke `exists_good_interleaved_code`!
  let N_min := ⌊(ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ)⌋₊
  let K_min := B - (D - d_m * B) - 4 * r - 3 * (maskSize1 ω + maskSize2 ω)
  let τ : SubsetId → ℝ := fun S => match S with
    | .s1 => (n : ℝ) * (R₁ + η)
    | .s2 => (n : ℝ) * (R₂ + η)
    | .s12 => (n : ℝ) * (R₁ + R₂ + η)
  -- Check `K_min` lower bound: `K_min ≥ ((1 - θ_m) / m - 12 ρ) * n - 6 m`!
  have hK_min_ge : ((1 - θ_m) / (m : ℝ) - 12 * ρ) * (n : ℝ) - 6 * (m : ℝ) ≤ (K_min : ℝ) := by
    have hD_sub : ((D - d_m * B : ℕ) : ℝ) ≤ θ_m * (B : ℝ) + (m : ℝ) := by
      have hD_le : (D : ℝ) ≤ α * (n : ℝ) := by rw [hD_eq]; exact Nat.floor_le (by positivity)
      have hn_r : (n : ℝ) = (m : ℝ) * (B : ℝ) + (r : ℝ) := by exact_mod_cast hn_eq
      have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_lt.le
      rw [Nat.cast_sub hwindow]; push_cast
      dsimp only [θ_m]
      have hαr : α * (r : ℝ) ≤ (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hα1.le (Nat.cast_nonneg r)
        linarith
      have hsplit : α * (n : ℝ) - (d_m : ℝ) * (B : ℝ) = (α * (m : ℝ) - (d_m : ℝ)) * (B : ℝ) + α * (r : ℝ) := by
        rw [hn_r]; ring
      linarith
    have hB_ge : (n : ℝ) / (m : ℝ) - 1 ≤ (B : ℝ) := by
      have hn_r : (n : ℝ) = (m : ℝ) * (B : ℝ) + (r : ℝ) := by exact_mod_cast hn_eq
      have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_lt.le
      have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hdiv : (n : ℝ) / (m : ℝ) ≤ (B : ℝ) + 1 := (div_le_iff₀ hm_r).mpr (by
        rw [add_mul, one_mul, mul_comm (B : ℝ)]; linarith)
      linarith
    have hB_le : (B : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      rw [le_div_iff₀ hm_r]
      exact_mod_cast (show B * m ≤ n by rw [mul_comm]; exact Nat.mul_div_le n m)
    -- `K_min = B - (D - d_m B) - 4 r - 3 (maskSize1 + maskSize2)`
    have hsub_ge : (B : ℝ) - ((D - d_m * B : ℕ) : ℝ) - 4 * (r : ℝ) - 3 * ((maskSize1 ω : ℝ) + (maskSize2 ω : ℝ)) ≤ (K_min : ℝ) := by
      have h1 : (K_min : ℝ) ≥ (B : ℝ) - ((D - d_m * B : ℕ) : ℝ) - 4 * (r : ℝ) - 3 * ((maskSize1 ω : ℝ) + (maskSize2 ω : ℝ)) := by
        -- Nat truncated subtraction is always `≥` real subtraction!
        have hnat : ∀ a b : ℕ, (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := fun a b => by
          by_cases h : b ≤ a
          · rw [Nat.cast_sub h]
          · push_neg at h; rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]; linarith [show (a : ℝ) < (b : ℝ) by exact_mod_cast h]
        have s1 := hnat B (D - d_m * B)
        have s2 := hnat (B - (D - d_m * B)) (4 * r)
        have s3 := hnat (B - (D - d_m * B) - 4 * r) (3 * (maskSize1 ω + maskSize2 ω))
        dsimp only [K_min]; push_cast at s1 s2 s3; linarith
      exact h1
    have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr_lt.le
    have h1θ : (1 - θ_m) * (B : ℝ) ≥ (1 - θ_m) * ((n : ℝ) / (m : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hB_ge (by linarith)
    have h1θ_le1 : 1 - θ_m ≤ 1 := by linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdiv_eq : (1 - θ_m) * ((n : ℝ) / (m : ℝ)) = ((1 - θ_m) / (m : ℝ)) * (n : ℝ) := by ring
    linarith [hsub_ge, hD_sub, hmask1, hmask2, h1θ, hdiv_eq]
  have hK_min_pos : 0 < K_min := by
    have hρ_le_θ : 12 * ρ ≤ (1 - θ_m) / (2 * (m : ℝ)) := by
      have h1 : ρ ≤ (1 - θ_m) / (24 * (m : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
      have h12 : 12 * ((1 - θ_m) / (24 * (m : ℝ))) = (1 - θ_m) / (2 * (m : ℝ)) := by ring
      linarith
    have hn_big : 16 * (m : ℝ) ^ 2 / ((1 - θ_m) / 2) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (16 * (m : ℝ) ^ 2 / ((1 - θ_m) / 2)) ≤ n by omega))
    have h1 : 16 * (m : ℝ) ^ 2 ≤ (n : ℝ) * ((1 - θ_m) / 2) := (div_le_iff₀ (by linarith)).mp hn_big
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have h2 : 16 * (m : ℝ) ≤ ((1 - θ_m) / (2 * (m : ℝ))) * (n : ℝ) := by
      have hsq : 16 * (m : ℝ) * (m : ℝ) = 16 * (m : ℝ) ^ 2 := by ring
      have hle : 16 * (m : ℝ) ≤ ((n : ℝ) * ((1 - θ_m) / 2)) / (m : ℝ) := (le_div_iff₀ hm_r).mpr (by linarith)
      have heq : ((n : ℝ) * ((1 - θ_m) / 2)) / (m : ℝ) = ((1 - θ_m) / (2 * (m : ℝ))) * (n : ℝ) := by ring
      linarith
    have h3 : (0 : ℝ) < (K_min : ℝ) := by
      have hhalf : (1 - θ_m) / (m : ℝ) = 2 * ((1 - θ_m) / (2 * (m : ℝ))) := by ring
      have : ((1 - θ_m) / (m : ℝ) - 12 * ρ) * (n : ℝ) ≥ ((1 - θ_m) / (2 * (m : ℝ))) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
      linarith
    exact_mod_cast h3
  -- Check `hmean` for `exists_good_interleaved_code`!
  have hmean : ∀ S : SubsetId, ∀ (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d_m) (he₂ : e₂ ≤ d_m),
      τ S + (n : ℝ) * ζ ≤ (K_min : ℝ) *
        distExpect ((shortBlockEffDMC W hd_m P₁ P₂ e₁ e₂ he₁ he₂).joint (P₁.prod P₂))
          (fun t => colInfoDensity (shortBlockEffDMC W hd_m P₁ P₂ e₁ e₂ he₁ he₂) P₁ P₂ S t.1.1 t.1.2 t.2) := by
    intro S e₁ e₂ he₁ he₂
    rw [shortBlockEffDMC_expect_eq W hd_m P₁ P₂ S he₁ he₂]
    have hmin_le : shortMinJ_S W hd_m P₁ P₂ S ≤ shortJ_S W hd_m P₁ P₂ S e₁ e₂ he₁ he₂ :=
      shortMinJ_S_le W hd_m P₁ P₂ S he₁ he₂
    have hmin_nn : 0 ≤ shortMinJ_S W hd_m P₁ P₂ S := by
      -- Since `F_S > R(S) > 0`, `shortMinJ_S > 0`!
      have hFS_pos : 0 < shortF_S W α hα0 hα1 m hm P₁ P₂ S := by
        cases S with
        | s1 => linarith
        | s2 => linarith
        | s12 => linarith
      unfold shortF_S at hFS_pos
      exact (pos_of_mul_pos_right hFS_pos (div_nonneg (by linarith) (Nat.cast_nonneg m))).le
    have hmin_ub : shortMinJ_S W hd_m P₁ P₂ S ≤ M_Y := by
      have := shortJ_S_le_m_log_cardY W hd_m P₁ P₂ S
      dsimp only [M_Y]; linarith
    have hρ_MY : 12 * ρ * M_Y ≤ ζ / 2 := by
      have h1 : ρ ≤ ζ / (24 * M_Y) := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have h6m_MY : 6 * (m : ℝ) * M_Y ≤ (n : ℝ) * ζ / 2 := by
      have hn_big : 64 * (m : ℝ) * M_Y / ζ ≤ (n : ℝ) := by
        have h0 : 64 * (m : ℝ) * M_Y / ζ ≤ 64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ := by
          have : (0 : ℝ) ≤ 16 / (1 - θ_m) + 16 / κ := by positivity
          linarith
        have h1 : 64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ ≤ (n : ℝ) :=
          le_trans (le_trans (le_max_right X₀ _) (Nat.le_ceil _))
            (by exact_mod_cast (show Nat.ceil (max X₀ (64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ)) ≤ n by omega))
        linarith
      have h1 : 64 * (m : ℝ) * M_Y ≤ (n : ℝ) * ζ := by
        have := (div_le_iff₀ hζ).mp hn_big; linarith
      have hmMY : 0 ≤ (m : ℝ) * M_Y := by positivity
      linarith
    have hgap : rateSum S R₁ R₂ + 4 * ζ ≤ shortF_S W α hα0 hα1 m hm P₁ P₂ S := by
      dsimp only [ζ, rateSum]
      cases S with
      | s1 =>
        have := min_le_left (shortF_S W α hα0 hα1 m hm P₁ P₂ .s1 - R₁)
          (min (shortF_S W α hα0 hα1 m hm P₁ P₂ .s2 - R₂) (shortF_S W α hα0 hα1 m hm P₁ P₂ .s12 - (R₁ + R₂)))
        linarith
      | s2 =>
        have h1 := min_le_right (shortF_S W α hα0 hα1 m hm P₁ P₂ .s1 - R₁)
          (min (shortF_S W α hα0 hα1 m hm P₁ P₂ .s2 - R₂) (shortF_S W α hα0 hα1 m hm P₁ P₂ .s12 - (R₁ + R₂)))
        have h2 := min_le_left (shortF_S W α hα0 hα1 m hm P₁ P₂ .s2 - R₂)
          (shortF_S W α hα0 hα1 m hm P₁ P₂ .s12 - (R₁ + R₂))
        linarith
      | s12 =>
        have h1 := min_le_right (shortF_S W α hα0 hα1 m hm P₁ P₂ .s1 - R₁)
          (min (shortF_S W α hα0 hα1 m hm P₁ P₂ .s2 - R₂) (shortF_S W α hα0 hα1 m hm P₁ P₂ .s12 - (R₁ + R₂)))
        have h2 := min_le_right (shortF_S W α hα0 hα1 m hm P₁ P₂ .s2 - R₂)
          (shortF_S W α hα0 hα1 m hm P₁ P₂ .s12 - (R₁ + R₂))
        linarith
    have hτ_eq : τ S + (n : ℝ) * ζ = (n : ℝ) * (rateSum S R₁ R₂ + 2 * ζ) := by
      dsimp only [τ, η, rateSum]; cases S <;> ring
    rw [hτ_eq]
    have hK_mul : ((1 - θ_m) / (m : ℝ) - 12 * ρ) * (n : ℝ) * shortMinJ_S W hd_m P₁ P₂ S - 6 * (m : ℝ) * shortMinJ_S W hd_m P₁ P₂ S ≤
        (K_min : ℝ) * shortMinJ_S W hd_m P₁ P₂ S := by
      have h1 := mul_le_mul_of_nonneg_right hK_min_ge hmin_nn
      linarith
    have hF_def : ((1 - θ_m) / (m : ℝ)) * shortMinJ_S W hd_m P₁ P₂ S = shortF_S W α hα0 hα1 m hm P₁ P₂ S := rfl
    have hK_min_le_J : (K_min : ℝ) * shortMinJ_S W hd_m P₁ P₂ S ≤ (K_min : ℝ) * shortJ_S W hd_m P₁ P₂ S e₁ e₂ he₁ he₂ :=
      mul_le_mul_of_nonneg_left hmin_le (Nat.cast_nonneg _)
    have h12ρ : 12 * ρ * shortMinJ_S W hd_m P₁ P₂ S ≤ 12 * ρ * M_Y :=
      mul_le_mul_of_nonneg_left hmin_ub (by positivity)
    have h6m : 6 * (m : ℝ) * shortMinJ_S W hd_m P₁ P₂ S ≤ 6 * (m : ℝ) * M_Y :=
      mul_le_mul_of_nonneg_left hmin_ub (by positivity)
    have h12ρn : 12 * ρ * shortMinJ_S W hd_m P₁ P₂ S * (n : ℝ) ≤ (ζ / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans h12ρ hρ_MY) (Nat.cast_nonneg n)
    have hgap_n : (n : ℝ) * (rateSum S R₁ R₂ + 4 * ζ) ≤
        (n : ℝ) * shortF_S W α hα0 hα1 m hm P₁ P₂ S :=
      mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)
    have hsplit : ((1 - θ_m) / (m : ℝ) - 12 * ρ) * (n : ℝ) * shortMinJ_S W hd_m P₁ P₂ S =
        (n : ℝ) * shortF_S W α hα0 hα1 m hm P₁ P₂ S - 12 * ρ * shortMinJ_S W hd_m P₁ P₂ S * (n : ℝ) := by
      rw [← hF_def]; ring
    have hexp1 : (n : ℝ) * (rateSum S R₁ R₂ + 2 * ζ) = (n : ℝ) * (rateSum S R₁ R₂ + 4 * ζ) - 2 * ((n : ℝ) * ζ) := by ring
    have hexp2 : (ζ / 2) * (n : ℝ) = (n : ℝ) * ζ / 2 := by ring
    have hζn : 0 ≤ (n : ℝ) * ζ := by positivity
    linarith
  -- Check `hbudget ≤ ε`!
  have hbudget :
      ((D + 1 : ℝ) ^ 2) * (
        (3 * ((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ) + 3 * ((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ)) +
        ((Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min) +
        3 * Real.exp (-2 * ((n : ℝ) * ζ) ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) +
        (M₁ : ℝ) * (2 : ℝ) ^ (-(τ .s1)) +
        (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s2)) +
        (M₁ : ℝ) * (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s12))) ≤ ε := by
    have hD1 : (D + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hD
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hmin_leε : min 1 ε ≤ ε := min_le_right _ _
    have hM1_ub : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
      dsimp only [M₁]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow (by norm_num) (by positivity)) (Nat.floor_le (by positivity))
    have hM2_ub : (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := by
      dsimp only [M₂]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (Real.one_le_rpow (by norm_num) (by positivity)) (Nat.floor_le (by positivity))
    have hM1_lb : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ (M₁ : ℝ) := by
      have h1 : (2 : ℝ) ^ ((n : ℝ) * R₁) - 1 < (⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
        have hκ1 : κ ≤ R₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hn_κ : 16 / κ ≤ (n : ℝ) := by
          have h0 : 16 / κ ≤ 64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ := by
            have : (0 : ℝ) ≤ 64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) := by positivity
            linarith
          have h1 : 64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ ≤ (n : ℝ) :=
            le_trans (le_trans (le_max_right X₀ _) (Nat.le_ceil _))
              (by exact_mod_cast (show Nat.ceil (max X₀ (64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ)) ≤ n by omega))
          linarith
        have hge1 : 1 ≤ (n : ℝ) * R₁ := by
          have h := (div_le_iff₀ hκ).mp hn_κ
          have hmul := mul_le_mul_of_nonneg_left (show 2 * κ ≤ R₁ by linarith) (Nat.cast_nonneg n)
          linarith
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hge1
      have h3 : (⌊(2 : ℝ) ^ ((n : ℝ) * R₁)⌋₊ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith
    have hM2_lb : (2 : ℝ) ^ ((n : ℝ) * R₂) / 2 ≤ (M₂ : ℝ) := by
      have h1 : (2 : ℝ) ^ ((n : ℝ) * R₂) - 1 < (⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := by
        have hκ2 : κ ≤ R₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hn_κ : 16 / κ ≤ (n : ℝ) := by
          have h0 : 16 / κ ≤ 64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ := by
            have : (0 : ℝ) ≤ 64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) := by positivity
            linarith
          have h1 : 64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ ≤ (n : ℝ) :=
            le_trans (le_trans (le_max_right X₀ _) (Nat.le_ceil _))
              (by exact_mod_cast (show Nat.ceil (max X₀ (64 * (m : ℝ) * M_Y / ζ + 16 / (1 - θ_m) + 16 / κ)) ≤ n by omega))
          linarith
        have hge1 : 1 ≤ (n : ℝ) * R₂ := by
          have h := (div_le_iff₀ hκ).mp hn_κ
          have hmul := mul_le_mul_of_nonneg_left (show 2 * κ ≤ R₂ by linarith) (Nat.cast_nonneg n)
          linarith
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hge1
      have h3 : (⌊(2 : ℝ) ^ ((n : ℝ) * R₂)⌋₊ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith
    -- Bound each of the 6 inner terms by `O(n) * exp(-c_all * n)` (or `O(1) * exp(-c_all * n)`)!
    -- (1) Color collision `≤ 18 * exp(-c_all * n)`
    have hc_col_ge : c_all ≤ c_col := by
      dsimp only [c_all]; have := min_le_right (min (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)) (min c_fa c_col)
      have := min_le_right c_fa c_col; linarith
    have hcoll1 : 3 * ((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ) ≤ 9 * Real.exp (-c_all * (n : ℝ)) := by
      have hdiv : ((M₁ / C : ℕ) : ℝ) ≤ (M₁ : ℝ) / (C : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hC_pos)]; exact_mod_cast Nat.div_mul_le_self M₁ C
      have h1 : ((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ) ≤ 1 / (C : ℝ) + 1 / (M₁ : ℝ) := by
        push_cast; rw [add_div]
        have : ((M₁ / C : ℕ) : ℝ) / (M₁ : ℝ) ≤ 1 / (C : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hM₁_pos) (by exact_mod_cast hC_pos), one_mul]
          exact_mod_cast Nat.div_mul_le_self M₁ C
        linarith
      have hinvC : 1 / (C : ℝ) ≤ Real.exp (-c_col * (n : ℝ)) := by
        rw [one_div]; calc (C : ℝ)⁻¹ ≤ ((2 : ℝ) ^ ((n : ℝ) * κ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hC_lb
          _ = (2 : ℝ) ^ (-((n : ℝ) * κ)) := (Real.rpow_neg (by norm_num) _).symm
          _ = Real.exp (-c_col * (n : ℝ)) := by rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp only [c_col]; ring
      have hinvM1 : 1 / (M₁ : ℝ) ≤ 2 * Real.exp (-c_col * (n : ℝ)) := by
        have hκ1 : κ ≤ R₁ := by have h : κ ≤ R₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _); linarith
        have hpow : (2 : ℝ) ^ ((n : ℝ) * κ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hκ1 (Nat.cast_nonneg n))
        have hM1_ge : (2 : ℝ) ^ ((n : ℝ) * κ) / 2 ≤ (M₁ : ℝ) := by linarith
        rw [one_div]; calc (M₁ : ℝ)⁻¹ ≤ ((2 : ℝ) ^ ((n : ℝ) * κ) / 2)⁻¹ := inv_anti₀ (by positivity) hM1_ge
          _ = 2 * ((2 : ℝ) ^ ((n : ℝ) * κ))⁻¹ := by rw [inv_div]; ring
          _ = 2 * Real.exp (-c_col * (n : ℝ)) := by
              rw [← Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num)]; congr 2; dsimp only [c_col]; ring
      have hexp : Real.exp (-c_col * (n : ℝ)) ≤ Real.exp (-c_all * (n : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
      have : 3 * ((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ) = 3 * (((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ)) := by ring
      linarith
    have hcoll2 : 3 * ((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ) ≤ 9 * Real.exp (-c_all * (n : ℝ)) := by
      have h1 : ((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ) ≤ 1 / (C : ℝ) + 1 / (M₂ : ℝ) := by
        push_cast; rw [add_div]
        have : ((M₂ / C : ℕ) : ℝ) / (M₂ : ℝ) ≤ 1 / (C : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast hM₂_pos) (by exact_mod_cast hC_pos), one_mul]
          exact_mod_cast Nat.div_mul_le_self M₂ C
        linarith
      have hinvC : 1 / (C : ℝ) ≤ Real.exp (-c_col * (n : ℝ)) := by
        rw [one_div]; calc (C : ℝ)⁻¹ ≤ ((2 : ℝ) ^ ((n : ℝ) * κ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hC_lb
          _ = (2 : ℝ) ^ (-((n : ℝ) * κ)) := (Real.rpow_neg (by norm_num) _).symm
          _ = Real.exp (-c_col * (n : ℝ)) := by rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp only [c_col]; ring
      have hinvM2 : 1 / (M₂ : ℝ) ≤ 2 * Real.exp (-c_col * (n : ℝ)) := by
        have hκ2 : κ ≤ R₂ := by have h : κ ≤ R₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _); linarith
        have hpow : (2 : ℝ) ^ ((n : ℝ) * κ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hκ2 (Nat.cast_nonneg n))
        have hM2_ge : (2 : ℝ) ^ ((n : ℝ) * κ) / 2 ≤ (M₂ : ℝ) := by linarith
        rw [one_div]; calc (M₂ : ℝ)⁻¹ ≤ ((2 : ℝ) ^ ((n : ℝ) * κ) / 2)⁻¹ := inv_anti₀ (by positivity) hM2_ge
          _ = 2 * ((2 : ℝ) ^ ((n : ℝ) * κ))⁻¹ := by rw [inv_div]; ring
          _ = 2 * Real.exp (-c_col * (n : ℝ)) := by
              rw [← Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num)]; congr 2; dsimp only [c_col]; ring
      have hexp : Real.exp (-c_col * (n : ℝ)) ≤ Real.exp (-c_all * (n : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
      have : 3 * ((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ) = 3 * (((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ)) := by ring
      linarith
    -- (2) Pilot error `|PilotHyp| * γ^{N_min} ≤ 8 * n^2 * exp(-(2 * c_all) * n)`
    have hpil_le : (Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min ≤ 8 * (n : ℝ) ^ 2 * Real.exp (-(2 * c_all) * (n : ℝ)) := by
      have hcard_hyp : (Fintype.card (PilotHyp D C) : ℝ) ≤ 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (n : ℝ) * κ) := by
        have : Fintype.card (PilotHyp D C) = (D + 1) * (D + 1) * C * C := by
          simp [PilotHyp, Fintype.card_prod, Fintype.card_fin]; ring
        rw [this]; push_cast
        have hC2 : (C : ℝ) * (C : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * (n : ℝ) * κ) := by
          have h1 : (C : ℝ) ^ 2 ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * κ)) ^ 2 := pow_le_pow_left₀ (by positivity) hC_ub 2
          have h2 : ((2 : ℝ) ^ ((n : ℝ) * κ)) ^ 2 = (2 : ℝ) ^ (2 * (n : ℝ) * κ) := by
            rw [sq, ← Real.rpow_add (by norm_num)]; congr 1; ring
          have h3 : (2 * (2 : ℝ) ^ ((n : ℝ) * κ)) ^ 2 = 4 * (2 : ℝ) ^ (2 * (n : ℝ) * κ) := by rw [mul_pow, h2]; ring
          rw [sq] at h1; linarith
        have hDsq : ((D : ℝ) + 1) * ((D : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
          rw [← sq]; exact pow_le_pow_left₀ (by positivity) hD1 2
        calc ((D : ℝ) + 1) * ((D : ℝ) + 1) * (C : ℝ) * (C : ℝ)
            = (((D : ℝ) + 1) * ((D : ℝ) + 1)) * ((C : ℝ) * (C : ℝ)) := by ring
          _ ≤ (n : ℝ) ^ 2 * (4 * (2 : ℝ) ^ (2 * (n : ℝ) * κ)) :=
              mul_le_mul hDsq hC2 (by positivity) (by positivity)
          _ = 4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (n : ℝ) * κ) := by ring
      have hN_ge : (ρ ^ 4 / 162) * (1 - α) * (n : ℝ) - 1 ≤ (N_min : ℝ) := by
        have h1 : (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ) - 1 < (N_min : ℝ) := Nat.sub_one_lt_floor _
        have h2 : (ρ ^ 4 / 162) * (1 - α) * (n : ℝ) ≤ (ρ ^ 4 / 162) * ((n - D : ℕ) : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnd_ge (by positivity)
        linarith
      have hγ_pow : γ ^ N_min ≤ 2 * Real.exp (-c_pil * (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hγ_pos]
        have hlog_neg : Real.log γ < 0 := Real.log_neg hγ_pos hγ_lt
        have h1 : Real.log γ * (N_min : ℝ) ≤ -c_pil * (n : ℝ) + (-Real.log γ) := by
          have hmul := mul_le_mul_of_nonpos_left hN_ge hlog_neg.le
          dsimp only [c_pil]; linarith
        calc Real.exp (Real.log γ * (N_min : ℝ)) ≤ Real.exp (-c_pil * (n : ℝ) + (-Real.log γ)) := Real.exp_le_exp.mpr h1
          _ = Real.exp (-c_pil * (n : ℝ)) * Real.exp (-Real.log γ) := Real.exp_add _ _
          _ = Real.exp (-c_pil * (n : ℝ)) * γ⁻¹ := by rw [Real.exp_neg, Real.exp_log hγ_pos]
          _ ≤ Real.exp (-c_pil * (n : ℝ)) * 2 := by
              have hγ_ge : 1 / 2 ≤ γ := le_max_left _ _
              have hinv : γ⁻¹ ≤ 2 := by
                have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hγ_ge; norm_num at this; exact this
              exact mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
          _ = 2 * Real.exp (-c_pil * (n : ℝ)) := mul_comm _ _
      have h2κ : 2 * κ * Real.log 2 ≤ c_pil / 2 := by
        have h1 : κ ≤ c_pil / (16 * Real.log 2) := le_trans (min_le_right _ _) (min_le_right _ _)
        have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h2 : κ * (16 * Real.log 2) ≤ c_pil := (le_div_iff₀ (mul_pos (by norm_num) hln2)).mp h1
        have h3 : 2 * κ * Real.log 2 = κ * (16 * Real.log 2) / 8 := by ring
        linarith
      have hc_pil_ge : 2 * c_all ≤ c_pil / 2 := by
        dsimp only [c_all]; have := min_le_left (min (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)) (min c_fa c_col)
        have := min_le_left (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)
        have := min_le_right (c_mc2 / 2) (c_pil / 2); linarith
      calc _ ≤ (4 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (n : ℝ) * κ)) * (2 * Real.exp (-c_pil * (n : ℝ))) :=
            mul_le_mul hcard_hyp hγ_pow (pow_nonneg hγ_pos.le _) (by positivity)
        _ = 8 * (n : ℝ) ^ 2 * Real.exp (2 * κ * Real.log 2 * (n : ℝ) + -c_pil * (n : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num), Real.exp_add]; ring_nf
        _ ≤ 8 * (n : ℝ) ^ 2 * Real.exp (-(2 * c_all) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              have := mul_le_mul_of_nonneg_right (show 2 * κ * Real.log 2 - c_pil ≤ -(2 * c_all) by linarith) (Nat.cast_nonneg n)
              linarith)) (by positivity)
    -- (3) Missed hit `≤ 3 * exp(-c_all * n)`
    have hmiss_le : 3 * Real.exp (-2 * ((n : ℝ) * ζ) ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) ≤ 3 * Real.exp (-c_all * (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hBn : (B : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n m
      have h1 : (B : ℝ) * (2 * K_bd) ^ 2 ≤ (n : ℝ) * (2 * K_bd) ^ 2 := mul_le_mul_of_nonneg_right hBn (by positivity)
      have h2 : -2 * ((n : ℝ) * ζ) ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2) ≤ -2 * ((n : ℝ) * ζ) ^ 2 / ((n : ℝ) * (2 * K_bd) ^ 2) := by
        rw [show -2 * ((n : ℝ) * ζ) ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2) = -(2 * ((n : ℝ) * ζ) ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) by ring,
            show -2 * ((n : ℝ) * ζ) ^ 2 / ((n : ℝ) * (2 * K_bd) ^ 2) = -(2 * ((n : ℝ) * ζ) ^ 2 / ((n : ℝ) * (2 * K_bd) ^ 2)) by ring]
        exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) h1)
      have h3 : -2 * ((n : ℝ) * ζ) ^ 2 / ((n : ℝ) * (2 * K_bd) ^ 2) = -c_miss * (n : ℝ) := by
        dsimp only [c_miss]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hK0 : 2 * K_bd ≠ 0 := by positivity
        field_simp
      have hc_miss_ge : c_all ≤ c_miss := by
        dsimp only [c_all]; have := min_le_left (min (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)) (min c_fa c_col)
        have := min_le_right (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)
        have := min_le_right c_mc1 c_miss; linarith
      have h4 : -c_miss * (n : ℝ) ≤ -c_all * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
      linarith
    -- (4-6) False alarms `≤ 3 * exp(-c_all * n)`
    have hc_fa_ge : c_all ≤ c_fa := by
      dsimp only [c_all]; have := min_le_right (min (min (c_mc2 / 2) (c_pil / 2)) (min c_mc1 c_miss)) (min c_fa c_col)
      have := min_le_left c_fa c_col; linarith
    have hfa1 : (M₁ : ℝ) * (2 : ℝ) ^ (-(τ .s1)) ≤ Real.exp (-c_all * (n : ℝ)) := by
      calc (M₁ : ℝ) * (2 : ℝ) ^ (-(τ .s1)) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ (-(τ .s1)) :=
            mul_le_mul_of_nonneg_right hM1_ub (Real.rpow_pos_of_pos (by norm_num) _).le
        _ = (2 : ℝ) ^ (-(n : ℝ) * ζ) := by rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [τ, η]; ring
        _ = Real.exp (-c_fa * (n : ℝ)) := by rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp only [c_fa]; ring
        _ ≤ Real.exp (-c_all * (n : ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    have hfa2 : (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s2)) ≤ Real.exp (-c_all * (n : ℝ)) := by
      calc (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s2)) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) * (2 : ℝ) ^ (-(τ .s2)) :=
            mul_le_mul_of_nonneg_right hM2_ub (Real.rpow_pos_of_pos (by norm_num) _).le
        _ = (2 : ℝ) ^ (-(n : ℝ) * ζ) := by rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [τ, η]; ring
        _ = Real.exp (-c_fa * (n : ℝ)) := by rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp only [c_fa]; ring
        _ ≤ Real.exp (-c_all * (n : ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    have hfa12 : (M₁ : ℝ) * (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s12)) ≤ Real.exp (-c_all * (n : ℝ)) := by
      calc (M₁ : ℝ) * (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s12))
          ≤ ((2 : ℝ) ^ ((n : ℝ) * R₁) * (2 : ℝ) ^ ((n : ℝ) * R₂)) * (2 : ℝ) ^ (-(τ .s12)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hM1_ub hM2_ub (by positivity) (by positivity)) (Real.rpow_pos_of_pos (by norm_num) _).le
        _ = (2 : ℝ) ^ (-(n : ℝ) * ζ) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; dsimp only [τ, η]; ring
        _ = Real.exp (-c_fa * (n : ℝ)) := by rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp only [c_fa]; ring
        _ ≤ Real.exp (-c_all * (n : ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
    -- Combine: `(D + 1)^2 * (24 * exp(-c_all * n) + 8 * n^2 * exp(-2 c_all * n)) ≤ 24 * n^3 * exp(-c_all * n) + 8 * n^6 * exp(-2 c_all * n) ≤ ε`!
    have hsq : (D + 1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hD1 2
    have h23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 (by omega)
    have h46 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by omega)
    have hmin1 : min 1 ε ≤ 1 := min_le_left _ _
    have hmin_pos : 0 < min 1 ε := lt_min zero_lt_one hε
    have hp1 : (D + 1 : ℝ) ^ 2 * (24 * Real.exp (-c_all * (n : ℝ))) ≤ 24 * ((n : ℝ) ^ 3 * Real.exp (-c_all * (n : ℝ))) := by
      have h1 := mul_le_mul_of_nonneg_right (le_trans hsq h23) (Real.exp_pos (-c_all * (n : ℝ))).le
      linarith
    have hp2 : (D + 1 : ℝ) ^ 2 * (8 * (n : ℝ) ^ 2 * Real.exp (-(2 * c_all) * (n : ℝ))) ≤ 8 * ((n : ℝ) ^ 6 * Real.exp (-(2 * c_all) * (n : ℝ))) := by
      have h1 : (D + 1 : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        calc (D + 1 : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = (n : ℝ) ^ 4 := by ring
      have h2 := mul_le_mul_of_nonneg_right (le_trans h1 h46) (Real.exp_pos (-(2 * c_all) * (n : ℝ))).le
      linarith
    have hsq_small : (min 1 ε / 256) ^ 2 ≤ min 1 ε / 256 := by
      have hle1 : min 1 ε / 256 ≤ 1 := by linarith
      calc (min 1 ε / 256) ^ 2 = (min 1 ε / 256) * (min 1 ε / 256) := sq _
        _ ≤ 1 * (min 1 ε / 256) := mul_le_mul_of_nonneg_right hle1 (by positivity)
        _ = min 1 ε / 256 := one_mul _
    have hinner :
        (3 * ((M₁ / C + 1 : ℕ) : ℝ) / (M₁ : ℝ) + 3 * ((M₂ / C + 1 : ℕ) : ℝ) / (M₂ : ℝ)) +
        ((Fintype.card (PilotHyp D C) : ℝ) * γ ^ N_min) +
        3 * Real.exp (-2 * ((n : ℝ) * ζ) ^ 2 / ((B : ℝ) * (2 * K_bd) ^ 2)) +
        (M₁ : ℝ) * (2 : ℝ) ^ (-(τ .s1)) +
        (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s2)) +
        (M₁ : ℝ) * (M₂ : ℝ) * (2 : ℝ) ^ (-(τ .s12)) ≤
        24 * Real.exp (-c_all * (n : ℝ)) + 8 * (n : ℝ) ^ 2 * Real.exp (-(2 * c_all) * (n : ℝ)) := by
      linarith
    have hmul_in := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (D + 1 : ℝ) ^ 2)
    rw [mul_add] at hmul_in
    linarith
  -- Invoke `exists_good_interleaved_code`!
  let x₁₀ : X₁ := a₁
  let x₂₀ : X₂ := b₁
  have hN_min_all : ∀ H H' : PilotHyp D C, H ≠ H' → N_min ≤ distPilotCount hD.le ω H H' := fun H H' hne => by
    exact_mod_cast le_trans (Nat.floor_le (by positivity)) (hdist_cnt H H' hne).le
  have hK_min_all : ∀ D₁ D₂, D₁ ≤ D → D₂ ≤ D → K_min ≤ (retainedCols (d_m := d_m) hn_eq ω D₁ D₂).card :=
    fun D₁ D₂ h1 h2 => retainedCols_card_ge hn_eq hB_pos hD ω h1 h2
  obtain ⟨words₁, words₂, hw⟩ := exists_good_interleaved_code hmc W x₁₀ x₂₀ hm_pos hd_m hn_eq hD hwindow
    hB_pos hC_pos hM₁_pos hM₂_pos P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' hγ_pos.le hγ_lt.le hb1 hb2 ω
    N_min hN_min_all K_min hK_min_pos hK_min_all τ (by positivity) hmean hK_bd_pos hK_bd hbudget
  exact ⟨fun msg => pilotEnc1 a₁ a₁' a₂ ω ⟨msg.val % C, Nat.mod_lt _ hC_pos⟩
           (fun p => interleaveWord (r := r) x₁₀ (words₁ msg) ⟨p.val, by omega⟩),
         fun msg => pilotEnc2 b₁ b₂ b₂' ω ⟨msg.val % C, Nat.mod_lt _ hC_pos⟩
           (fun p => interleaveWord (r := r) x₂₀ (words₂ msg) ⟨p.val, by omega⟩),
         interleavedFullDec W hm_pos hd_m hn_eq hD hwindow hC_pos hM₁_pos hM₂_pos P₁ P₂ a₁ a₁' a₂ b₁ b₂ b₂' ω words₁ words₂ τ,
         hw⟩

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
