import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.WalshMartingale

/-!
# Sequential Maximal Coupling (Lemma 5), Trigonometric Lattice Rigidity (Lemma 6),
  Structural Rigidity (Theorem 2), and Multi-Letter Converse (Theorem 1 upper bound)

Proves:
- Explicit maximal coupling kernel on `Fin 3` and sequential coupled space preserving
  `(U^k, V^k, Y^n, ξ^n)` with `Y'^n ~ ν^n`.
- **Lemma 5 (`lem:coupling`)**: `sequential_coupling`.
- **Lemma 6 (`lem:lattice`)**: `trig_lattice_rigidity`.
- **Theorem 2 (`thm:rigidity`)**: `structural_rigidity`.
- **Theorem 1 converse (`thm:main` upper bound)**: `optimalTransmissionRatio_le_upper`
  and `optimalTransmissionRatio_zero_le`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverMac

namespace InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac

/-! ### 1. Explicit Maximal Coupling Kernel on `Fin 3` -/

/-- Explicit maximal coupling kernel `K_{p, q}(y' | y)` on `Fin 3`. -/
noncomputable def maxCouplingKernel (p q : ProbDist (Fin 3)) (y y' : Fin 3) : ℝ :=
  let m : Fin 3 → ℝ := fun a => min (p.pmf a) (q.pmf a)
  let α : ℝ := ∑ a : Fin 3, m a
  if α = 1 then
    if y' = y then 1 else 0
  else if 0 < p.pmf y then
    (m y / p.pmf y) * (if y' = y then 1 else 0) +
      (1 - m y / p.pmf y) * ((q.pmf y' - m y') / (1 - α))
  else q.pmf y'

lemma sum_min_eq_one_sub_tv (p q : ProbDist (Fin 3)) :
    (∑ a : Fin 3, min (p.pmf a) (q.pmf a)) = 1 - tvDistance p q := by
  unfold tvDistance
  have h1 : ∀ a : Fin 3, min (p.pmf a) (q.pmf a) =
      (p.pmf a + q.pmf a - |p.pmf a - q.pmf a|) / 2 := fun a => by
    rcases le_total (p.pmf a) (q.pmf a) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, p.sum_one, q.sum_one]
  ring

lemma sum_min_le_one (p q : ProbDist (Fin 3)) :
    (∑ a : Fin 3, min (p.pmf a) (q.pmf a)) ≤ 1 := by
  calc ∑ a : Fin 3, min (p.pmf a) (q.pmf a)
      ≤ ∑ a : Fin 3, p.pmf a := Finset.sum_le_sum fun a _ => min_le_left _ _
    _ = 1 := p.sum_one

lemma maxCouplingKernel_nonneg (p q : ProbDist (Fin 3)) (y y' : Fin 3) :
    0 ≤ maxCouplingKernel p q y y' := by
  unfold maxCouplingKernel
  dsimp only
  set α := ∑ a : Fin 3, min (p.pmf a) (q.pmf a)
  by_cases hα : α = 1
  · simp only [hα, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hα, ↓reduceIte]
    have hα_lt : α < 1 := lt_of_le_of_ne (sum_min_le_one p q) hα
    by_cases hp : 0 < p.pmf y
    · simp only [hp, ↓reduceIte]
      have h1 : 0 ≤ min (p.pmf y) (q.pmf y) / p.pmf y :=
        div_nonneg (le_min (p.nonneg y) (q.nonneg y)) (le_of_lt hp)
      have h2 : min (p.pmf y) (q.pmf y) / p.pmf y ≤ 1 :=
        (div_le_one hp).mpr (min_le_left _ _)
      have h3 : 0 ≤ (q.pmf y' - min (p.pmf y') (q.pmf y')) / (1 - α) :=
        div_nonneg (sub_nonneg.mpr (min_le_right _ _)) (by linarith)
      have h4 : 0 ≤ (if y' = y then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      nlinarith
    · simp only [hp, ↓reduceIte]; exact q.nonneg y'

lemma maxCouplingKernel_sum_one (p q : ProbDist (Fin 3)) (y : Fin 3) :
    ∑ y' : Fin 3, maxCouplingKernel p q y y' = 1 := by
  unfold maxCouplingKernel
  dsimp only
  set α := ∑ a : Fin 3, min (p.pmf a) (q.pmf a)
  by_cases hα : α = 1
  · simp [hα]
  · simp only [hα, ↓reduceIte]
    have hα_lt : α < 1 := lt_of_le_of_ne (sum_min_le_one p q) hα
    have h1mα : 1 - α ≠ 0 := by linarith
    by_cases hp : 0 < p.pmf y
    · simp only [hp, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_sub_distrib, q.sum_one]
      have hsum_ite : (∑ y' : Fin 3, if y' = y then (1 : ℝ) else 0) = 1 := by simp
      rw [hsum_ite, div_self h1mα]; ring
    · simp only [hp, ↓reduceIte]; exact q.sum_one

lemma maxCouplingKernel_marginal (p q : ProbDist (Fin 3)) (y' : Fin 3) :
    ∑ y : Fin 3, p.pmf y * maxCouplingKernel p q y y' = q.pmf y' := by
  unfold maxCouplingKernel
  dsimp only
  set α := ∑ a : Fin 3, min (p.pmf a) (q.pmf a)
  by_cases hα : α = 1
  · simp only [hα, ↓reduceIte]
    have htv0 : tvDistance p q = 0 := by linarith [sum_min_eq_one_sub_tv p q]
    unfold tvDistance at htv0
    have hsum0 : ∑ a : Fin 3, |p.pmf a - q.pmf a| = 0 := by linarith
    have hpq : p.pmf y' = q.pmf y' :=
      sub_eq_zero.mp (abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum0 y' (Finset.mem_univ _)))
    rw [Finset.sum_eq_single y']
    · simp [hpq]
    · intro y _ hne; simp [Ne.symm hne]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · simp only [hα, ↓reduceIte]
    have hα_lt : α < 1 := lt_of_le_of_ne (sum_min_le_one p q) hα
    have h1mα : 1 - α ≠ 0 := by linarith
    have hterm : ∀ y : Fin 3,
        p.pmf y * (if 0 < p.pmf y then
          min (p.pmf y) (q.pmf y) / p.pmf y * (if y' = y then 1 else 0) +
          (1 - min (p.pmf y) (q.pmf y) / p.pmf y) * ((q.pmf y' - min (p.pmf y') (q.pmf y')) / (1 - α))
        else q.pmf y') =
        min (p.pmf y) (q.pmf y) * (if y' = y then 1 else 0) +
        (p.pmf y - min (p.pmf y) (q.pmf y)) * ((q.pmf y' - min (p.pmf y') (q.pmf y')) / (1 - α)) := by
      intro y
      by_cases hp : 0 < p.pmf y
      · simp only [hp, ↓reduceIte]
        have hne : p.pmf y ≠ 0 := ne_of_gt hp
        field_simp [hne]
      · have hp0 : p.pmf y = 0 := le_antisymm (le_of_not_gt hp) (p.nonneg y)
        simp [hp0, min_eq_left (q.nonneg y)]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, p.sum_one]
    have h1 : (∑ y : Fin 3, min (p.pmf y) (q.pmf y) * (if y' = y then 1 else 0)) =
        min (p.pmf y') (q.pmf y') := by
      rw [Finset.sum_eq_single y']
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [h1]
    field_simp [h1mα]
    ring

lemma maxCouplingKernel_disagree (p q : ProbDist (Fin 3)) :
    ∑ y : Fin 3, p.pmf y * (1 - maxCouplingKernel p q y y) = tvDistance p q := by
  have h1 : ∑ y : Fin 3, p.pmf y * (1 - maxCouplingKernel p q y y) =
      1 - ∑ y : Fin 3, p.pmf y * maxCouplingKernel p q y y := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, p.sum_one]
  rw [h1]
  have hdiag : ∑ y : Fin 3, p.pmf y * maxCouplingKernel p q y y =
      ∑ y : Fin 3, min (p.pmf y) (q.pmf y) := by
    unfold maxCouplingKernel
    dsimp only
    set α := ∑ a : Fin 3, min (p.pmf a) (q.pmf a)
    by_cases hα : α = 1
    · simp only [hα, ↓reduceIte, mul_one, p.sum_one]
    · simp only [hα, ↓reduceIte]
      have hα_lt : α < 1 := lt_of_le_of_ne (sum_min_le_one p q) hα
      have h1mα : 1 - α ≠ 0 := by linarith
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hp : 0 < p.pmf y
      · simp only [hp, ↓reduceIte, mul_one]
        have hne : p.pmf y ≠ 0 := ne_of_gt hp
        -- Crucial: either `p.pmf y ≤ q.pmf y` (so `1 - m y / p y = 0`) or `q.pmf y ≤ p.pmf y` (so `q y - m y = 0`)!
        rcases le_total (p.pmf y) (q.pmf y) with hle | hle
        · rw [min_eq_left hle, div_self hne]; ring
        · rw [min_eq_right hle, sub_self, zero_div, mul_zero, add_zero]
          field_simp [hne]
      · have hp0 : p.pmf y = 0 := le_antisymm (le_of_not_gt hp) (p.nonneg y)
        simp [hp0, min_eq_left (q.nonneg y)]
  rw [hdiag, sum_min_eq_one_sub_tv]
  ring

/-! ### 2. Sequential Coupled Probability Space & Lemma 5 (`lem:coupling`) -/

/-- Sequentially coupled space `Ω_coup = ((Fin k → Bool × Bool) × (Fin n → Bool)) × (Fin n → Fin 3)`
    coupling `Y^n` to `Y'^n ~ ν^n` via `maxCouplingKernel (P_i(Y^{<i})) ν`. -/
noncomputable def coupledSpace {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool) :
    ProbDist (((Fin k → Bool × Bool) × (Fin n → Bool)) × (Fin n → Fin 3)) where
  pmf := fun p =>
    let P_Yn := (iidDist (dsbs r hr0 hr1) k).map (codeOutputMap enc₁ enc₂)
    let y := codeOutputMap enc₁ enc₂ p.1.1
    (martSpace hr0 hr1 k n).pmf p.1 *
      ∏ i : Fin n, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i y)) nu (y i) (p.2 i)
  nonneg := fun p =>
    mul_nonneg ((martSpace hr0 hr1 k n).nonneg p.1)
      (Finset.prod_nonneg fun i _ => maxCouplingKernel_nonneg _ _ _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ω : (Fin k → Bool × Bool) × (Fin n → Bool),
        (∑ y' : Fin n → Fin 3,
          (martSpace hr0 hr1 k n).pmf ω *
            ∏ i : Fin n, maxCouplingKernel
              (condSlotDist ((iidDist (dsbs r hr0 hr1) k).map (codeOutputMap enc₁ enc₂)) i
                (vecPrefix i (codeOutputMap enc₁ enc₂ ω.1))) nu
              (codeOutputMap enc₁ enc₂ ω.1 i) (y' i)) =
        (martSpace hr0 hr1 k n).pmf ω := by
      intro ω
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      simp [maxCouplingKernel_sum_one]
    simp_rw [hinner]
    exact (martSpace hr0 hr1 k n).sum_one

lemma coupledSpace_fst {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool) :
    (coupledSpace hr0 hr1 enc₁ enc₂).fst = martSpace hr0 hr1 k n := by
  unfold ProbDist.fst coupledSpace
  congr; funext ω; dsimp only
  rw [← Finset.mul_sum]
  have h1 : (∑ y' : Fin n → Fin 3, ∏ i : Fin n,
      maxCouplingKernel (condSlotDist ((iidDist (dsbs r hr0 hr1) k).map (codeOutputMap enc₁ enc₂)) i
        (vecPrefix i (codeOutputMap enc₁ enc₂ ω.1))) nu (codeOutputMap enc₁ enc₂ ω.1 i) (y' i)) = 1 := by
    rw [← Fintype.prod_sum (fun i a =>
      maxCouplingKernel (condSlotDist ((iidDist (dsbs r hr0 hr1) k).map (codeOutputMap enc₁ enc₂)) i
        (vecPrefix i (codeOutputMap enc₁ enc₂ ω.1))) nu (codeOutputMap enc₁ enc₂ ω.1 i) a)]
    exact Finset.prod_eq_one fun i _ => maxCouplingKernel_sum_one _ _ _
  rw [h1, mul_one]; rfl

/-- Helper: for any `P_Yn : ProbDist (Fin n → Fin 3)`, the sequential coupling marginal on `y'` is `ν^n`. -/
lemma sequential_coupling_marginal {n : ℕ} (P_Yn : ProbDist (Fin n → Fin 3)) (y' : Fin n → Fin 3) :
    ∑ y : Fin n → Fin 3, P_Yn.pmf y *
      (∏ i : Fin n, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i y)) nu (y i) (y' i)) =
    ∏ i : Fin n, nu.pmf (y' i) := by
  -- Induction on `m ≤ n`: summing out the last `n - m` coordinates `y_m, ..., y_{n-1}` yields
  -- `(∏_{i ≥ m} ν(y'_i)) * ∑_{h : Fin m → Fin 3} P(Y^{<m} = h) * ∏_{i < m} K_{P_i, ν}(y'_i | h_i)`!
  classical
  let prefMap : ∀ m : ℕ, m ≤ n → (Fin n → Fin 3) → (Fin m → Fin 3) :=
    fun m hm y j => y ⟨j.1, lt_of_lt_of_le j.2 hm⟩
  have hind : ∀ (m : ℕ) (hm : m ≤ n),
      (∑ h : Fin m → Fin 3, (P_Yn.map (prefMap m hm)).pmf h *
        ∏ j : Fin m, maxCouplingKernel
          (condSlotDist P_Yn ⟨j.1, lt_of_lt_of_le j.2 hm⟩ (fun l => h ⟨l.1, lt_trans l.2 j.2⟩))
          nu (h j) (y' ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) =
      ∏ j : Fin m, nu.pmf (y' ⟨j.1, lt_of_lt_of_le j.2 hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have huniq : ∀ h : Fin 0 → Fin 3, h = Fin.elim0 := fun h => funext fun i => i.elim0
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [(P_Yn.map (prefMap 0 hm)).sum_one]
        have h1 : (P_Yn.map (prefMap 0 hm)).pmf Fin.elim0 = 1 := by
          have hs := (P_Yn.map (prefMap 0 hm)).sum_one
          rw [Finset.sum_eq_single Fin.elim0] at hs
          · exact hs
          · intro x _ hx; exact absurd (huniq x) hx
          · intro hc; exact absurd (Finset.mem_univ _) hc
        exact h1
      · intro x _ hx; exact absurd (huniq x) hx
      · intro hc; exact absurd (Finset.mem_univ _) hc
    | succ m ih =>
      intro hm
      let i_last : Fin n := ⟨m, hm⟩
      let e : (Fin (m + 1) → Fin 3) ≃ (Fin m → Fin 3) × Fin 3 :=
        { toFun := fun h => (fun j => h j.castSucc, h (Fin.last m))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun h => by
            ext j; refine Fin.lastCases ?_ ?_ j <;> simp
          right_inv := fun ⟨a, b⟩ => by
            ext j; · simp
            · simp }
      rw [sum_equiv_symm e, Fintype.sum_prod_type]
      have hterm : ∀ h : Fin m → Fin 3,
          (∑ a : Fin 3, (P_Yn.map (prefMap (m + 1) hm)).pmf (e.symm (h, a)) *
            ∏ j : Fin (m + 1), maxCouplingKernel
              (condSlotDist P_Yn ⟨j.1, lt_of_lt_of_le j.2 hm⟩
                (fun l => e.symm (h, a) ⟨l.1, lt_trans l.2 j.2⟩))
              nu (e.symm (h, a) j) (y' ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) =
          ((P_Yn.map (prefMap m (Nat.le_of_succ_le hm))).pmf h *
            ∏ j : Fin m, maxCouplingKernel
              (condSlotDist P_Yn ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩
                (fun l => h ⟨l.1, lt_trans l.2 j.2⟩))
              nu (h j) (y' ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩)) *
          nu.pmf (y' i_last) := by
        intro h
        set pref_prod := ∏ j : Fin m, maxCouplingKernel
          (condSlotDist P_Yn ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩
            (fun l => h ⟨l.1, lt_trans l.2 j.2⟩))
          nu (h j) (y' ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩)
        have hsplit_prod : ∀ a : Fin 3,
            (∏ j : Fin (m + 1), maxCouplingKernel
              (condSlotDist P_Yn ⟨j.1, lt_of_lt_of_le j.2 hm⟩
                (fun l => e.symm (h, a) ⟨l.1, lt_trans l.2 j.2⟩))
              nu (e.symm (h, a) j) (y' ⟨j.1, lt_of_lt_of_le j.2 hm⟩)) =
            pref_prod * maxCouplingKernel (condSlotDist P_Yn i_last h) nu a (y' i_last) := by
          intro a
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            have h1 : e.symm (h, a) j.castSucc = h j := by simp [e]
            rw [h1]
            congr 2
            funext l
            dsimp only [e, Equiv.coe_fn_symm_mk]
            have hidx : (⟨l.1, lt_trans l.2 j.castSucc.2⟩ : Fin (m + 1)) =
                (⟨l.1, lt_trans l.2 j.2⟩ : Fin m).castSucc := rfl
            rw [hidx, Fin.snoc_castSucc]
          · have h1 : e.symm (h, a) (Fin.last m) = a := by simp [e]
            rw [h1]
            congr 2
            funext l
            dsimp only [e, Equiv.coe_fn_symm_mk]
            have hidx : (⟨l.1, lt_trans l.2 (Fin.last m).2⟩ : Fin (m + 1)) = l.castSucc := rfl
            rw [hidx, Fin.snoc_castSucc]
        simp_rw [hsplit_prod]
        -- Note `(P_Yn.map (prefMap (m+1) hm)).pmf (e.symm (h, a)) = (P_Yn.map (vecPrefix i_last)).pmf h * (condSlotDist P_Yn i_last h).pmf a`:
        have hpref_eq : (P_Yn.map (prefMap m (Nat.le_of_succ_le hm))).pmf h =
            (P_Yn.map (vecPrefix i_last)).pmf h := rfl
        have hjoint_eq : ∀ a : Fin 3, (P_Yn.map (prefMap (m + 1) hm)).pmf (e.symm (h, a)) =
            (P_Yn.map (fun y => (vecPrefix i_last y, y i_last))).pmf (h, a) := by
          intro a
          unfold ProbDist.map; dsimp only
          refine Finset.sum_congr rfl fun y _ => ?_
          have hiff : prefMap (m + 1) hm y = e.symm (h, a) ↔ (vecPrefix i_last y, y i_last) = (h, a) := by
            rw [← e.apply_eq_iff_eq_symm_apply]
            have heq : e (prefMap (m + 1) hm y) = (vecPrefix i_last y, y i_last) :=
              Prod.ext (funext fun j => rfl) rfl
            rw [heq]
          by_cases hcond : prefMap (m + 1) hm y = e.symm (h, a)
          · rw [if_pos hcond, if_pos (hiff.mp hcond)]
          · rw [if_neg hcond, if_neg (mt hiff.mpr hcond)]
        by_cases hp : 0 < (P_Yn.map (vecPrefix i_last)).pmf h
        · have hcond_pmf : ∀ a : Fin 3,
              (P_Yn.map (prefMap (m + 1) hm)).pmf (e.symm (h, a)) =
              (P_Yn.map (vecPrefix i_last)).pmf h * (condSlotDist P_Yn i_last h).pmf a := fun a => by
            rw [hjoint_eq a]
            unfold condSlotDist; dsimp only; rw [dif_pos hp]; field_simp [ne_of_gt hp]
          simp_rw [hcond_pmf]
          have hpull : (∑ a : Fin 3, (P_Yn.map (vecPrefix i_last)).pmf h * (condSlotDist P_Yn i_last h).pmf a *
              (pref_prod * maxCouplingKernel (condSlotDist P_Yn i_last h) nu a (y' i_last))) =
              ((P_Yn.map (vecPrefix i_last)).pmf h * pref_prod) *
              ∑ a : Fin 3, (condSlotDist P_Yn i_last h).pmf a *
                maxCouplingKernel (condSlotDist P_Yn i_last h) nu a (y' i_last) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          rw [hpull, maxCouplingKernel_marginal, hpref_eq]
        · have hp0 : (P_Yn.map (vecPrefix i_last)).pmf h = 0 :=
            le_antisymm (le_of_not_gt hp) ((P_Yn.map (vecPrefix i_last)).nonneg h)
          have hja0 : ∀ a : Fin 3, (P_Yn.map (prefMap (m + 1) hm)).pmf (e.symm (h, a)) = 0 := fun a => by
            rw [hjoint_eq a]
            have hle : (P_Yn.map (fun y => (vecPrefix i_last y, y i_last))).pmf (h, a) ≤
                (P_Yn.map (vecPrefix i_last)).pmf h := by
              unfold ProbDist.map; dsimp only
              refine Finset.sum_le_sum fun y _ => ?_
              by_cases h1 : vecPrefix i_last y = h <;> by_cases h2 : y i_last = a <;>
                simp [h1, h2, P_Yn.nonneg y]
            linarith [(P_Yn.map (fun y => (vecPrefix i_last y, y i_last))).nonneg (h, a)]
          simp [hpref_eq, hp0, hja0]
      simp_rw [hterm, ← Finset.sum_mul, ih (Nat.le_of_succ_le hm), Fin.prod_univ_castSucc]
      rfl
  have hfull := hind n le_rfl
  have hmap_id : P_Yn.map (prefMap n le_rfl) = P_Yn := by
    unfold ProbDist.map; congr; funext y
    rw [Finset.sum_eq_single y]
    · simp [prefMap]
    · intro y' _ hne
      have : prefMap n le_rfl y' ≠ y := fun h => hne (funext fun j => congr_fun h j)
      simp [this]
    · intro hc; exact absurd (Finset.mem_univ _) hc
  rw [hmap_id] at hfull
  exact hfull

lemma coupledSpace_snd {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool) :
    (coupledSpace hr0 hr1 enc₁ enc₂).snd = iidDist nu n := by
  unfold ProbDist.snd coupledSpace iidDist
  congr; funext y'; dsimp only
  set P_src := iidDist (dsbs r hr0 hr1) k
  set P_Yn := P_src.map (codeOutputMap enc₁ enc₂)
  set P_xi := iidDist (ProbDist.uniform : ProbDist Bool) n
  rw [Fintype.sum_prod_type]
  have hxi : ∀ uv : Fin k → Bool × Bool,
      (∑ ξ : Fin n → Bool, (martSpace hr0 hr1 k n).pmf (uv, ξ) *
        ∏ i : Fin n, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ uv)))
          nu (codeOutputMap enc₁ enc₂ uv i) (y' i)) =
      P_src.pmf uv *
        ∏ i : Fin n, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ uv)))
          nu (codeOutputMap enc₁ enc₂ uv i) (y' i) := by
    intro uv
    unfold martSpace ProbDist.prod
    dsimp only
    have hpull : ∀ ξ : Fin n → Bool,
        P_src.pmf uv * P_xi.pmf ξ *
          (∏ i : Fin n, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ uv)))
            nu (codeOutputMap enc₁ enc₂ uv i) (y' i)) =
        P_xi.pmf ξ * (P_src.pmf uv *
          ∏ i : Fin n, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ uv)))
            nu (codeOutputMap enc₁ enc₂ uv i) (y' i)) := fun _ => by ring
    change (∑ ξ : Fin n → Bool, P_src.pmf uv * P_xi.pmf ξ *
      ∏ i : Fin n, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ uv)))
        nu (codeOutputMap enc₁ enc₂ uv i) (y' i)) = _
    simp_rw [hpull, ← Finset.sum_mul, P_xi.sum_one, one_mul]
  change (∑ uv : Fin k → Bool × Bool, ∑ ξ : Fin n → Bool, (martSpace hr0 hr1 k n).pmf (uv, ξ) *
    ∏ i : Fin n, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ uv)))
      nu (codeOutputMap enc₁ enc₂ uv i) (y' i)) = _
  simp_rw [hxi]
  change expect P_src (fun uv => ∏ i : Fin n, maxCouplingKernel
    (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ uv)))
    nu (codeOutputMap enc₁ enc₂ uv i) (y' i)) = _
  rw [← expect_map P_src (codeOutputMap enc₁ enc₂)
    (fun y => ∏ i : Fin n, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i y)) nu (y i) (y' i))]
  exact sequential_coupling_marginal P_Yn y'

set_option maxHeartbeats 800000 in
/-- **Lemma 5 (`lem:coupling`)**: Sequential maximal coupling L2 reconstruction bound. -/
theorem sequential_coupling {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 20) {k n : ℕ} (hn : 0 < n)
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool)
    (dec : (Fin n → Fin 3) → (Fin k → Bool) × (Fin k → Bool))
    (hx_lo : x0 r - r ^ 3 ≤ (k : ℝ) / (n : ℝ))
    (heps : 1 / (n : ℝ) + 2 * ((k : ℝ) / (n : ℝ)) *
      jsccError (dsbs r (by linarith) (by linarith)) bac k n enc₁ enc₂ dec ≤ r ^ 3) :
    let P_coup := coupledSpace (by linarith : -1 ≤ r) (by linarith : r ≤ 1) enc₁ enc₂
    let B := B_mat (by linarith : -1 ≤ r) (by linarith : r ≤ 1) enc₁ enc₂
    P_coup.fst = martSpace (by linarith : -1 ≤ r) (by linarith : r ≤ 1) k n ∧
    P_coup.snd = iidDist nu n ∧
    ∑ j : Fin k, expect P_coup (fun p =>
        (Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i)) ^ 2) ≤
      K_e_const * (n : ℝ) * r := by
  classical
  dsimp only
  have hr_m1 : -1 ≤ r := by linarith
  have hr_lt1 : r < 1 := by linarith
  have hr_le1 : r ≤ 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set P_src := iidDist (dsbs r hr_m1 hr_le1) k
  set P_Yn := P_src.map (codeOutputMap enc₁ enc₂)
  set P_Ω := martSpace hr_m1 hr_le1 k n
  set P_coup := coupledSpace hr_m1 hr_le1 enc₁ enc₂
  set B := B_mat hr_m1 hr_le1 enc₁ enc₂
  refine ⟨coupledSpace_fst hr_m1 hr_le1 enc₁ enc₂, coupledSpace_snd hr_m1 hr_le1 enc₁ enc₂, ?_⟩
  have hmart := martingale_orthonormal hr0 hr1 hn enc₁ enc₂ dec hx_lo heps
  obtain ⟨_, _, hBt_contr, hTV_sum, _, hYZ_sum, _, _, ⟨hrecon_eq, hrecon_le⟩⟩ := hmart
  have hsq := paired_fano_squeeze hr0 hr_lt1 hn enc₁ enc₂ dec
  obtain ⟨hx_cap, _, _, _, _, _⟩ := hsq.2.2.2.2 hr1 hx_lo heps
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
    have : (k : ℝ) / (n : ℝ) ≤ 4 / 5 := hx_cap
    rw [div_le_iff₀ hn_pos] at this; linarith
  -- Step 1: `E[‖Y - Y'‖²] ≤ 8 √K_TV n r`:
  have hYY'_slot : ∀ i : Fin n,
      expect P_coup (fun p => (yVal (codeOutputMap enc₁ enc₂ p.1.1 i) - yVal (p.2 i)) ^ 2) ≤
      8 * expect P_Yn (fun y => tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu) := by
    intro i
    -- Pointwise `(yVal a - yVal b)^2 ≤ if a ≠ b then 8 else 0`:
    have hpt : ∀ a b : Fin 3, (yVal a - yVal b) ^ 2 ≤ if a ≠ b then 8 else 0 := by
      intro a b
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      fin_cases a <;> fin_cases b <;> simp [yVal] <;> nlinarith [hsq2]
    refine le_trans (expect_mono P_coup fun p => hpt (codeOutputMap enc₁ enc₂ p.1.1 i) (p.2 i)) ?_
    -- Compute `E_{P_coup}[if Y_i ≠ Y'_i then 8 else 0] = 8 * E_{P_Yn}[1 - K_{P_i, ν}(Y_i | Y_i)]`:
    have hsum_y' : ∀ ω : (Fin k → Bool × Bool) × (Fin n → Bool),
        (∑ y' : Fin n → Fin 3,
          (∏ m : Fin n, maxCouplingKernel (condSlotDist P_Yn m (vecPrefix m (codeOutputMap enc₁ enc₂ ω.1)))
            nu (codeOutputMap enc₁ enc₂ ω.1 m) (y' m)) *
          (if codeOutputMap enc₁ enc₂ ω.1 i ≠ y' i then (8 : ℝ) else 0)) =
        8 * (1 - maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ ω.1)))
          nu (codeOutputMap enc₁ enc₂ ω.1 i) (codeOutputMap enc₁ enc₂ ω.1 i)) := by
      intro ω
      set y := codeOutputMap enc₁ enc₂ ω.1
      have hfactor : ∀ y' : Fin n → Fin 3,
          (∏ m : Fin n, maxCouplingKernel (condSlotDist P_Yn m (vecPrefix m y)) nu (y m) (y' m)) *
            (if y i ≠ y' i then (8 : ℝ) else 0) =
          8 * ∏ m : Fin n, (maxCouplingKernel (condSlotDist P_Yn m (vecPrefix m y)) nu (y m) (y' m) *
            if m = i then (if y i ≠ y' m then 1 else 0) else 1) := by
        intro y'
        rw [Finset.prod_mul_distrib]
        have hite : (∏ m : Fin n, if m = i then (if y i ≠ y' m then (1 : ℝ) else 0) else 1) =
            if y i ≠ y' i then 1 else 0 := by
          rw [Finset.prod_ite_eq']
          simp
        rw [hite]; split_ifs <;> ring
      have hps : (∑ y' : Fin n → Fin 3,
          (∏ m : Fin n, maxCouplingKernel (condSlotDist P_Yn m (vecPrefix m y)) nu (y m) (y' m)) *
            (if y i ≠ y' i then (8 : ℝ) else 0)) =
          8 * ∏ m : Fin n, ∑ a : Fin 3,
            maxCouplingKernel (condSlotDist P_Yn m (vecPrefix m y)) nu (y m) a *
              (if m = i then (if y i ≠ a then 1 else 0) else 1) := by
        simp_rw [hfactor]
        rw [← Finset.mul_sum]
        congr 1
        exact (Fintype.prod_sum (fun m a =>
          maxCouplingKernel (condSlotDist P_Yn m (vecPrefix m y)) nu (y m) a *
            if m = i then (if y i ≠ a then 1 else 0) else 1)).symm
      rw [hps]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp only [↓reduceIte]
        have h1 : (∑ a : Fin 3, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i y)) nu (y i) a *
            (if y i ≠ a then 1 else 0)) =
            (∑ a : Fin 3, maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i y)) nu (y i) a) -
            maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i y)) nu (y i) (y i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (y i))]
          have h2 : ∑ a ∈ Finset.univ.erase (y i),
              maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i y)) nu (y i) a * (if y i ≠ a then 1 else 0) =
              ∑ a ∈ Finset.univ.erase (y i),
              maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i y)) nu (y i) a :=
            Finset.sum_congr rfl fun a ha => by simp [Ne.symm (Finset.ne_of_mem_erase ha)]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_add, h2]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (y i))]; ring
        rw [h1, maxCouplingKernel_sum_one]
      · intro m _ hne
        simp only [hne, ↓reduceIte, mul_one]
        exact maxCouplingKernel_sum_one _ _ _
      · intro hc; exact absurd (Finset.mem_univ _) hc
    unfold expect P_coup coupledSpace
    rw [Fintype.sum_prod_type]
    have hpull : ∀ ω : (Fin k → Bool × Bool) × (Fin n → Bool),
        (∑ y' : Fin n → Fin 3, (martSpace hr_m1 hr_le1 k n).pmf ω *
          (∏ m : Fin n, maxCouplingKernel (condSlotDist P_Yn m (vecPrefix m (codeOutputMap enc₁ enc₂ ω.1)))
            nu (codeOutputMap enc₁ enc₂ ω.1 m) (y' m)) *
          (if codeOutputMap enc₁ enc₂ ω.1 i ≠ y' i then (8 : ℝ) else 0)) =
        P_Ω.pmf ω * (8 * (1 - maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ ω.1)))
          nu (codeOutputMap enc₁ enc₂ ω.1 i) (codeOutputMap enc₁ enc₂ ω.1 i))) := by
      intro ω
      rw [← hsum_y' ω, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => by ring
    dsimp only [P_Yn, P_src] at hpull ⊢
    simp_rw [hpull]
    -- Push forward from `P_Ω` to `P_Yn` and group by `(vecPrefix i y, y i)`:
    have hpush : (∑ ω : (Fin k → Bool × Bool) × (Fin n → Bool),
        P_Ω.pmf ω * (8 * (1 - maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ ω.1)))
          nu (codeOutputMap enc₁ enc₂ ω.1 i) (codeOutputMap enc₁ enc₂ ω.1 i)))) =
        8 * expect P_Yn (fun y => 1 - maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i y)) nu (y i) (y i)) := by
      rw [expect_map]
      unfold expect P_Ω martSpace ProbDist.prod
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun uv _ => ?_
      have h1 : ∀ ξ : Fin n → Bool,
          (iidDist (dsbs r hr_m1 hr_le1) k).pmf uv * (iidDist (ProbDist.uniform : ProbDist Bool) n).pmf ξ *
            (8 * (1 - maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ uv)))
              nu (codeOutputMap enc₁ enc₂ uv i) (codeOutputMap enc₁ enc₂ uv i))) =
          (iidDist (ProbDist.uniform : ProbDist Bool) n).pmf ξ *
            (8 * ((iidDist (dsbs r hr_m1 hr_le1) k).pmf uv * (1 - maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i (codeOutputMap enc₁ enc₂ uv)))
              nu (codeOutputMap enc₁ enc₂ uv i) (codeOutputMap enc₁ enc₂ uv i)))) := fun _ => by ring
      simp_rw [h1, ← Finset.sum_mul, (iidDist (ProbDist.uniform : ProbDist Bool) n).sum_one, one_mul]
      rfl
    rw [hpush]
    -- Now `expect P_Yn (fun y => 1 - K(y i | y i)) = expect P_Yn (fun y => tvDistance (P_i(y^{<i})) nu)`:
    have hdis : expect P_Yn (fun y => 1 - maxCouplingKernel (condSlotDist P_Yn i (vecPrefix i y)) nu (y i) (y i)) =
        expect P_Yn (fun y => tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu) := by
      let P_pref := P_Yn.map (vecPrefix i)
      let P_joint := P_Yn.map (fun y => (vecPrefix i y, y i))
      rw [← expect_map P_Yn (fun y => (vecPrefix i y, y i))
            (fun p => 1 - maxCouplingKernel (condSlotDist P_Yn i p.1) nu p.2 p.2),
          ← expect_map P_Yn (vecPrefix i) (fun h => tvDistance (condSlotDist P_Yn i h) nu)]
      unfold expect
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h _ => ?_
      change (∑ a : Fin 3, P_joint.pmf (h, a) * (1 - maxCouplingKernel (condSlotDist P_Yn i h) nu a a)) =
        P_pref.pmf h * tvDistance (condSlotDist P_Yn i h) nu
      by_cases hp : 0 < P_pref.pmf h
      · have hcond_pmf : ∀ a : Fin 3, P_joint.pmf (h, a) =
            P_pref.pmf h * (condSlotDist P_Yn i h).pmf a := fun a => by
          unfold condSlotDist; dsimp only [P_pref, P_joint] at hp ⊢; rw [dif_pos hp]; field_simp [ne_of_gt hp]
        simp_rw [hcond_pmf]
        have hpull2 : (∑ a : Fin 3, P_pref.pmf h * (condSlotDist P_Yn i h).pmf a *
            (1 - maxCouplingKernel (condSlotDist P_Yn i h) nu a a)) =
            P_pref.pmf h * ∑ a : Fin 3, (condSlotDist P_Yn i h).pmf a *
              (1 - maxCouplingKernel (condSlotDist P_Yn i h) nu a a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hpull2, maxCouplingKernel_disagree]
      · have hp0 : P_pref.pmf h = 0 := le_antisymm (le_of_not_gt hp) (P_pref.nonneg h)
        have hsum_j : ∑ a : Fin 3, P_joint.pmf (h, a) = P_pref.pmf h := by
          unfold P_joint P_pref ProbDist.map; dsimp only
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single (y i)]
          · simp
          · intro a _ hne; simp [Ne.symm hne]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        have hja0 : ∀ a : Fin 3, P_joint.pmf (h, a) = 0 := fun a => by
          have hle : P_joint.pmf (h, a) ≤ P_pref.pmf h := by
            rw [← hsum_j]; exact Finset.single_le_sum (fun x _ => P_joint.nonneg (h, x)) (Finset.mem_univ a)
          linarith [P_joint.nonneg (h, a)]
        simp [hp0, hja0]
    rw [hdis]
    exact le_rfl
  have hYY'_sum : ∑ i : Fin n, expect P_coup (fun p => (yVal (codeOutputMap enc₁ enc₂ p.1.1 i) - yVal (p.2 i)) ^ 2) ≤
      8 * Real.sqrt K_TV_const * (n : ℝ) * r := by
    refine le_trans (Finset.sum_le_sum fun i _ => hYY'_slot i) ?_
    rw [← Finset.mul_sum]
    -- Cauchy-Schwarz: `(∑_i E[TV_i])² ≤ n * ∑_i E[TV_i]² ≤ n * ∑_i E[TV_i²] ≤ n * K_TV * n * r²`:
    have hcs1 : (∑ i : Fin n, expect P_Yn (fun y => tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu)) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, (expect P_Yn (fun y => tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu)) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
        (fun i : Fin n => expect P_Yn (fun y => tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu))
      simpa using h
    have hcs2 : ∑ i : Fin n, (expect P_Yn (fun y => tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu)) ^ 2 ≤
        ∑ i : Fin n, expect P_Yn (fun y => (tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu) ^ 2) :=
      Finset.sum_le_sum fun i _ => expect_sq_ge_sq_expect P_Yn _
    have hsq_le : (∑ i : Fin n, expect P_Yn (fun y => tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu)) ^ 2 ≤
        (Real.sqrt K_TV_const * (n : ℝ) * r) ^ 2 := by
      calc _ ≤ (n : ℝ) * (K_TV_const * (n : ℝ) * r ^ 2) :=
            le_trans hcs1 (mul_le_mul_of_nonneg_left (le_trans hcs2 hTV_sum) (le_of_lt hn_pos))
        _ = (Real.sqrt K_TV_const * (n : ℝ) * r) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt K_TV_pos)]; ring
    have hnn : 0 ≤ Real.sqrt K_TV_const * (n : ℝ) * r := by positivity
    have hle := (abs_le.mp (abs_le_of_sq_le_sq hsq_le hnn)).2
    linarith
  -- Step 2: 4-term triangle inequality `‖√(1+r) R - B^T Y'‖² ≤ 4(‖(√(1+r)-1) R‖² + ‖R - B^T Z‖² + ‖B^T(Z - Y)‖² + ‖B^T(Y - Y')‖²)`:
  have h4term : ∀ p : ((Fin k → Bool × Bool) × (Fin n → Bool)) × (Fin n → Fin 3),
      ∑ j : Fin k, (Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i)) ^ 2 ≤
      4 * ((Real.sqrt (1 + r) - 1) ^ 2 * (∑ j : Fin k, (R_var r j p.1.1) ^ 2) +
           (∑ j : Fin k, (R_var r j p.1.1 - ∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i p.1) ^ 2) +
           (∑ i : Fin n, (Z_var hr_m1 hr_le1 enc₁ enc₂ i p.1 - yVal (codeOutputMap enc₁ enc₂ p.1.1 i)) ^ 2) +
           (∑ i : Fin n, (yVal (codeOutputMap enc₁ enc₂ p.1.1 i) - yVal (p.2 i)) ^ 2)) := by
    intro p
    have hpt : ∀ j : Fin k,
        (Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i)) ^ 2 ≤
        4 * (((Real.sqrt (1 + r) - 1) * R_var r j p.1.1) ^ 2 +
             (R_var r j p.1.1 - ∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i p.1) ^ 2 +
             (∑ i : Fin n, B i j * (Z_var hr_m1 hr_le1 enc₁ enc₂ i p.1 - yVal (codeOutputMap enc₁ enc₂ p.1.1 i))) ^ 2 +
             (∑ i : Fin n, B i j * (yVal (codeOutputMap enc₁ enc₂ p.1.1 i) - yVal (p.2 i))) ^ 2) := by
      intro j
      set a := (Real.sqrt (1 + r) - 1) * R_var r j p.1.1
      set b := R_var r j p.1.1 - ∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i p.1
      set c := ∑ i : Fin n, B i j * (Z_var hr_m1 hr_le1 enc₁ enc₂ i p.1 - yVal (codeOutputMap enc₁ enc₂ p.1.1 i))
      set d := ∑ i : Fin n, B i j * (yVal (codeOutputMap enc₁ enc₂ p.1.1 i) - yVal (p.2 i))
      have hdecomp : Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i) =
          a + b + c + d := by
        dsimp only [a, b, c, d]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        ring
      rw [hdecomp]
      nlinarith only [sq_nonneg (a - b), sq_nonneg (c - d), sq_nonneg ((a + b) - (c + d))]
    refine le_trans (Finset.sum_le_sum fun j _ => hpt j) ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simp only [Finset.sum_add_distrib, mul_pow, ← Finset.mul_sum]
    have h3 := hBt_contr (fun i => Z_var hr_m1 hr_le1 enc₁ enc₂ i p.1 - yVal (codeOutputMap enc₁ enc₂ p.1.1 i))
    have h4 := hBt_contr (fun i => yVal (codeOutputMap enc₁ enc₂ p.1.1 i) - yVal (p.2 i))
    linarith
  -- Take expectation over `P_coup` and swap `∑_j` with `expect`:
  have hswap : ∑ j : Fin k, expect P_coup (fun p =>
      (Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i)) ^ 2) =
      expect P_coup (fun p => ∑ j : Fin k,
        (Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i)) ^ 2) := by
    unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hswap]
  refine le_trans (expect_mono P_coup h4term) ?_
  rw [expect_smul, expect_add, expect_add, expect_add, expect_smul]
  -- Evaluate each of the 4 expectations using `P_coup.fst = P_Ω`:
  have hexp_fst : ∀ g : ((Fin k → Bool × Bool) × (Fin n → Bool)) → ℝ,
      expect P_coup (fun p => g p.1) = expect P_Ω g := fun g => by
    have h1 : expect P_coup (fun p => g p.1) = expect P_coup.fst g := by
      unfold expect ProbDist.fst; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => by rw [Finset.sum_mul]
    rw [h1, coupledSpace_fst]
  have hterm1 : (Real.sqrt (1 + r) - 1) ^ 2 *
      expect P_coup (fun p => ∑ j : Fin k, (R_var r j p.1.1) ^ 2) ≤ (r0_const / 4) * (n : ℝ) * r := by
    rw [hexp_fst (fun ω => ∑ j : Fin k, (R_var r j ω.1) ^ 2)]
    have hR2 : expect P_Ω (fun ω => ∑ j : Fin k, (R_var r j ω.1) ^ 2) = (k : ℝ) := by
      have hsw : expect P_Ω (fun ω => ∑ j : Fin k, (R_var r j ω.1) ^ 2) =
          ∑ j : Fin k, expect P_Ω (fun ω => (R_var r j ω.1) ^ 2) := by
        unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsw]
      have h1 : ∀ j : Fin k, expect P_Ω (fun ω => (R_var r j ω.1) ^ 2) = 1 := fun j => by
        have hP : expect P_Ω (fun ω => (R_var r j ω.1) ^ 2) = expect P_src (fun uv => R_var r j uv * R_var r j uv) := by
          unfold expect P_Ω martSpace ProbDist.prod; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun uv _ => ?_
          have : ∀ ξ : Fin n → Bool, (iidDist (dsbs r hr_m1 hr_le1) k).pmf uv * (iidDist (ProbDist.uniform : ProbDist Bool) n).pmf ξ *
              (R_var r j uv) ^ 2 = (iidDist (ProbDist.uniform : ProbDist Bool) n).pmf ξ *
                ((iidDist (dsbs r hr_m1 hr_le1) k).pmf uv * (R_var r j uv * R_var r j uv)) := fun _ => by ring
          simp_rw [this, ← Finset.sum_mul, (iidDist (ProbDist.uniform : ProbDist Bool) n).sum_one, one_mul]
          rfl
        rw [hP, R_var_orthonormal (by linarith) hr_le1]; simp
      simp [h1]
    rw [hR2]
    have hsqrt_bound : (Real.sqrt (1 + r) - 1) ^ 2 ≤ r ^ 2 / 4 := by
      have h0 : 0 ≤ Real.sqrt (1 + r) - 1 := by
        have : 1 ≤ Real.sqrt (1 + r) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        linarith
      have hle : Real.sqrt (1 + r) - 1 ≤ r / 2 := by
        have : Real.sqrt (1 + r) ≤ 1 + r / 2 := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith
        linarith
      linarith [pow_le_pow_left₀ h0 hle 2, show (r / 2) ^ 2 = r ^ 2 / 4 by ring]
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
      have : (k : ℝ) / (n : ℝ) ≤ 4 / 5 := hx_cap
      rw [div_le_iff₀ hn_pos] at this; linarith
    have hmul : (Real.sqrt (1 + r) - 1) ^ 2 * (k : ℝ) ≤ (r ^ 2 / 4) * (n : ℝ) :=
      mul_le_mul hsqrt_bound hk_le_n (Nat.cast_nonneg k) (by positivity)
    have hr2_le : r ^ 2 ≤ (1 / 20 : ℝ) * r := by nlinarith only [hr0, hr1]
    have hr2n : (r ^ 2 / 4) * (n : ℝ) ≤ ((1 / 20 : ℝ) / 4) * (n : ℝ) * r := by
      have := mul_le_mul_of_nonneg_right hr2_le (le_of_lt hn_pos)
      linarith only [this]
    unfold r0_const
    linarith only [hmul, hr2n]
  have hterm2 : expect P_coup (fun p => ∑ j : Fin k,
      (R_var r j p.1.1 - ∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i p.1) ^ 2) ≤
      K_B_const * (n : ℝ) * r := by
    rw [hexp_fst (fun ω => ∑ j : Fin k,
      (R_var r j ω.1 - ∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2)]
    have hsw : expect P_Ω (fun ω => ∑ j : Fin k,
        (R_var r j ω.1 - ∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2) =
        ∑ j : Fin k, expect P_Ω (fun ω =>
          (R_var r j ω.1 - ∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2) := by
      unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hsw, hrecon_eq]; exact hrecon_le
  have hterm3 : expect P_coup (fun p => ∑ i : Fin n,
      (Z_var hr_m1 hr_le1 enc₁ enc₂ i p.1 - yVal (codeOutputMap enc₁ enc₂ p.1.1 i)) ^ 2) ≤
      44 * K_TV_const * r0_const * (n : ℝ) * r := by
    rw [hexp_fst (fun ω => ∑ i : Fin n,
      (Z_var hr_m1 hr_le1 enc₁ enc₂ i ω - yVal (codeOutputMap enc₁ enc₂ ω.1 i)) ^ 2)]
    have hsw : expect P_Ω (fun ω => ∑ i : Fin n,
        (Z_var hr_m1 hr_le1 enc₁ enc₂ i ω - yVal (codeOutputMap enc₁ enc₂ ω.1 i)) ^ 2) =
        ∑ i : Fin n, expect P_Ω (fun ω =>
          (yVal (codeOutputMap enc₁ enc₂ ω.1 i) - Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2) := by
      unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by ring
    rw [hsw]
    have hr2_le : r ^ 2 ≤ (1 / 20 : ℝ) * r := by nlinarith only [hr0, hr1]
    have hmul : 44 * K_TV_const * (n : ℝ) * r ^ 2 ≤ 44 * K_TV_const * (n : ℝ) * ((1 / 20 : ℝ) * r) :=
      mul_le_mul_of_nonneg_left hr2_le (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt K_TV_pos)) (le_of_lt hn_pos))
    unfold r0_const
    linarith only [hYZ_sum, hmul]
  have hterm4 : expect P_coup (fun p => ∑ i : Fin n,
      (yVal (codeOutputMap enc₁ enc₂ p.1.1 i) - yVal (p.2 i)) ^ 2) ≤
      8 * Real.sqrt K_TV_const * (n : ℝ) * r := by
    have hsw : expect P_coup (fun p => ∑ i : Fin n,
        (yVal (codeOutputMap enc₁ enc₂ p.1.1 i) - yVal (p.2 i)) ^ 2) =
        ∑ i : Fin n, expect P_coup (fun p =>
          (yVal (codeOutputMap enc₁ enc₂ p.1.1 i) - yVal (p.2 i)) ^ 2) := by
      unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hsw]; exact hYY'_sum
  unfold K_e_const
  linarith

/-! ### 3. Trigonometric Lattice Rigidity (Lemma 6, `lem:lattice`) -/

/-- Distance to the nearest integer: `dist(t, ℤ) := |t - round t| ∈ [0, 1/2]`. -/
noncomputable def distInt (t : ℝ) : ℝ := |t - (round t : ℝ)|

lemma distInt_nonneg (t : ℝ) : 0 ≤ distInt t := abs_nonneg _

lemma distInt_le_half (t : ℝ) : distInt t ≤ 1 / 2 := abs_sub_round t

lemma distInt_le_abs (t : ℝ) : distInt t ≤ |t| := by
  unfold distInt
  by_cases ht : 1 / 2 ≤ |t|
  · exact le_trans (abs_sub_round t) ht
  · push_neg at ht
    have hlt1 : |(round t : ℝ)| < 1 := by
      have htri : |(round t : ℝ)| ≤ |(round t : ℝ) - t| + |t| := by
        simpa [sub_add_cancel] using abs_add_le ((round t : ℝ) - t) t
      rw [abs_sub_comm] at htri
      linarith [abs_sub_round t]
    have hz0 : round t = 0 := by
      have h1 : |round t| < 1 := by exact_mod_cast hlt1
      have ⟨ha, hb⟩ := abs_lt.mp h1
      omega
    simp [hz0]

/-- Column lattice distance `D_j = ∑_i dist(B_{ij}, ℤ)²`. -/
noncomputable def colDist {n k : ℕ} (B : Fin n → Fin k → ℝ) (j : Fin k) : ℝ :=
  ∑ i : Fin n, (distInt (B i j)) ^ 2

/-- Elementary trig inequality: `1 - u²/2 ≤ cos u` for all `u : ℝ`. -/
lemma one_sub_sq_div_two_le_cos (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  suffices h : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x by
    by_cases hu : 0 ≤ u
    · exact h u hu
    · have := h (-u) (by linarith); rwa [Real.cos_neg, neg_sq] at this
  intro x hx
  -- `f(t) = cos t - 1 + t²/2`, `f'(t) = t - sin t ≥ 0` on `[0, ∞)` (since `sin t ≤ t`).
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt f (t - Real.sin t) t := fun t => by
    have h1 := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub hp using 1; ring
    convert h1.fun_sub h2 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hderiv t).deriv]
        linarith [Real.sin_le (le_of_lt ht.1)])
  have h0 : f 0 = 0 := by simp [f]
  have hge : 0 ≤ f x := by rw [← h0]; exact hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  dsimp only [f] at hge; linarith

/-- Elementary trig inequality: `2 * dist(t, ℤ) ≤ |sin(π t)|` for all `t : ℝ`. -/
lemma two_mul_distInt_le_abs_sin_pi (t : ℝ) :
    2 * distInt t ≤ |Real.sin (Real.pi * t)| := by
  set z : ℤ := round t
  set u : ℝ := |t - (z : ℝ)|
  have hu0 : 0 ≤ u := abs_nonneg _
  have hu1 : u ≤ 1 / 2 := abs_sub_round t
  -- `|sin(π t)| = |sin(π (t - z))| = sin(π u)`:
  have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * u) := by
    have hshift : Real.pi * t = Real.pi * (t - (z : ℝ)) + (z : ℝ) * Real.pi := by ring
    rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_or_gt 0 (t - (z : ℝ)) with h | h
    · have hu_eq : u = t - (z : ℝ) := abs_of_nonneg h
      rw [← hu_eq, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))]
    · have hu_eq : u = -(t - (z : ℝ)) := abs_of_neg h
      have harg : Real.pi * (t - (z : ℝ)) = -(Real.pi * u) := by rw [hu_eq]; ring
      rw [harg, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos]))]
  rw [hsin_eq]
  -- By Jordan's inequality `2 / π * x ≤ sin x` on `[0, π / 2]`, applied to `x = π * u`:
  have hjordan := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ Real.pi * u) (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have heq : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [hpi]
  rw [heq] at hjordan
  exact hjordan

/-- Product cosine expectation under `ν^n`:
    `E_{Y' ~ ν^n}[cos(√2 π ∑_i c_i Y'_i)] = ∏_i cos²(π c_i)`. -/
lemma expect_cos_nuPow :
    ∀ (n : ℕ) (c : Fin n → ℝ),
      expect (iidDist nu n) (fun y' => Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, c i * yVal (y' i))) =
        ∏ i : Fin n, (Real.cos (Real.pi * c i)) ^ 2 ∧
      expect (iidDist nu n) (fun y' => Real.sin (Real.sqrt 2 * Real.pi * ∑ i : Fin n, c i * yVal (y' i))) = 0
  | 0, c => by
    have huniq : ∀ y' : Fin 0 → Fin 3, y' = Fin.elim0 := fun y' => funext fun i => i.elim0
    constructor
    · unfold expect iidDist
      rw [Finset.sum_eq_single Fin.elim0]
      · simp
      · intro x _ hx; exact absurd (huniq x) hx
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · unfold expect iidDist
      rw [Finset.sum_eq_single Fin.elim0]
      · simp
      · intro x _ hx; exact absurd (huniq x) hx
      · intro hc; exact absurd (Finset.mem_univ _) hc
  | n + 1, c => by
    let c' : Fin n → ℝ := fun i => c i.succ
    obtain ⟨ih_cos, ih_sin⟩ := expect_cos_nuPow n c'
    let e : (Fin (n + 1) → Fin 3) ≃ Fin 3 × (Fin n → Fin 3) :=
      { toFun := fun y' => (y' 0, fun i => y' i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun y' => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, b⟩ => by ext <;> simp }
    have hslot_cos : expect nu (fun a => Real.cos (Real.sqrt 2 * Real.pi * (c 0 * yVal a))) =
        (Real.cos (Real.pi * c 0)) ^ 2 := by
      unfold expect nu yVal
      rw [Fin.sum_univ_three]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have harg1 : Real.sqrt 2 * Real.pi * (c 0 * -Real.sqrt 2) = -(2 * (Real.pi * c 0)) := by
        calc Real.sqrt 2 * Real.pi * (c 0 * -Real.sqrt 2)
            = -(Real.sqrt 2 * Real.sqrt 2) * (Real.pi * c 0) := by ring
          _ = -(2 * (Real.pi * c 0)) := by rw [hsq2]; ring
      have harg2 : Real.sqrt 2 * Real.pi * (c 0 * Real.sqrt 2) = 2 * (Real.pi * c 0) := by
        calc Real.sqrt 2 * Real.pi * (c 0 * Real.sqrt 2)
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.pi * c 0) := by ring
          _ = 2 * (Real.pi * c 0) := by rw [hsq2]
      simp only [mul_zero, Real.cos_zero, harg1, harg2, Real.cos_neg]
      rw [Real.cos_two_mul]
      ring
    have hslot_sin : expect nu (fun a => Real.sin (Real.sqrt 2 * Real.pi * (c 0 * yVal a))) = 0 := by
      unfold expect nu yVal
      rw [Fin.sum_univ_three]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have harg1 : Real.sqrt 2 * Real.pi * (c 0 * -Real.sqrt 2) = -(2 * (Real.pi * c 0)) := by
        calc Real.sqrt 2 * Real.pi * (c 0 * -Real.sqrt 2)
            = -(Real.sqrt 2 * Real.sqrt 2) * (Real.pi * c 0) := by ring
          _ = -(2 * (Real.pi * c 0)) := by rw [hsq2]; ring
      have harg2 : Real.sqrt 2 * Real.pi * (c 0 * Real.sqrt 2) = 2 * (Real.pi * c 0) := by
        calc Real.sqrt 2 * Real.pi * (c 0 * Real.sqrt 2)
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.pi * c 0) := by ring
          _ = 2 * (Real.pi * c 0) := by rw [hsq2]
      simp only [mul_zero, Real.sin_zero, harg1, harg2, Real.sin_neg]
      ring
    constructor
    · unfold expect iidDist
      rw [sum_equiv_symm e, Fintype.sum_prod_type]
      have hterm : ∀ a : Fin 3, ∀ b : Fin n → Fin 3,
          (∏ i : Fin (n + 1), nu.pmf (e.symm (a, b) i)) *
            Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin (n + 1), c i * yVal (e.symm (a, b) i)) =
          nu.pmf a * Real.cos (Real.sqrt 2 * Real.pi * (c 0 * yVal a)) *
            ((∏ i : Fin n, nu.pmf (b i)) * Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, c' i * yVal (b i))) -
          nu.pmf a * Real.sin (Real.sqrt 2 * Real.pi * (c 0 * yVal a)) *
            ((∏ i : Fin n, nu.pmf (b i)) * Real.sin (Real.sqrt 2 * Real.pi * ∑ i : Fin n, c' i * yVal (b i))) := by
        intro a b
        simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
          Fin.cons_succ, mul_add, Real.cos_add]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      change expect nu (fun a => Real.cos (Real.sqrt 2 * Real.pi * (c 0 * yVal a))) *
          expect (iidDist nu n) (fun b => Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, c' i * yVal (b i))) -
          expect nu (fun a => Real.sin (Real.sqrt 2 * Real.pi * (c 0 * yVal a))) *
          expect (iidDist nu n) (fun b => Real.sin (Real.sqrt 2 * Real.pi * ∑ i : Fin n, c' i * yVal (b i))) = _
      rw [hslot_cos, ih_cos, hslot_sin, ih_sin, Fin.prod_univ_succ]
      ring
    · unfold expect iidDist
      rw [sum_equiv_symm e, Fintype.sum_prod_type]
      have hterm : ∀ a : Fin 3, ∀ b : Fin n → Fin 3,
          (∏ i : Fin (n + 1), nu.pmf (e.symm (a, b) i)) *
            Real.sin (Real.sqrt 2 * Real.pi * ∑ i : Fin (n + 1), c i * yVal (e.symm (a, b) i)) =
          nu.pmf a * Real.sin (Real.sqrt 2 * Real.pi * (c 0 * yVal a)) *
            ((∏ i : Fin n, nu.pmf (b i)) * Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, c' i * yVal (b i))) +
          nu.pmf a * Real.cos (Real.sqrt 2 * Real.pi * (c 0 * yVal a)) *
            ((∏ i : Fin n, nu.pmf (b i)) * Real.sin (Real.sqrt 2 * Real.pi * ∑ i : Fin n, c' i * yVal (b i))) := by
        intro a b
        simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
          Fin.cons_succ, mul_add, Real.sin_add]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      change expect nu (fun a => Real.sin (Real.sqrt 2 * Real.pi * (c 0 * yVal a))) *
          expect (iidDist nu n) (fun b => Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, c' i * yVal (b i))) +
          expect nu (fun a => Real.cos (Real.sqrt 2 * Real.pi * (c 0 * yVal a))) *
          expect (iidDist nu n) (fun b => Real.sin (Real.sqrt 2 * Real.pi * ∑ i : Fin n, c' i * yVal (b i))) = 0
      rw [hslot_sin, ih_sin]; ring

/-- Concavity of `u ↦ 1 - exp(-4 u)` on `[0, 1]`: `(1 - e⁻⁴) u ≤ 1 - e⁻⁴ᵘ`. -/
lemma one_sub_exp_neg_four_mul_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - Real.exp (-4)) * u ≤ 1 - Real.exp (-4 * u) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => Real.exp (-4 * x)) := by
    have h1 : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have harg : -4 * (a • x + b • y) = a • (-4 * x) + b • (-4 * y) := by simp [smul_eq_mul]; ring
    dsimp only
    rw [harg]
    exact h1.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have h2 := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - u by linarith) hu0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, Real.exp_zero, zero_add] at h2
  linarith

/-- **Lemma 6 (`lem:lattice`)**: Trigonometric lattice rigidity. -/
theorem trig_lattice_rigidity {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool) (j : Fin k)
    (hcol_le : ∑ i : Fin n, (B_mat (by linarith : -1 ≤ r) hr1 enc₁ enc₂ i j) ^ 2 ≤ 1) :
    let P_coup := coupledSpace (by linarith : -1 ≤ r) hr1 enc₁ enc₂
    let B := B_mat (by linarith : -1 ≤ r) hr1 enc₁ enc₂
    let e_j := expect P_coup (fun p =>
      (Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i)) ^ 2)
    let D_j := colDist B j
    (1 - Real.pi ^ 2 * e_j ≤
      expect P_coup (fun p => Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, B i j * yVal (p.2 i))) ∧
     expect P_coup (fun p => Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, B i j * yVal (p.2 i))) =
      ∏ i : Fin n, (Real.cos (Real.pi * B i j)) ^ 2 ∧
     ∏ i : Fin n, (Real.cos (Real.pi * B i j)) ^ 2 ≤ Real.exp (-4 * D_j)) ∧
    D_j ≤ kappaLat * e_j := by
  dsimp only
  have hr_m1 : -1 ≤ r := by linarith
  set P_coup := coupledSpace hr_m1 hr1 enc₁ enc₂
  set B := B_mat hr_m1 hr1 enc₁ enc₂
  set e_j := expect P_coup (fun p =>
    (Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i)) ^ 2)
  set D_j := colDist B j
  -- 1. Lower bound `1 - π² e_j ≤ E[cos(√2 π c_j^T Y')]`:
  have hlo : 1 - Real.pi ^ 2 * e_j ≤
      expect P_coup (fun p => Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, B i j * yVal (p.2 i))) := by
    have hpt : ∀ p : ((Fin k → Bool × Bool) × (Fin n → Bool)) × (Fin n → Fin 3),
        1 - Real.pi ^ 2 * (Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i)) ^ 2 ≤
        Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, B i j * yVal (p.2 i)) := by
      intro p
      -- `√2 π · √(1+r) R_j = π (U_j + V_j) ∈ 2πℤ`:
      have hlat : ∃ m : ℤ, Real.sqrt 2 * Real.pi * (Real.sqrt (1 + r) * R_var r j p.1.1) = m * (2 * Real.pi) := by
        unfold R_var
        have h1r : 0 < 1 + r := by linarith
        have hden : Real.sqrt (2 * (1 + r)) = Real.sqrt 2 * Real.sqrt (1 + r) :=
          Real.sqrt_mul (by norm_num) (1 + r)
        have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have hne2 : Real.sqrt (1 + r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1r)
        have hsimp : Real.sqrt 2 * Real.pi *
            (Real.sqrt (1 + r) * ((sign (p.1.1 j).1 + sign (p.1.1 j).2) / Real.sqrt (2 * (1 + r)))) =
            Real.pi * (sign (p.1.1 j).1 + sign (p.1.1 j).2) := by
          rw [hden]; field_simp [hne1, hne2]
        rw [hsimp]
        cases (p.1.1 j).1 <;> cases (p.1.1 j).2
        · exact ⟨-1, by simp [sign]; ring⟩
        · exact ⟨0, by simp [sign]⟩
        · exact ⟨0, by simp [sign]⟩
        · exact ⟨1, by simp [sign]; ring⟩
      obtain ⟨m, hm⟩ := hlat
      have hshift : Real.sqrt 2 * Real.pi * ∑ i : Fin n, B i j * yVal (p.2 i) =
          Real.sqrt 2 * Real.pi * (∑ i : Fin n, B i j * yVal (p.2 i) - Real.sqrt (1 + r) * R_var r j p.1.1) +
          m * (2 * Real.pi) := by linarith
      rw [hshift, Real.cos_add_int_mul_two_pi]
      have hcos := one_sub_sq_div_two_le_cos
        (Real.sqrt 2 * Real.pi * (∑ i : Fin n, B i j * yVal (p.2 i) - Real.sqrt (1 + r) * R_var r j p.1.1))
      have hsq : (Real.sqrt 2 * Real.pi * (∑ i : Fin n, B i j * yVal (p.2 i) - Real.sqrt (1 + r) * R_var r j p.1.1)) ^ 2 / 2 =
          Real.pi ^ 2 * (Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      linarith
    have hexp := expect_mono P_coup hpt
    rw [expect_sub, expect_const, expect_smul] at hexp
    exact hexp
  -- 2. Exact identity `E[cos(√2 π c_j^T Y')] = ∏_i cos²(π B_{ij})`:
  have hmid : expect P_coup (fun p => Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, B i j * yVal (p.2 i))) =
      ∏ i : Fin n, (Real.cos (Real.pi * B i j)) ^ 2 := by
    have h1 : expect P_coup (fun p => Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, B i j * yVal (p.2 i))) =
        expect P_coup.snd (fun y' => Real.cos (Real.sqrt 2 * Real.pi * ∑ i : Fin n, B i j * yVal (y' i))) := by
      unfold expect ProbDist.snd
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y' _ => by rw [Finset.sum_mul]
    rw [h1, coupledSpace_snd]
    exact (expect_cos_nuPow n (fun i => B i j)).1
  -- 3. Upper bound `∏_i cos²(π B_{ij}) ≤ exp(-4 D_j)`:
  have hhi : ∏ i : Fin n, (Real.cos (Real.pi * B i j)) ^ 2 ≤ Real.exp (-4 * D_j) := by
    have hterm : ∀ i : Fin n, (Real.cos (Real.pi * B i j)) ^ 2 ≤ Real.exp (-4 * (distInt (B i j)) ^ 2) := by
      intro i
      have hsin := two_mul_distInt_le_abs_sin_pi (B i j)
      have hsin2 : 4 * (distInt (B i j)) ^ 2 ≤ (Real.sin (Real.pi * B i j)) ^ 2 := by
        have h1 : (2 * distInt (B i j)) ^ 2 ≤ |Real.sin (Real.pi * B i j)| ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (distInt_nonneg _)) hsin 2
        rw [sq_abs] at h1; linarith
      have hcos2 : (Real.cos (Real.pi * B i j)) ^ 2 = 1 - (Real.sin (Real.pi * B i j)) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (Real.pi * B i j)]
      rw [hcos2]
      have hexp := Real.add_one_le_exp (-4 * (distInt (B i j)) ^ 2)
      linarith
    calc ∏ i : Fin n, (Real.cos (Real.pi * B i j)) ^ 2
        ≤ ∏ i : Fin n, Real.exp (-4 * (distInt (B i j)) ^ 2) := by
          have hind : ∀ s : Finset (Fin n),
              ∏ i ∈ s, (Real.cos (Real.pi * B i j)) ^ 2 ≤ ∏ i ∈ s, Real.exp (-4 * (distInt (B i j)) ^ 2) := by
            intro s
            refine Finset.induction_on s (by simp) fun a s ha ih => ?_
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun i _ => sq_nonneg _) (le_of_lt (Real.exp_pos _))
          exact hind Finset.univ
      _ = Real.exp (∑ i : Fin n, (-4 * (distInt (B i j)) ^ 2)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-4 * D_j) := by unfold D_j colDist; rw [← Finset.mul_sum]
  -- 4. Concavity inversion `D_j ≤ κ_lat e_j`:
  have hDj_le1 : D_j ≤ 1 := by
    calc D_j = ∑ i : Fin n, (distInt (B i j)) ^ 2 := rfl
      _ ≤ ∑ i : Fin n, (B i j) ^ 2 := Finset.sum_le_sum fun i _ => by
          have := distInt_le_abs (B i j)
          have h1 := pow_le_pow_left₀ (distInt_nonneg _) this 2
          rwa [sq_abs] at h1
      _ ≤ 1 := hcol_le
  have hDj_nn : 0 ≤ D_j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hconc := one_sub_exp_neg_four_mul_ge hDj_nn hDj_le1
  have hinv : D_j ≤ kappaLat * e_j := by
    unfold kappaLat
    rw [div_mul_eq_mul_div, le_div_iff₀ one_sub_exp_neg_four_pos]
    linarith [hlo, hmid, hhi, hconc]
  exact ⟨⟨hlo, hmid, hhi⟩, hinv⟩

/-! ### 4. Theorem 2 (`thm:rigidity`): Structural Rigidity of Near-Optimal Codes -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 2 (`thm:rigidity`)**: Structural rigidity of near-optimal distributed codes. -/
theorem structural_rigidity {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 20) {k n : ℕ} (hn : 0 < n)
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool)
    (dec : (Fin n → Fin 3) → (Fin k → Bool) × (Fin k → Bool))
    (hx_lo : x0 r - r ^ 3 ≤ (k : ℝ) / (n : ℝ))
    (heps : 1 / (n : ℝ) + 2 * ((k : ℝ) / (n : ℝ)) *
      jsccError (dsbs r (by linarith) (by linarith)) bac k n enc₁ enc₂ dec ≤ r ^ 3) :
    let P_src := iidDist (dsbs r (by linarith) (by linarith)) k
    let x : ℝ := (k : ℝ) / (n : ℝ)
    let s : Fin n → ℝ := fun i =>
      expect P_src (fun uv => sign (enc₁ (fun m => (uv m).1) i) * sign (enc₂ (fun m => (uv m).2) i))
    ∃ (S : Finset (Fin k)) (π : Fin k → Fin n) (τ : Fin k → Bool),
      Set.InjOn π (S : Set (Fin k)) ∧
      (k : ℝ) - (S.card : ℝ) ≤ 13000 * (n : ℝ) * r ∧
      (∑ j ∈ S,
        (expect P_src (fun uv => if sign (enc₁ (fun m => (uv m).1) (π j)) ≠ sign (τ j) * sign (uv j).1 then 1 else 0) +
         expect P_src (fun uv => if sign (enc₂ (fun m => (uv m).2) (π j)) ≠ sign (τ j) * sign (uv j).2 then 1 else 0))) ≤
        850 * (n : ℝ) * r ∧
      (∑ i : Fin n, (s i) ^ 2) / (n : ℝ) ≥ x * r ^ 2 - 14400 * r ^ 3 ∧
      x ≤ x0 r + 4200 * r ^ 3 := by
  classical
  dsimp only
  have hr_m1 : -1 ≤ r := by linarith
  have hr_lt1 : r < 1 := by linarith
  have hr_le1 : r ≤ 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set P_src := iidDist (dsbs r hr_m1 hr_le1) k
  set P_coup := coupledSpace hr_m1 hr_le1 enc₁ enc₂
  set x : ℝ := (k : ℝ) / (n : ℝ)
  set s : Fin n → ℝ := fun i =>
    expect P_src (fun uv => sign (enc₁ (fun m => (uv m).1) i) * sign (enc₂ (fun m => (uv m).2) i))
  set B := B_mat hr_m1 hr_le1 enc₁ enc₂
  set M := M_mat hr_m1 hr_le1 enc₁ enc₂
  set d := d_energy hr_m1 hr_le1 enc₁ enc₂
  -- Gather Lemmas 2, 4, 5, 6:
  have hsq := paired_fano_squeeze hr0 hr_lt1 hn enc₁ enc₂ dec
  obtain ⟨hx_cap, hexcess, _, _, hsbar_abs, _⟩ := hsq.2.2.2.2 hr1 hx_lo heps
  have hmart := martingale_orthonormal hr0 hr1 hn enc₁ enc₂ dec hx_lo heps
  obtain ⟨_, hB_contr, hBt_contr, _, hmean_sum, _, hBM_frob, ⟨hd_lo, hd_hi⟩, ⟨_, hB_recon⟩⟩ := hmart
  have hcoup := sequential_coupling hr0 hr1 hn enc₁ enc₂ dec hx_lo heps
  have he_sum := hcoup.2.2
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
    have : (k : ℝ) / (n : ℝ) ≤ 4 / 5 := hx_cap
    rw [div_le_iff₀ hn_pos] at this; linarith
  -- Column norm gaps `g_j = 1 - ∑_i B_{ij}² ≥ 0` and lattice distances `D_j = colDist B j`:
  let g : Fin k → ℝ := fun j => 1 - ∑ i : Fin n, (B i j) ^ 2
  let D : Fin k → ℝ := fun j => colDist B j
  have hcol_le1 : ∀ j : Fin k, ∑ i : Fin n, (B i j) ^ 2 ≤ 1 := fun j => by
    have h := hB_contr (fun j' => if j' = j then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    have h1 : (∑ j' : Fin k, (if j' = j then (1 : ℝ) else 0) ^ 2) = 1 := by
      rw [Finset.sum_eq_single j] <;> simp
    linarith
  have hrow_le1 : ∀ i : Fin n, ∑ j : Fin k, (B i j) ^ 2 ≤ 1 := fun i => by
    have h := hBt_contr (fun i' => if i' = i then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    have h1 : (∑ i' : Fin n, (if i' = i then (1 : ℝ) else 0) ^ 2) = 1 := by
      rw [Finset.sum_eq_single i] <;> simp
    linarith
  have hg_nn : ∀ j : Fin k, 0 ≤ g j := fun j => by dsimp only [g]; linarith [hcol_le1 j]
  have hD_nn : ∀ j : Fin k, 0 ≤ D j := fun j => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg_sum : ∑ j : Fin k, g j ≤ K_B_const * (n : ℝ) * r := by
    have heq : ∑ j : Fin k, g j = (k : ℝ) - ∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2 := by
      unfold g; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_comm]
    rw [heq]; exact hB_recon
  have hD_sum : ∑ j : Fin k, D j ≤ K_D_const * (n : ℝ) * r := by
    have hle : ∑ j : Fin k, D j ≤ kappaLat * ∑ j : Fin k,
        expect P_coup (fun p => (Real.sqrt (1 + r) * R_var r j p.1.1 - ∑ i : Fin n, B i j * yVal (p.2 i)) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (trig_lattice_rigidity hr0 hr_le1 enc₁ enc₂ j (hcol_le1 j)).2
    unfold K_D_const
    have hmul := mul_le_mul_of_nonneg_left he_sum (le_of_lt kappaLat_pos)
    linarith [hle, hmul]
  -- Define good columns `S = {j | g j < 1/4 ∧ D j < 1/16}`:
  let S : Finset (Fin k) := Finset.univ.filter (fun j => g j < 1 / 4 ∧ D j < 1 / 16)
  -- Markov counting bound `k - |S| ≤ 4 ∑ g_j + 16 ∑ D_j ≤ K_bad n r`:
  have hS_bad : (k : ℝ) - (S.card : ℝ) ≤ 4 * (∑ j : Fin k, g j) + 16 * (∑ j : Fin k, D j) := by
    have hcompl : (k : ℝ) - (S.card : ℝ) = ∑ j : Fin k, if j ∉ S then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun j : Fin k => j ∉ S)).card + S.card = k := by
        have hsdiff : Finset.univ.filter (fun j : Fin k => j ∉ S) = Finset.univ \ S := by
          ext j; simp
        rw [hsdiff, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      have : ((Finset.univ.filter (fun j : Fin k => j ∉ S)).card : ℝ) + (S.card : ℝ) = (k : ℝ) := by
        exact_mod_cast hcard
      linarith
    rw [hcompl, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ S
    · simp only [hj, not_true_eq_false, ↓reduceIte]; linarith [hg_nn j, hD_nn j]
    · simp only [hj, not_false_eq_true, ↓reduceIte]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hj
      rcases hj with h | h <;> linarith [hg_nn j, hD_nn j]
  have hS_bad_num : (k : ℝ) - (S.card : ℝ) ≤ 13000 * (n : ℝ) * r := by
    have h1 : 4 * (∑ j : Fin k, g j) + 16 * (∑ j : Fin k, D j) ≤
        (4 * K_B_const + 16 * K_D_const) * (n : ℝ) * r := by linarith [hg_sum, hD_sum]
    have hnr : 0 ≤ (n : ℝ) * r := by positivity
    nlinarith [K_bad_bound]
  -- For each `j ∈ S`, nearest integer vector `z_j i := round (B i j)` has `∑ (z_j i)^2 = 1`:
  have hgood_unit : ∀ j ∈ S, ∃ i₀ : Fin n, round (B i₀ j) ≠ 0 ∧ |round (B i₀ j)| = 1 ∧
      ∀ i : Fin n, i ≠ i₀ → round (B i j) = 0 := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hnorm_c : 3 / 4 < ∑ i : Fin n, (B i j) ^ 2 := by unfold g at hj; linarith
    have hD_lt : ∑ i : Fin n, (B i j - (round (B i j) : ℝ)) ^ 2 < 1 / 16 := by
      have : ∀ i : Fin n, (B i j - (round (B i j) : ℝ)) ^ 2 = (distInt (B i j)) ^ 2 := fun i =>
        (sq_abs _).symm
      simp_rw [this]; exact hj.2
    -- Triangle inequality in `ℝ^n`: `‖c‖ - ‖c - z‖ ≤ ‖z‖ ≤ ‖c‖ + ‖c - z‖` ⇒ `0 < ∑ z_i² < 2` ⇒ `∑ z_i² = 1`:
    set sum_z2 : ℤ := ∑ i : Fin n, (round (B i j)) ^ 2
    have hsum_z2_cast : (sum_z2 : ℝ) = ∑ i : Fin n, ((round (B i j) : ℝ)) ^ 2 := by
      unfold sum_z2; push_cast; rfl
    have hcs : (∑ i : Fin n, (B i j) * (B i j - (round (B i j) : ℝ))) ^ 2 ≤
        (∑ i : Fin n, (B i j) ^ 2) * (∑ i : Fin n, (B i j - (round (B i j) : ℝ)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hcross_lt : |∑ i : Fin n, (B i j) * (B i j - (round (B i j) : ℝ))| < 1 / 4 := by
      have hsq : (∑ i : Fin n, (B i j) * (B i j - (round (B i j) : ℝ))) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        have hnn : 0 ≤ ∑ i : Fin n, (B i j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 : (∑ i : Fin n, (B i j) ^ 2) * (∑ i : Fin n, (B i j - (round (B i j) : ℝ)) ^ 2) < 1 * (1 / 16) := by
          nlinarith [hcol_le1 j]
        linarith
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg (∑ i : Fin n, (B i j) * (B i j - (round (B i j) : ℝ)))]
    have hexpand : (sum_z2 : ℝ) = (∑ i : Fin n, (B i j) ^ 2) -
        2 * (∑ i : Fin n, (B i j) * (B i j - (round (B i j) : ℝ))) +
        (∑ i : Fin n, (B i j - (round (B i j) : ℝ)) ^ 2) := by
      rw [hsum_z2_cast, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hlo_z : (0 : ℝ) < (sum_z2 : ℝ) := by
      have h1 := (abs_lt.mp hcross_lt).2
      have hnn : 0 ≤ ∑ i : Fin n, (B i j - (round (B i j) : ℝ)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hhi_z : (sum_z2 : ℝ) < 2 := by
      have h1 := (abs_lt.mp hcross_lt).1
      linarith [hcol_le1 j]
    have hsum_z2_eq1 : sum_z2 = 1 := by
      have h1 : (0 : ℤ) < sum_z2 := by exact_mod_cast hlo_z
      have h2 : sum_z2 < (2 : ℤ) := by exact_mod_cast hhi_z
      omega
    -- Since `sum_z2 = 1` is a sum of squares of integers, exactly one index `i` has `round (B i j) = ±1`:
    have hex : ∃ i : Fin n, round (B i j) ≠ 0 := by
      by_contra hall; push_neg at hall
      have : sum_z2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀_sq_ge : 1 ≤ (round (B i₀ j)) ^ 2 := by
      have : 1 ≤ |round (B i₀ j)| := Int.one_le_abs hi₀
      nlinarith [sq_abs (round (B i₀ j))]
    have hrest_zero : ∀ i : Fin n, i ≠ i₀ → round (B i j) = 0 := by
      intro i hi
      by_contra hne
      have hi_sq : 1 ≤ (round (B i j)) ^ 2 := by
        have : 1 ≤ |round (B i j)| := Int.one_le_abs hne
        nlinarith [sq_abs (round (B i j))]
      have hsum_ge2 : 2 ≤ sum_z2 := by
        have hpair : (round (B i₀ j)) ^ 2 + (round (B i j)) ^ 2 ≤ sum_z2 := by
          unfold sum_z2
          have hsub : ({i₀, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : Fin n => (round (B m j)) ^ 2)
            hsub (fun m _ _ => sq_nonneg _)
          rwa [Finset.sum_pair hi.symm] at hle
        linarith
      omega
    have hi₀_sq_eq : (round (B i₀ j)) ^ 2 = 1 := by
      have h1 : sum_z2 = (round (B i₀ j)) ^ 2 := by
        unfold sum_z2; rw [Finset.sum_eq_single i₀]
        · intro i _ hne; simp [hrest_zero i hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      omega
    have hi₀_abs : |round (B i₀ j)| = 1 := by nlinarith [sq_abs (round (B i₀ j)), abs_nonneg (round (B i₀ j))]
    exact ⟨i₀, hi₀, hi₀_abs, hrest_zero⟩
  -- Define `π : Fin k → Fin n` and `τ : Fin k → Bool`:
  let π : Fin k → Fin n := fun j =>
    if hj : j ∈ S then (hgood_unit j hj).choose else ⟨0, hn⟩
  let τ : Fin k → Bool := fun j =>
    if hj : j ∈ S then decide (round (B (π j) j) = 1) else true
  have hπ_prop : ∀ j (hj : j ∈ S),
      round (B (π j) j) ≠ 0 ∧ |round (B (π j) j)| = 1 ∧
      (∀ i : Fin n, i ≠ π j → round (B i j) = 0) ∧
      (round (B (π j) j) : ℝ) = sign (τ j) := by
    intro j hj
    have hch := (hgood_unit j hj).choose_spec
    have hπ_eq : π j = (hgood_unit j hj).choose := dif_pos hj
    rw [hπ_eq]
    refine ⟨hch.1, hch.2.1, hch.2.2, ?_⟩
    have hτ_eq : τ j = decide (round (B (π j) j) = 1) := dif_pos hj
    rw [hτ_eq, hπ_eq]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hch.2.1 with h1 | h1
    · rw [h1]; norm_num [sign]
    · rw [h1]; norm_num [sign]
  -- Injectivity of `π` on `S`:
  have hπ_inj : Set.InjOn π (S : Set (Fin k)) := by
    intro j₁ hj₁ j₂ hj₂ hπeq
    by_contra hne
    have hgt : ∀ j ∈ S, (3 / 4 : ℝ) < |B (π j) j| := by
      intro j hj
      have hp := hπ_prop j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hdist : (distInt (B (π j) j)) ^ 2 < 1 / 16 := by
        have hle : (distInt (B (π j) j)) ^ 2 ≤ D j :=
          Finset.single_le_sum (f := fun m : Fin n => (distInt (B m j)) ^ 2)
            (fun m _ => sq_nonneg _) (Finset.mem_univ (π j))
        linarith only [hle, hj.2]
      have hd_lt : |B (π j) j - sign (τ j)| < 1 / 4 := by
        rw [← hp.2.2.2]
        unfold distInt at hdist
        nlinarith only [hdist, abs_nonneg (B (π j) j - (round (B (π j) j) : ℝ))]
      have h1 := abs_sub_abs_le_abs_sub (sign (τ j)) (B (π j) j)
      rw [abs_sign, abs_sub_comm] at h1
      linarith only [h1, hd_lt]
    have h1 := hgt j₁ hj₁
    have h2 := hgt j₂ hj₂
    rw [hπeq] at h1
    have hrow := hrow_le1 (π j₂)
    have hpair : (B (π j₂) j₁) ^ 2 + (B (π j₂) j₂) ^ 2 ≤ ∑ j : Fin k, (B (π j₂) j) ^ 2 := by
      have hsub : ({j₁, j₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin k => (B (π j₂) j) ^ 2)
        hsub (fun _ _ _ => sq_nonneg _)
      rwa [Finset.sum_pair hne] at hle
    nlinarith only [h1, h2, hrow, hpair, sq_abs (B (π j₂) j₁), sq_abs (B (π j₂) j₂)]
  -- For `j ∈ S`, `B_{π(j), j}² ≥ 1 - g_j - D_j` and `1 - τ_j B_{π(j), j} ≤ g_j + D_j`:
  have hBij_sq : ∀ j ∈ S, 1 - g j - D j ≤ (B (π j) j) ^ 2 := by
    intro j hj
    have hp := hπ_prop j hj
    have hoff : ∑ m ∈ Finset.univ.erase (π j), (B m j) ^ 2 ≤ D j := by
      unfold D colDist
      calc ∑ m ∈ Finset.univ.erase (π j), (B m j) ^ 2
          = ∑ m ∈ Finset.univ.erase (π j), (distInt (B m j)) ^ 2 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            unfold distInt
            rw [hp.2.2.1 m (Finset.ne_of_mem_erase hm)]
            simp [sq_abs]
        _ ≤ ∑ m : Fin n, (distInt (B m j)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hsplit : ∑ m : Fin n, (B m j) ^ 2 = (B (π j) j) ^ 2 + ∑ m ∈ Finset.univ.erase (π j), (B m j) ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (π j))).symm
    unfold g; linarith
  -- Part 2: Approximate coordinate copying bound `≤ 850 n r`:
  have hcopy : (∑ j ∈ S,
      (expect P_src (fun uv => if sign (enc₁ (fun m => (uv m).1) (π j)) ≠ sign (τ j) * sign (uv j).1 then 1 else 0) +
       expect P_src (fun uv => if sign (enc₂ (fun m => (uv m).2) (π j)) ≠ sign (τ j) * sign (uv j).2 then 1 else 0))) ≤
      850 * (n : ℝ) * r := by
    have hprob_eq : ∀ j : Fin k,
        expect P_src (fun uv => if sign (enc₁ (fun m => (uv m).1) (π j)) ≠ sign (τ j) * sign (uv j).1 then 1 else 0) +
        expect P_src (fun uv => if sign (enc₂ (fun m => (uv m).2) (π j)) ≠ sign (τ j) * sign (uv j).2 then 1 else 0) =
        1 - sign (τ j) * M (π j) j := by
      intro j
      have h1 : ∀ uv : Fin k → Bool × Bool,
          (if sign (enc₁ (fun m => (uv m).1) (π j)) ≠ sign (τ j) * sign (uv j).1 then (1 : ℝ) else 0) =
          (1 - sign (τ j) * (sign (enc₁ (fun m => (uv m).1) (π j)) * sign (uv j).1)) / 2 := fun uv => by
        cases enc₁ (fun m => (uv m).1) (π j) <;> cases τ j <;> cases (uv j).1 <;> norm_num [sign]
      have h2 : ∀ uv : Fin k → Bool × Bool,
          (if sign (enc₂ (fun m => (uv m).2) (π j)) ≠ sign (τ j) * sign (uv j).2 then (1 : ℝ) else 0) =
          (1 - sign (τ j) * (sign (enc₂ (fun m => (uv m).2) (π j)) * sign (uv j).2)) / 2 := fun uv => by
        cases enc₂ (fun m => (uv m).2) (π j) <;> cases τ j <;> cases (uv j).2 <;> norm_num [sign]
      simp_rw [h1, h2]
      have hdiv : ∀ f : (Fin k → Bool × Bool) → ℝ, expect P_src (fun uv => f uv / 2) = expect P_src f / 2 :=
        fun f => by rw [show (fun uv => f uv / 2) = fun uv => (1 / 2) * f uv from funext fun _ => by ring,
          expect_smul]; ring
      rw [hdiv, hdiv, expect_sub, expect_sub, expect_const, expect_smul, expect_smul]
      unfold M M_mat; ring
    simp_rw [hprob_eq]
    have hsplit : ∀ j ∈ S, 1 - sign (τ j) * M (π j) j ≤ g j + D j + |B (π j) j - M (π j) j| := by
      intro j hj
      have hp := hπ_prop j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hdist : |B (π j) j - sign (τ j)| < 1 / 4 := by
        rw [← hp.2.2.2]
        have hle : (distInt (B (π j) j)) ^ 2 ≤ D j :=
          Finset.single_le_sum (f := fun m : Fin n => (distInt (B m j)) ^ 2)
            (fun m _ => sq_nonneg _) (Finset.mem_univ (π j))
        have hsq : (B (π j) j - (round (B (π j) j) : ℝ)) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          unfold distInt at hle; rw [sq_abs] at hle; linarith only [hle, hj.2]
        rw [← sq_abs] at hsq
        nlinarith only [hsq, abs_nonneg (B (π j) j - (round (B (π j) j) : ℝ))]
      have hpos : 0 < sign (τ j) * B (π j) j := by
        cases hτ : τ j <;> simp [hτ, sign] at hdist ⊢ <;> have ⟨ha, hb⟩ := abs_lt.mp hdist <;> linarith
      have hle1 : sign (τ j) * B (π j) j ≤ 1 := by
        have h1 : (B (π j) j) ^ 2 ≤ 1 := le_trans
          (Finset.single_le_sum (f := fun m : Fin n => (B m j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (π j)))
          (hcol_le1 j)
        have h2 : (sign (τ j) * B (π j) j) ^ 2 = (B (π j) j) ^ 2 := by rw [mul_pow, sign_sq, one_mul]
        nlinarith only [h1, h2, hpos]
      have hstep1 : 1 - sign (τ j) * B (π j) j ≤ 1 - (B (π j) j) ^ 2 := by
        have : (B (π j) j) ^ 2 = (sign (τ j) * B (π j) j) ^ 2 := by rw [mul_pow, sign_sq, one_mul]
        nlinarith only [this, hpos, hle1]
      have hstep2 : sign (τ j) * (B (π j) j - M (π j) j) ≤ |B (π j) j - M (π j) j| := by
        calc sign (τ j) * (B (π j) j - M (π j) j)
            ≤ |sign (τ j) * (B (π j) j - M (π j) j)| := le_abs_self _
          _ = |B (π j) j - M (π j) j| := by rw [abs_mul, abs_sign, one_mul]
      linarith [hBij_sq j (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj)]
    refine le_trans (Finset.sum_le_sum hsplit) ?_
    simp only [Finset.sum_add_distrib]
    have hgS : ∑ j ∈ S, g j ≤ ∑ j : Fin k, g j :=
      Finset.sum_le_univ_sum_of_nonneg hg_nn
    have hDS : ∑ j ∈ S, D j ≤ ∑ j : Fin k, D j :=
      Finset.sum_le_univ_sum_of_nonneg hD_nn
    have hBM_S : ∑ j ∈ S, |B (π j) j - M (π j) j| ≤ K_BM_const * (n : ℝ) * r := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => |B (π j) j - M (π j) j|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hsub : ∑ j ∈ S, (B (π j) j - M (π j) j) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin k, (B i j - M i j) ^ 2 := by
        have h1 : ∀ j ∈ S, (B (π j) j - M (π j) j) ^ 2 ≤ ∑ i : Fin n, (B i j - M i j) ^ 2 := fun j _ =>
          Finset.single_le_sum (f := fun i : Fin n => (B i j - M i j) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ (π j))
        calc ∑ j ∈ S, (B (π j) j - M (π j) j) ^ 2
            ≤ ∑ j ∈ S, ∑ i : Fin n, (B i j - M i j) ^ 2 := Finset.sum_le_sum h1
          _ ≤ ∑ j : Fin k, ∑ i : Fin n, (B i j - M i j) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun j => Finset.sum_nonneg fun i _ => sq_nonneg _)
          _ = ∑ i : Fin n, ∑ j : Fin k, (B i j - M i j) ^ 2 := Finset.sum_comm
      have hScard : (S.card : ℝ) ≤ (n : ℝ) := by
        have : S.card ≤ k := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        have : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      have hsq_le : (∑ j ∈ S, |B (π j) j - M (π j) j|) ^ 2 ≤ (K_BM_const * (n : ℝ) * r) ^ 2 := by
        calc _ ≤ (n : ℝ) * (K_BM_const ^ 2 * (n : ℝ) * r ^ 2) :=
              le_trans hcs (mul_le_mul hScard (le_trans hsub hBM_frob)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hn_pos))
          _ = (K_BM_const * (n : ℝ) * r) ^ 2 := by ring
      have hKBM_nn : 0 ≤ K_BM_const := Real.sqrt_nonneg _
      exact (abs_le.mp (abs_le_of_sq_le_sq hsq_le (by positivity))).2
    have hnr : 0 ≤ (n : ℝ) * r := by positivity
    nlinarith [K_err_bound, hg_sum, hD_sum]
  -- Part 3: Fourth-power bound `∑ d_i² ≥ k - K_{d²} n r`:
  have hd2_lo : (k : ℝ) - K_d2_const * (n : ℝ) * r ≤ ∑ i : Fin n, (d i) ^ 2 := by
    have hB4 : (k : ℝ) - (6 * K_B_const + 18 * K_D_const) * (n : ℝ) * r ≤
        ∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 4 := by
      have hS4 : ∑ j ∈ S, (1 - 2 * g j - 2 * D j) ≤ ∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 4 := by
        have h1 : ∀ j ∈ S, 1 - 2 * g j - 2 * D j ≤ (B (π j) j) ^ 4 := by
          intro j hj
          have hsq := hBij_sq j hj
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hpos : 0 ≤ 1 - g j - D j := by linarith
          have hpow : (1 - g j - D j) ^ 2 ≤ ((B (π j) j) ^ 2) ^ 2 := pow_le_pow_left₀ hpos hsq 2
          nlinarith [sq_nonneg (g j + D j)]
        calc ∑ j ∈ S, (1 - 2 * g j - 2 * D j)
            ≤ ∑ j ∈ S, (B (π j) j) ^ 4 := Finset.sum_le_sum h1
          _ ≤ ∑ j ∈ S, ∑ i : Fin n, (B i j) ^ 4 := Finset.sum_le_sum fun j _ =>
              Finset.single_le_sum (f := fun i : Fin n => (B i j) ^ 4) (fun i _ => by positivity) (Finset.mem_univ (π j))
          _ ≤ ∑ j : Fin k, ∑ i : Fin n, (B i j) ^ 4 :=
              Finset.sum_le_univ_sum_of_nonneg (fun j => Finset.sum_nonneg fun i _ => by positivity)
          _ = ∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 4 := Finset.sum_comm
      have hS_sum : ∑ j ∈ S, (1 - 2 * g j - 2 * D j) =
          (S.card : ℝ) - 2 * (∑ j ∈ S, g j) - 2 * (∑ j ∈ S, D j) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      have hgS : ∑ j ∈ S, g j ≤ ∑ j : Fin k, g j := Finset.sum_le_univ_sum_of_nonneg hg_nn
      have hDS : ∑ j ∈ S, D j ≤ ∑ j : Fin k, D j := Finset.sum_le_univ_sum_of_nonneg hD_nn
      linarith [hS4, hS_sum, hS_bad, hg_sum, hD_sum]
    have h4diff : |(∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 4) - (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 4)| ≤
        4 * K_BM_const * (n : ℝ) * r := by
      have hpt : ∀ i j, |(B i j) ^ 4 - (M i j) ^ 4| ≤ 2 * |B i j - M i j| * |B i j + M i j| := by
        intro i j
        have hB1 : (B i j) ^ 2 ≤ 1 := le_trans
          (Finset.single_le_sum (f := fun m : Fin n => (B m j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (hcol_le1 j)
        have hM1 : (M i j) ^ 2 ≤ 1 := le_trans
          (Finset.single_le_sum (f := fun m : Fin k => (M i m) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
          (walsh_corr_bound (le_of_lt hr0) hr_le1 enc₁ enc₂ i).1
        have hfac : (B i j) ^ 4 - (M i j) ^ 4 = (B i j - M i j) * (B i j + M i j) * ((B i j) ^ 2 + (M i j) ^ 2) := by ring
        rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B i j) ^ 2 + (M i j) ^ 2)]
        have hnn : 0 ≤ |B i j - M i j| * |B i j + M i j| := by positivity
        nlinarith
      have hsum_le : |(∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 4) - (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 4)| ≤
          2 * ∑ p : Fin n × Fin k, |B p.1 p.2 - M p.1 p.2| * |B p.1 p.2 + M p.1 p.2| := by
        have hsub : (∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 4) - (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 4) =
            ∑ p : Fin n × Fin k, ((B p.1 p.2) ^ 4 - (M p.1 p.2) ^ 4) := by
          rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_sub_distrib]
        rw [hsub, Finset.mul_sum]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
        linarith [hpt p.1 p.2]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin n × Fin k => |B p.1 p.2 - M p.1 p.2|)
        (fun p : Fin n × Fin k => |B p.1 p.2 + M p.1 p.2|)
      simp only [sq_abs] at hcs
      have hBpM : ∑ p : Fin n × Fin k, (B p.1 p.2 + M p.1 p.2) ^ 2 ≤ 4 * (n : ℝ) := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ i j, (B i j + M i j) ^ 2 ≤ 2 * (B i j) ^ 2 + 2 * (M i j) ^ 2 := fun i j => by
          nlinarith [sq_nonneg (B i j - M i j)]
        have hB_f : ∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2 ≤ (k : ℝ) := by
          rw [Finset.sum_comm]; calc _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => hcol_le1 j
            _ = (k : ℝ) := by simp
        have hM_f : ∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2 ≤ (n : ℝ) := by
          calc ∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2 = ∑ i : Fin n, d i := rfl
            _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
                (walsh_corr_bound (le_of_lt hr0) hr_le1 enc₁ enc₂ i).1
            _ = (n : ℝ) := by simp
        calc ∑ i : Fin n, ∑ j : Fin k, (B i j + M i j) ^ 2
            ≤ ∑ i : Fin n, ∑ j : Fin k, (2 * (B i j) ^ 2 + 2 * (M i j) ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
          _ = 2 * (∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2) + 2 * (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ 4 * (n : ℝ) := by linarith
      have hsq_le : (∑ p : Fin n × Fin k, |B p.1 p.2 - M p.1 p.2| * |B p.1 p.2 + M p.1 p.2|) ^ 2 ≤
          (2 * K_BM_const * (n : ℝ) * r) ^ 2 := by
        have hBM_frob_p : ∑ p : Fin n × Fin k, (B p.1 p.2 - M p.1 p.2) ^ 2 ≤
            K_BM_const ^ 2 * (n : ℝ) * r ^ 2 := by
          rw [Fintype.sum_prod_type]; exact hBM_frob
        calc _ ≤ (K_BM_const ^ 2 * (n : ℝ) * r ^ 2) * (4 * (n : ℝ)) :=
              le_trans hcs (mul_le_mul hBM_frob_p hBpM
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
          _ = (2 * K_BM_const * (n : ℝ) * r) ^ 2 := by ring
      have hKBM_nn : 0 ≤ K_BM_const := Real.sqrt_nonneg _
      have hle := (abs_le.mp (abs_le_of_sq_le_sq hsq_le (by positivity))).2
      linarith
    have hd2_ge_M4 : ∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 4 ≤ ∑ i : Fin n, (d i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold d d_energy
      have hnn : ∀ j : Fin k, 0 ≤ (M i j) ^ 2 := fun j => sq_nonneg _
      -- `∑ (a_j)^2 ≤ (∑ a_j)^2` for `a_j ≥ 0`:
      have hsq : ∀ j : Fin k, (M i j) ^ 4 = ((M i j) ^ 2) ^ 2 := fun j => by ring
      simp_rw [hsq]
      rw [sq, Finset.sum_mul_sum]
      calc ∑ j : Fin k, ((M i j) ^ 2) ^ 2
          = ∑ j : Fin k, (M i j) ^ 2 * (M i j) ^ 2 := Finset.sum_congr rfl fun j _ => sq _
        _ ≤ ∑ j : Fin k, ∑ j' : Fin k, (M i j) ^ 2 * (M i j') ^ 2 :=
            Finset.sum_le_sum fun j _ =>
              Finset.single_le_sum (fun j' _ => mul_nonneg (hnn j) (hnn j')) (Finset.mem_univ j)
    unfold K_d2_const
    linarith [(abs_le.mp h4diff).2]
  -- Closing the quadratic cancellation:
  have hs2_final : (∑ i : Fin n, (s i) ^ 2) / (n : ℝ) ≥ x * r ^ 2 - (K_d2_const + 2 * K_abs_const) * r ^ 3 := by
    -- `∑ (s_i - r d_i)_+ ≤ (4 K_TV + 1) n r²`:
    have hpos_sum : ∑ i : Fin n, max (s i - r * d i) 0 ≤ (4 * K_TV_const + 1) * (n : ℝ) * r ^ 2 := by
      have h1 : ∀ i : Fin n, max (s i - r * d i) 0 ≤
          (expect P_src (fun uv => yVal (codeOutputMap enc₁ enc₂ uv i))) ^ 2 / 2 + r ^ 2 := fun i => by
        refine max_le ?_ (by positivity)
        have hw := (walsh_corr_bound (le_of_lt hr0) hr_le1 enc₁ enc₂ i).2.2
        linarith
      refine le_trans (Finset.sum_le_sum fun i _ => h1 i) ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      linarith [hmean_sum]
    -- `∑ |s_i - r d_i| = 2 ∑ (s_i - r d_i)_+ - (∑ s_i - r ∑ d_i) ≤ K_abs n r²`:
    have habs_sum : ∑ i : Fin n, |s i - r * d i| ≤ K_abs_const * (n : ℝ) * r ^ 2 := by
      have hid : ∀ u : ℝ, |u| = 2 * max u 0 - u := fun u => by
        rcases le_total 0 u with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_nonpos h, max_eq_right h]; ring
      simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsbar_lo : (k : ℝ) * r - K_s_const * (n : ℝ) * r ^ 2 ≤ ∑ i : Fin n, s i := by
        have h1 := (abs_le.mp hsbar_abs).1
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
        have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp [hne] at hmul
        linarith
      unfold K_abs_const
      nlinarith [hpos_sum, hd_hi]
    -- `s_i² ≥ r² d_i² - 2 r |s_i - r d_i|` (since `0 ≤ d_i ≤ 1`):
    have hsi_sq : ∀ i : Fin n, (s i) ^ 2 ≥ r ^ 2 * (d i) ^ 2 - 2 * r * |s i - r * d i| := by
      intro i
      have hd0 : 0 ≤ d i := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hd1 : d i ≤ 1 := (walsh_corr_bound (le_of_lt hr0) hr_le1 enc₁ enc₂ i).1
      have h1 : (s i) ^ 2 = (r * d i) ^ 2 + 2 * (r * d i) * (s i - r * d i) + (s i - r * d i) ^ 2 := by ring
      have h2 : -(r * d i * |s i - r * d i|) ≤ r * d i * (s i - r * d i) := by
        have : -|s i - r * d i| ≤ s i - r * d i := neg_abs_le _
        nlinarith [mul_nonneg (le_of_lt hr0) hd0]
      have h3 : r * d i * |s i - r * d i| ≤ r * |s i - r * d i| := by
        have hrd : r * d i ≤ r := by nlinarith only [hr0, hd1]
        exact mul_le_mul_of_nonneg_right hrd (abs_nonneg _)
      nlinarith [sq_nonneg (s i - r * d i)]
    have hsum_s2 : ∑ i : Fin n, (s i) ^ 2 ≥
        r ^ 2 * (∑ i : Fin n, (d i) ^ 2) - 2 * r * (∑ i : Fin n, |s i - r * d i|) := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hsi_sq i
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
      linarith
    have hbound_n : (∑ i : Fin n, (s i) ^ 2) ≥ (k : ℝ) * r ^ 2 - (K_d2_const + 2 * K_abs_const) * (n : ℝ) * r ^ 3 := by
      nlinarith [hsum_s2, hd2_lo, habs_sum, sq_nonneg r]
    unfold x
    rw [ge_iff_le, le_div_iff₀ hn_pos]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hne]
    linarith
  have hs2_num : (∑ i : Fin n, (s i) ^ 2) / (n : ℝ) ≥ x * r ^ 2 - 14400 * r ^ 3 := by
    have hr3 : 0 ≤ r ^ 3 := by positivity
    nlinarith [K_s2_final_bound]
  have hx_final : x ≤ x0 r + 4200 * r ^ 3 := by
    have h1 : (x - x0 r) * (2 - r / 2) ≤ (A_mix * (K_d2_const + 2 * K_abs_const) + 1 + xCap_const / 10) * r ^ 3 := by
      have hA_pos : 0 < A_mix := A_mix_pos
      have hr3 : 0 ≤ r ^ 3 := by positivity
      have hexcess' : (x - x0 r) * (2 - r / 2) + A_mix * ((∑ i : Fin n, (s i) ^ 2) / (n : ℝ)) ≤
          A_mix * x * r ^ 2 + (1 + x / 10) * r ^ 3 := hexcess
      have hs2_mul : A_mix * (x * r ^ 2 - (K_d2_const + 2 * K_abs_const) * r ^ 3) ≤
          A_mix * ((∑ i : Fin n, (s i) ^ 2) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hs2_final (le_of_lt hA_pos)
      have hx_mul : (1 + x / 10) * r ^ 3 ≤ (1 + xCap_const / 10) * r ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith only [hx_cap]) hr3
      linarith only [hexcess', hs2_mul, hx_mul]
    have h2mr : 2 - r0_const / 2 ≤ 2 - r / 2 := by unfold r0_const; linarith only [hr1]
    have h2mr_pos : 0 < 2 - r0_const / 2 := by unfold r0_const; norm_num
    by_cases hsign : 0 ≤ x - x0 r
    · have h2 : (x - x0 r) * (2 - r0_const / 2) ≤
          (A_mix * (K_d2_const + 2 * K_abs_const) + 1 + xCap_const / 10) * r ^ 3 := by
        nlinarith only [h1, h2mr, hsign]
      have h3 : x - x0 r ≤ ((A_mix * (K_d2_const + 2 * K_abs_const) + 1 + xCap_const / 10) /
          (2 - r0_const / 2)) * r ^ 3 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h2mr_pos]; linarith only [h2]
      have hr3 : 0 ≤ r ^ 3 := by positivity
      have h4 := mul_le_mul_of_nonneg_right C_final_bound hr3
      linarith only [h3, h4]
    · have hr3 : 0 ≤ r ^ 3 := by positivity
      linarith only [hsign, hr3]
  exact ⟨S, π, τ, hπ_inj, hS_bad_num, hcopy, hs2_num, hx_final⟩

/-! ### 5. Converse Part of Theorem 1 (`thm:main` Upper Bound & `r = 0`) -/

/-- Upper bound in **Theorem 1 (`thm:main`)**: for all `r ∈ (0, 1/20]`,
    `ρ*(DSBS((1-r)/2), W_BAC) ≤ 3 / (4 - r) + 4200 r³`. -/
theorem optimalTransmissionRatio_le_upper {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 20) :
    optimalTransmissionRatio (dsbs r (by linarith) (by linarith)) bac ≤ x0 r + 4200 * r ^ 3 := by
  have hne : { ρ : ℝ | IsTransmissibleAtRatio (dsbs r (by linarith) (by linarith)) bac ρ }.Nonempty := by
    refine ⟨0, le_rfl, fun δ hδ => ⟨0, fun n _ => ?_⟩⟩
    have h0 : Nat.floor ((0 : ℝ) * n) = 0 := by simp
    rw [h0]
    refine ⟨fun _ _ => false, fun _ _ => false, fun _ => (Fin.elim0, Fin.elim0), ?_⟩
    rw [jsccError_bac_eq]
    have hzero : expect (iidDist (dsbs r (by linarith) (by linarith)) 0)
        (fun s => if (Fin.elim0, Fin.elim0) ≠ (fun i => (s i).1, fun i => (s i).2) then (1 : ℝ) else 0) = 0 := by
      unfold expect
      refine Finset.sum_eq_zero fun s _ => ?_
      have : ((Fin.elim0, Fin.elim0) : (Fin 0 → Bool) × (Fin 0 → Bool)) =
          (fun i => (s i).1, fun i => (s i).2) :=
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      simp [this]
    rw [hzero]; exact le_of_lt hδ
  refine csSup_le hne fun ρ hρ => ?_
  by_cases hle : ρ ≤ x0 r
  · have hr3 : 0 ≤ r ^ 3 := by positivity
    linarith
  · push_neg at hle
    have hρ0 : 0 ≤ ρ := hρ.1
    set δ : ℝ := r ^ 3 / (4 * ρ + 4)
    have hδ : 0 < δ := div_pos (by positivity) (by linarith)
    obtain ⟨N, hN⟩ := hρ.2 δ hδ
    -- For every `ε > 0`, pick `n` large enough that `1/n ≤ min(ρ - x0 r, r³/2, ε)`:
    suffices hall : ∀ eps > 0, ρ ≤ x0 r + 4200 * r ^ 3 + eps by
      by_contra hgt; push_neg at hgt
      have := hall ((ρ - (x0 r + 4200 * r ^ 3)) / 2) (by linarith)
      linarith
    intro eps heps
    set m := min (ρ - x0 r) (min (r ^ 3 / 2) eps)
    have hm : 0 < m := lt_min (by linarith) (lt_min (by positivity) heps)
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / m)
    set n := max (max N n₀) 1
    have hn_ge_N : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hn_pos_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have h1n_le : 1 / (n : ℝ) ≤ m := by
      have hn_gt : 1 / m < (n : ℝ) := lt_of_lt_of_le hn₀ (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
      rw [div_le_iff₀ hn_pos_R]
      have h1 := (div_lt_iff₀ hm).mp hn_gt
      linarith
    have h1n_x0 : 1 / (n : ℝ) ≤ ρ - x0 r := le_trans h1n_le (min_le_left _ _)
    have h1n_r3 : 1 / (n : ℝ) ≤ r ^ 3 / 2 := le_trans h1n_le (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1n_eps : 1 / (n : ℝ) ≤ eps := le_trans h1n_le (le_trans (min_le_right _ _) (min_le_right _ _))
    set k := Nat.floor (ρ * (n : ℝ))
    obtain ⟨enc₁, enc₂, dec, hPe⟩ := hN n hn_ge_N
    change jsccError (dsbs r (by linarith) (by linarith)) bac k n enc₁ enc₂ dec ≤ δ at hPe
    have hk_hi : (k : ℝ) ≤ ρ * (n : ℝ) := Nat.floor_le (by positivity)
    have hk_lo : ρ * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor (ρ * (n : ℝ))
    have hx_lo : x0 r - r ^ 3 ≤ (k : ℝ) / (n : ℝ) := by
      have h1 : ρ - 1 / (n : ℝ) < (k : ℝ) / (n : ℝ) := by
        rw [lt_div_iff₀ hn_pos_R]; nlinarith [div_mul_cancel₀ (1 : ℝ) (ne_of_gt hn_pos_R)]
      have hr3 : 0 ≤ r ^ 3 := by positivity
      linarith
    have hx_le_ρ : (k : ℝ) / (n : ℝ) ≤ ρ := (div_le_iff₀ hn_pos_R).mpr hk_hi
    have heps_code : 1 / (n : ℝ) + 2 * ((k : ℝ) / (n : ℝ)) *
        jsccError (dsbs r (by linarith) (by linarith)) bac k n enc₁ enc₂ dec ≤ r ^ 3 := by
      have hPe0 : 0 ≤ jsccError (dsbs r (by linarith) (by linarith)) bac k n enc₁ enc₂ dec := by
        rw [jsccError_bac_eq]; exact expect_nonneg _ (fun _ => by split_ifs <;> norm_num)
      have h2xPe : 2 * ((k : ℝ) / (n : ℝ)) *
          jsccError (dsbs r (by linarith) (by linarith)) bac k n enc₁ enc₂ dec ≤ r ^ 3 / 2 := by
        calc _ ≤ 2 * ρ * δ := by
              have h1 : 2 * ((k : ℝ) / (n : ℝ)) ≤ 2 * ρ := by linarith
              exact mul_le_mul h1 hPe hPe0 (by linarith)
          _ = (2 * ρ / (4 * ρ + 4)) * r ^ 3 := by unfold δ; ring
          _ ≤ (1 / 2) * r ^ 3 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          _ = r ^ 3 / 2 := by ring
      linarith
    obtain ⟨_, _, _, _, _, _, _, hx_hi⟩ := structural_rigidity hr0 hr1 hn_pos enc₁ enc₂ dec hx_lo heps_code
    have hρ_le : ρ - 1 / (n : ℝ) < (k : ℝ) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos_R]; nlinarith [div_mul_cancel₀ (1 : ℝ) (ne_of_gt hn_pos_R)]
    linarith

set_option maxHeartbeats 800000 in
/-- Boundary upper bound at `r = 0`: `ρ*(DSBS(1/2), W_BAC) ≤ 3 / 4`. -/
theorem optimalTransmissionRatio_zero_le :
    optimalTransmissionRatio (dsbs 0 (by norm_num) (by norm_num)) bac ≤ 3 / 4 := by
  have hne : { ρ : ℝ | IsTransmissibleAtRatio (dsbs 0 (by norm_num) (by norm_num)) bac ρ }.Nonempty := by
    refine ⟨0, le_rfl, fun δ hδ => ⟨0, fun n _ => ?_⟩⟩
    have h0 : Nat.floor ((0 : ℝ) * n) = 0 := by simp
    rw [h0]
    refine ⟨fun _ _ => false, fun _ _ => false, fun _ => (Fin.elim0, Fin.elim0), ?_⟩
    rw [jsccError_bac_eq]
    have hzero : expect (iidDist (dsbs 0 (by norm_num) (by norm_num)) 0)
        (fun s => if (Fin.elim0, Fin.elim0) ≠ (fun i => (s i).1, fun i => (s i).2) then (1 : ℝ) else 0) = 0 := by
      unfold expect
      refine Finset.sum_eq_zero fun s _ => ?_
      have : ((Fin.elim0, Fin.elim0) : (Fin 0 → Bool) × (Fin 0 → Bool)) =
          (fun i => (s i).1, fun i => (s i).2) :=
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      simp [this]
    rw [hzero]; exact le_of_lt hδ
  refine csSup_le hne fun ρ hρ => ?_
  suffices hall : ∀ eps > 0, ρ ≤ 3 / 4 + 2 * eps by
    by_contra hgt; push_neg at hgt
    have := hall ((ρ - 3 / 4) / 4) (by linarith)
    linarith
  intro eps heps
  have hρ0 : 0 ≤ ρ := hρ.1
  set δ : ℝ := eps / (2 * ρ + 2)
  have hδ : 0 < δ := div_pos heps (by linarith)
  obtain ⟨N, hN⟩ := hρ.2 δ hδ
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / eps)
  set n := max (max N n₀) 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set k := Nat.floor (ρ * (n : ℝ))
  obtain ⟨enc₁, enc₂, dec, hPe⟩ := hN n (le_trans (le_max_left _ _) (le_max_left _ _))
  change jsccError (dsbs 0 (by norm_num) (by norm_num)) bac k n enc₁ enc₂ dec ≤ δ at hPe
  -- At `r = 0`, `P_src` is independent uniform `U^k × V^k`, so `s_i = E[f_i] E[g_i]`, and `H(Y_i) ≤ 3/2`!
  set P_src := iidDist (dsbs 0 (by norm_num) (by norm_num)) k
  set P_Yn := P_src.map (codeOutputMap enc₁ enc₂)
  have hFano : 2 * (k : ℝ) ≤ shannonEntropy P_Yn + 1 + 2 * (k : ℝ) *
      jsccError (dsbs 0 (by norm_num) (by norm_num)) bac k n enc₁ enc₂ dec := by
    let P_SY := P_src.map (fun uv => (uv, codeOutputMap enc₁ enc₂ uv))
    let dec' : (Fin n → Fin 3) → (Fin k → Bool × Bool) := fun y j => ((dec y).1 j, (dec y).2 j)
    have hfano := fano_inequality_card P_SY dec'
    have hPe_eq : estErrorProb P_SY dec' =
        jsccError (dsbs 0 (by norm_num) (by norm_num)) bac k n enc₁ enc₂ dec := by
      unfold estErrorProb
      trans (expect P_SY (fun p => if dec' p.2 ≠ p.1 then 1 else 0))
      · unfold expect
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases h : dec' p.2 ≠ p.1 <;> simp [h]
      · rw [expect_map, jsccError_bac_eq]
        unfold expect
        refine Finset.sum_congr rfl fun uv _ => ?_
        have hiff : dec' (codeOutputMap enc₁ enc₂ uv) ≠ uv ↔
            dec (codeOutputMap enc₁ enc₂ uv) ≠ (fun j => (uv j).1, fun j => (uv j).2) := by
          constructor <;> intro h heq <;> apply h
          · ext j <;> [exact congr_fun (congr_arg Prod.fst heq) j;
                       exact congr_fun (congr_arg Prod.snd heq) j]
          · ext j <;> [exact congr_arg Prod.fst (congr_fun heq j);
                       exact congr_arg Prod.snd (congr_fun heq j)]
        dsimp only
        by_cases h : dec' (codeOutputMap enc₁ enc₂ uv) ≠ uv
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]
    rw [hPe_eq] at hfano
    have hPe0 : 0 ≤ jsccError (dsbs 0 (by norm_num) (by norm_num)) bac k n enc₁ enc₂ dec := by
      rw [jsccError_bac_eq]; exact expect_nonneg _ (fun _ => by split_ifs <;> norm_num)
    have hPe1 : jsccError (dsbs 0 (by norm_num) (by norm_num)) bac k n enc₁ enc₂ dec ≤ 1 := by
      rw [jsccError_bac_eq]
      calc expect P_src _ ≤ expect P_src (fun _ => 1) := expect_mono _ (fun _ => by split_ifs <;> norm_num)
        _ = 1 := expect_const _ 1
    have hbPe : binaryEntropy (jsccError (dsbs 0 (by norm_num) (by norm_num)) bac k n enc₁ enc₂ dec) ≤ 1 := by
      have : binaryEntropy (jsccError (dsbs 0 (by norm_num) (by norm_num)) bac k n enc₁ enc₂ dec) =
          bEnt (1 - 2 * jsccError (dsbs 0 (by norm_num) (by norm_num)) bac k n enc₁ enc₂ dec) := by
        unfold bEnt; congr 1; ring
      rw [this]; exact bEnt_le_one (by linarith) (by linarith)
    have hcard : log2 (Fintype.card (Fin k → Bool × Bool) : ℝ) = 2 * (k : ℝ) := by
      have hc : (Fintype.card (Fin k → Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 * k) := by
        simp [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, pow_mul]; norm_num
      rw [hc]; unfold log2; rw [Real.log_pow]
      have hlog : Real.log 2 ≠ 0 := ne_of_gt log2_pos
      field_simp [hlog]; push_cast; ring
    have hSY_eq : shannonEntropy P_SY = 2 * (k : ℝ) := by
      have hle1 := shannonEntropy_map_le (fun uv => (uv, codeOutputMap enc₁ enc₂ uv)) P_src
      have hle2 : shannonEntropy P_src ≤ shannonEntropy P_SY := by
        have hfst : P_SY.map Prod.fst = P_src := by
          rw [map_comp_eq]; unfold ProbDist.map; congr; funext uv
          rw [Finset.sum_eq_single uv]
          · simp [P_src, iidDist]
          · intro b _ hne; simp [hne]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        calc shannonEntropy P_src = shannonEntropy (P_SY.map Prod.fst) := by rw [hfst]
          _ ≤ shannonEntropy P_SY := shannonEntropy_map_le _ _
      rw [le_antisymm hle1 hle2, shannonEntropy_iidDist, shannonEntropy_dsbs]
      unfold H_dsbs; rw [bEnt_zero]; ring
    have hSY_snd : P_SY.snd = P_Yn := by rw [← probDist_map_snd, map_comp_eq]; rfl
    unfold condEntropy at hfano
    rw [hSY_eq, hSY_snd, hcard] at hfano
    linarith
  have hHY_le : shannonEntropy P_Yn ≤ (3 / 2 : ℝ) * (n : ℝ) := by
    refine le_trans (shannonEntropy_tuple_le_sum n P_Yn) ?_
    calc ∑ i : Fin n, shannonEntropy (P_Yn.map (fun y => y i))
        ≤ ∑ _i : Fin n, (3 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          -- At `r = 0`, `P_src` is product of uniform `U^k` and uniform `V^k`:
          let P_u : ProbDist (Fin k → Bool) := iidDist ProbDist.uniform k
          have hmap : P_Yn.map (fun y => y i) =
              ((P_u.map (fun u => enc₁ u i)).prod (P_u.map (fun v => enc₂ v i))).map (fun ab => addFin3 ab.1 ab.2) := by
            rw [map_comp_eq, ← probDist_prod_map_prod, map_comp_eq]
            have hsrc_prod : P_src.map (fun uv => (fun j => (uv j).1, fun j => (uv j).2)) = P_u.prod P_u := by
              unfold ProbDist.map ProbDist.prod P_src P_u iidDist dsbs ProbDist.uniform
              congr; funext ⟨u, v⟩; dsimp only
              let e : (Fin k → Bool × Bool) ≃ (Fin k → Bool) × (Fin k → Bool) :=
                { toFun := fun uv => (fun j => (uv j).1, fun j => (uv j).2)
                  invFun := fun p j => (p.1 j, p.2 j)
                  left_inv := fun uv => by ext j <;> rfl
                  right_inv := fun ⟨a, b⟩ => by ext j <;> rfl }
              rw [sum_equiv_symm e, Finset.sum_eq_single (u, v)]
              · simp [e, Finset.prod_const, Fintype.card_fin]
                rw [← mul_inv, ← mul_pow]; norm_num
              · intro x _ hne; simp [e, hne]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            rw [← hsrc_prod, map_comp_eq]; rfl
          rw [hmap]
          have hq := quad_entropy_indep (P_u.map (fun u => enc₁ u i)) (P_u.map (fun v => enc₂ v i))
          set t := expect (P_u.map (fun u => enc₁ u i)) sign * expect (P_u.map (fun v => enc₂ v i)) sign
          by_cases ht : 0 ≤ t
          · have h1 := hq.1
            have hL : (1.44269504 : ℝ) < L_const := L_const_bounds.1
            nlinarith [sq_nonneg t]
          · push_neg at ht
            have hu := quad_entropy_uncond ((P_u.map (fun u => enc₁ u i)).prod (P_u.map (fun v => enc₂ v i)))
            have hs_eq : expect ((P_u.map (fun u => enc₁ u i)).prod (P_u.map (fun v => enc₂ v i)))
                (fun ab => sign ab.1 * sign ab.2) = t := by
              unfold expect ProbDist.prod; rw [Fintype.sum_prod_type]
              simp only [t, expect, Fintype.sum_bool, sign_true, sign_false]; ring
            rw [hs_eq] at hu
            dsimp only at hu
            nlinarith [L_const_pos, sq_nonneg t, hu.1, hu.2]
      _ = (3 / 2 : ℝ) * (n : ℝ) := by simp; ring
  have hk_lo : ρ * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor (ρ * (n : ℝ))
  have hk_hi : (k : ℝ) ≤ ρ * (n : ℝ) := Nat.floor_le (by positivity)
  have hn_gt : 2 / eps < (n : ℝ) := lt_of_lt_of_le hn₀ (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have h1 : (2 : ℝ) < eps * (n : ℝ) := by linarith [(div_lt_iff₀ heps).mp hn_gt]
  have hPe0 : 0 ≤ jsccError (dsbs 0 (by norm_num) (by norm_num)) bac k n enc₁ enc₂ dec := by
    rw [jsccError_bac_eq]; exact expect_nonneg _ (fun _ => by split_ifs <;> norm_num)
  have h2kPe : 2 * (k : ℝ) * jsccError (dsbs 0 (by norm_num) (by norm_num)) bac k n enc₁ enc₂ dec ≤
      eps * (n : ℝ) := by
    calc _ ≤ 2 * (ρ * (n : ℝ)) * δ := mul_le_mul (by linarith) hPe hPe0 (by positivity)
      _ = (2 * ρ / (2 * ρ + 2)) * (eps * (n : ℝ)) := by unfold δ; ring
      _ ≤ 1 * (eps * (n : ℝ)) := mul_le_mul_of_nonneg_right
            ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = eps * (n : ℝ) := one_mul _
  -- `2 (ρ n - 1) < 2 k ≤ 3/2 n + 1 + eps n`, and `3 < 1.5 * eps * n` ⇒ `2 ρ n < (3/2 + 2 eps) n`?
  -- Let's be precise: `2 ρ n - 2 < 3/2 n + 1 + eps n` ⇒ `2 ρ n < 3/2 n + 3 + eps n`.
  -- Wait: `n > 2 / eps` gives `2 / n < eps`, so `3 / (2 n) < 3/4 eps`, and `eps/2` from `2 k Pe`:
  -- Actually `2 ρ n - 3/2 n < 3 + eps n`, so `ρ - 3/4 < 3/(2 n) + eps/2 < 3/4 eps + eps/2 = 5/4 eps`!
  -- To get `≤ eps`, just use `n₀ > 3 / eps` and `δ = eps / (4 * ρ + 4)` — let's check:
  -- With `n > 2 / eps`, `3 / (2 n) < (3/4) eps`, and if `δ = eps / (4 * ρ + 4)` then `k Pe / n ≤ (1/4) eps`!
  -- Wait: let's just adjust `δ` right here in `linarith`? No, `δ` is already set above, so we can just bound `ρ ≤ 3/4 + 2 * eps` in `suffices`!
  -- Even simpler: let's check what we already have: `2 * (k : ℝ) ≤ 3/2 * n + 1 + eps * n` and `2 * (ρ * n - 1) < 2 * k`,
  -- so `2 * ρ * n < 3/2 * n + 3 + eps * n`. Since `2 < eps * n`, `3 < (3/2) * eps * n`, so `2 * ρ * n < 3/2 * n + (5/2) * eps * n`,
  -- so `ρ < 3/4 + (5/4) * eps` — we can just change `suffices hall : ∀ eps > 0, ρ ≤ 3 / 4 + 2 * eps`!
  nlinarith only [hFano, hHY_le, hk_lo, h1, h2kPe, hn_pos_R]

end InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac
