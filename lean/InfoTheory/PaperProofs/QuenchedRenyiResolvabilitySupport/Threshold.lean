import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Criterion

/-!
# Theorem 4: the quenched first-order threshold
-/

open scoped BigOperators
open Finset Real Filter

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Threshold of one branch, `R_{r,th} = inf_{s ∈ (1/r,1]} log₂ Z_r(s)/(sr-1)`. -/
noncomputable def Rth (P : X → ℝ) (W : X → Y → ℝ) (r : ℝ) : ℝ :=
  sInf ((fun s => Real.logb 2 (Zf P W r s) / (s * r - 1)) '' Set.Ioc (1 / r) 1)

/-- Quenched threshold `R_qu = max(R_{2,th}, R_{α,th})`. -/
noncomputable def Rqu (P : X → ℝ) (W : X → Y → ℝ) (α : ℝ) : ℝ := max (Rth P W 2) (Rth P W α)

/-- Mutual information `I(X;Y)` in bits. -/
noncomputable def mutInfo (P : X → ℝ) (W : X → Y → ℝ) : ℝ :=
  ∑ x, P x * ∑ y, W x y * Real.logb 2 (W x y / outLaw P W y)

/-- `E_P[D_α(W(·|X) ‖ P_Y)]`. -/
noncomputable def avgRenyi (P : X → ℝ) (W : X → Y → ℝ) (α : ℝ) : ℝ :=
  ∑ x, P x * (Real.logb 2 (aMom P W α x) / (α - 1))

section Thr

variable (P : X → ℝ) (hP : ∀ x, 0 < P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

theorem Rth_set_nonempty {r : ℝ} (hr : 2 ≤ r) :
    ((fun s => Real.logb 2 (Zf P W r s) / (s * r - 1)) '' Set.Ioc (1 / r) 1).Nonempty :=
  ⟨_, 1, ⟨by rw [div_lt_one (by linarith)]; linarith, le_rfl⟩, rfl⟩

theorem Rth_set_bdd {r : ℝ} (hr : 2 ≤ r) :
    BddBelow ((fun s => Real.logb 2 (Zf P W r s) / (s * r - 1)) '' Set.Ioc (1 / r) 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs0 : 0 < s := lt_trans (by positivity) hs.1
  have hsr : 0 < s * r - 1 := by
    have := hs.1; rw [div_lt_iff₀ (by linarith)] at this; linarith
  exact div_nonneg (Real.logb_nonneg (by norm_num)
    (Zf_ge_one P hP hP1 W hW hW1 hν hr hs0.le)) hsr.le

/-- `φ_r(s;R) ≤ 0` on `[0, 1/r]` for `R ≥ 0`. -/
theorem phi_nonpos_small {r R s : ℝ} (hr : 2 ≤ r) (hR : 0 ≤ R) (hs0 : 0 ≤ s)
    (hs : s ≤ 1 / r) : phi P W r R s ≤ 0 := by
  unfold phi
  have hsr : s * r ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hs; linarith
  have := Real.logb_nonneg (b := 2) (by norm_num) (Zf_ge_one P hP hP1 W hW hW1 hν hr hs0)
  nlinarith

/-- `R_{r,th} < R` implies a positive dual value. -/
theorem Edual_pos_of_gt {r R : ℝ} (hr : 2 ≤ r) (h : Rth P W r < R) : 0 < Edual P W r R := by
  obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (Rth_set_nonempty P hP hP1 W hW hW1 hν hr) h
  have hs0 : 0 < s := lt_trans (by positivity) hs.1
  have hsr : 0 < s * r - 1 := by
    have := hs.1; rw [div_lt_iff₀ (by linarith)] at this; linarith
  rw [div_lt_iff₀ hsr] at hlt
  have hpos : 0 < phi P W r R s := by unfold phi; nlinarith
  exact lt_of_lt_of_le hpos (phi_le_Edual P hP hP1 W hW hW1 hν hr R ⟨hs0.le, hs.2⟩)

/-- A positive dual value implies `R_{r,th} < R` (for `R ≥ 0`). -/
theorem gt_of_Edual_pos {r R : ℝ} (hr : 2 ≤ r) (hR : 0 ≤ R) (h : 0 < Edual P W r R) :
    Rth P W r < R := by
  obtain ⟨s, hs, hG, he, -⟩ := Edual_isGreatest P hP hP1 W hW hW1 hν hr R
  rw [he] at h
  have hsr : 1 / r < s := by
    by_contra hc; push_neg at hc
    have := phi_nonpos_small P hP hP1 W hW hW1 hν hr hR hs.1 hc
    linarith
  have hsr' : 0 < s * r - 1 := by rw [div_lt_iff₀ (by linarith)] at hsr; linarith
  have hlt : Real.logb 2 (Zf P W r s) / (s * r - 1) < R := by
    rw [div_lt_iff₀ hsr']; unfold phi at h; nlinarith
  exact lt_of_le_of_lt (csInf_le (Rth_set_bdd P hP hP1 W hW hW1 hν hr) ⟨s, ⟨hsr, hs.2⟩, rfl⟩) hlt

/-- A negative dual value implies `R < R_{r,th}`. -/
theorem lt_of_Edual_neg {r R : ℝ} (hr : 2 ≤ r) (h : Edual P W r R < 0) : R < Rth P W r := by
  set E := Edual P W r R
  have hr1 : 0 < r - 1 := by linarith
  have hb : R - E / (r - 1) ≤ Rth P W r := by
    apply le_csInf (Rth_set_nonempty P hP hP1 W hW hW1 hν hr)
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 < s := lt_trans (by positivity) hs.1
    have hsr : 0 < s * r - 1 := by
      have := hs.1; rw [div_lt_iff₀ (by linarith)] at this; linarith
    have hphi := phi_le_Edual P hP hP1 W hW hW1 hν hr R ⟨hs0.le, hs.2⟩
    unfold phi at hphi
    rw [le_div_iff₀ hsr]
    have hsr1 : s * r - 1 ≤ r - 1 := by nlinarith [hs.2]
    have : -E / (r - 1) * (s * r - 1) ≤ -E := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr1]; nlinarith
    have e : (R - E / (r - 1)) * (s * r - 1) = (s * r - 1) * R + (-E / (r - 1) * (s * r - 1)) := by
      ring
    rw [e]; linarith
  have : E / (r - 1) < 0 := div_neg_of_neg_of_pos h hr1
  linarith

/-- For `0 < R < R_{r,th}` and a non-degenerate pair the dual value is negative. -/
theorem Edual_neg_of_lt (hnd : NonDegenerate P W) {r R : ℝ} (hr : 2 ≤ r) (hR : 0 < R)
    (h : R < Rth P W r) : Edual P W r R < 0 := by
  obtain ⟨s, hs, hG, he, -⟩ := Edual_isGreatest P hP hP1 W hW hW1 hν hr R
  rw [he]
  unfold phi
  rcases lt_or_ge (1 / r) s with hsr | hsr
  · have hsr' : 0 < s * r - 1 := by rw [div_lt_iff₀ (by linarith)] at hsr; linarith
    have hle := csInf_le (Rth_set_bdd P hP hP1 W hW hW1 hν hr) ⟨s, ⟨hsr, hs.2⟩, rfl⟩
    have : R < Real.logb 2 (Zf P W r s) / (s * r - 1) := lt_of_lt_of_le h hle
    rw [lt_div_iff₀ hsr'] at this
    linarith
  · have hsr1 : s * r ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hsr; linarith
    rcases hsr1.lt_or_eq with hlt | heq
    · have := Real.logb_nonneg (b := 2) (by norm_num) (Zf_ge_one P hP hP1 W hW hW1 hν hr hs.1)
      nlinarith
    · -- s = 1/r > 0 : Z_r(s) > 1 by non-degeneracy
      have hs0 : 0 < s := by
        by_contra hc; push_neg at hc
        have : s = 0 := le_antisymm hc hs.1
        rw [this] at heq; linarith
      obtain ⟨x0, y0, hxy⟩ := hnd
      have hZ : 1 < Zf P W r s := by
        rw [← hP1]
        unfold Zf
        have hlt : P x0 < P x0 * aMom P W r x0 ^ s := by
          have := one_lt_rpow (aMom_gt_one P hP hP1 W hW hW1 hν hr hxy) hs0
          nlinarith [hP x0]
        have hle : ∀ x, P x ≤ P x * aMom P W r x ^ s := fun x => by
          have := one_le_rpow (aMom_ge_one P hP hP1 W hW hW1 hν hr x) hs0.le
          nlinarith [hP x]
        exact Finset.sum_lt_sum (fun x _ => hle x) ⟨x0, Finset.mem_univ _, hlt⟩
      have := Real.logb_pos (b := 2) (by norm_num) hZ
      rw [heq]; linarith

/-- Theorem 4(1), achievability: `R > R_qu ⇒ E_iid(R,α) > 0`. -/
theorem threshold_pos {α R : ℝ} (hα : 2 ≤ α) (h : Rqu P W α < R) : 0 < Eiid P W α R := by
  have h2 := Edual_pos_of_gt P hP hP1 W hW hW1 hν le_rfl (lt_of_le_of_lt (le_max_left _ _) h)
  have ha := Edual_pos_of_gt P hP hP1 W hW hW1 hν hα (lt_of_le_of_lt (le_max_right _ _) h)
  exact lt_of_lt_of_le (lt_min h2 ha) (le_max_left _ _)

/-- Theorem 4(1), strong converse in expectation: for `R < R_qu`,
`liminf E[D_α] ≥ min_r c_lo(α,r)`, in the form `E[D_α] ≥ (1-ε) min_r c_lo(α,r)` eventually. -/
theorem threshold_converse (hnd : NonDegenerate P W) {α R : ℝ} (hα : 2 ≤ α) (hR : 0 ≤ R)
    (h : R < Rqu P W α) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (1 - ε) * min (clo α 2) (clo α α) ≤ qseq P W α R n := by
  have hP0 : ∀ x, 0 ≤ P x := fun x => (hP x).le
  have hclo : ∀ r, 2 ≤ r → 0 < clo α r := by
    intro r hr
    unfold clo
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact div_pos (by linarith) (mul_pos (mul_pos (by norm_num) (by linarith)) (by positivity))
  have hmin_pos : 0 < min (clo α 2) (clo α α) := lt_min (hclo 2 le_rfl) (hclo α hα)
  -- it suffices to have `min 1 B'_r ≥ 1 - ε` for the lower bound of Theorem 1
  suffices hs : ∃ r, (r = 2 ∨ r = α) ∧ ∃ N : ℕ, ∀ n ≥ N,
      1 - ε ≤ min 1 (Bprime (prodP P n) (prodW W n) r (Msize R n)) by
    obtain ⟨r, hr, N, hN⟩ := hs
    refine ⟨N, fun n hn => ?_⟩
    have hrr : 2 ≤ r := by rcases hr with h | h <;> linarith
    have hlow := oneshot_lower (prodP P n) (prodP_nonneg P hP0 n) (prodP_sum P hP1 n)
      (prodW W n) (prodW_nonneg W hW n) (prodW_sum W hW1 n) (prod_outLaw_pos P W hν n) hα hr
      (Msize_pos R n)
    have hm : min (clo α 2) (clo α α) ≤ clo α r := by
      rcases hr with h | h <;> subst h
      · exact min_le_left _ _
      · exact min_le_right _ _
    rcases le_total (1 - ε) 0 with h0 | h0
    · have : 0 ≤ qseq P W α R n := by
        unfold qseq quenched
        apply iidExp_nonneg (prodP P n) (prodP_nonneg P hP0 n)
        intro c
        exact renyiDiv_nonneg (prodP P n) (prodP_nonneg P hP0 n) (prodP_sum P hP1 n) (prodW W n)
          (prodW_nonneg W hW n) (prodW_sum W hW1 n) (prod_outLaw_pos P W hν n) (by linarith)
          (Msize_pos R n) c
      nlinarith
    · calc (1 - ε) * min (clo α 2) (clo α α) ≤ (1 - ε) * clo α r :=
            mul_le_mul_of_nonneg_left hm h0
        _ ≤ clo α r * min 1 (Bprime (prodP P n) (prodW W n) r (Msize R n)) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hN n hn) (hclo r hrr).le
        _ ≤ qseq P W α R n := hlow
  -- the branch with `R < R_{r,th}`
  obtain ⟨r, hr, hrr, hRr⟩ : ∃ r, (r = 2 ∨ r = α) ∧ 2 ≤ r ∧ R < Rth P W r := by
    rcases le_total (Rth P W 2) (Rth P W α) with hle | hle
    · exact ⟨α, Or.inr rfl, hα, by unfold Rqu at h; rwa [max_eq_right hle] at h⟩
    · exact ⟨2, Or.inl rfl, le_rfl, by unfold Rqu at h; rwa [max_eq_left hle] at h⟩
  refine ⟨r, hr, ?_⟩
  rcases hR.lt_or_eq with hRpos | hR0
  · -- R > 0: B'_r grows exponentially
    have hneg := Edual_neg_of_lt P hP hP1 W hW hW1 hν hnd hrr hRpos hRr
    obtain ⟨s, hs, hsl⟩ := exists_saddle P hP hP1 W hW hW1 hν hrr R
    have hEs := saddle_Edual P hP hP1 W hW hW1 hν hrr R hs hsl
    set E := Edual P W r R
    obtain ⟨N, hN⟩ := Bprime_lower P hP hP1 W hW hW1 hν hnd hrr hR hs hsl
      (δ := -E / 4) (by linarith)
    refine ⟨max N (Nat.ceil ((2 * (r + 1)) / (-E))), fun n hn => ?_⟩
    have hB := hN n (le_trans (le_max_left _ _) hn)
    rw [← hEs] at hB
    have hn2 : (2 * (r + 1)) / (-E) ≤ n := le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_max_right _ _) hn)
    rw [div_le_iff₀ (by linarith)] at hn2
    have h1 : 1 ≤ (1 / 2) * (2:ℝ) ^ (-r) * (2:ℝ) ^ (-((n:ℝ) * (E + 2 * (-E / 4)))) := by
      rw [show (1:ℝ) / 2 = (2:ℝ) ^ (-1:ℝ) by rw [rpow_neg_one]; norm_num,
        ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
      apply one_le_rpow (by norm_num)
      nlinarith
    have : 1 ≤ Bprime (prodP P n) (prodW W n) r (Msize R n) := le_trans h1 hB
    rw [min_eq_left this]; linarith
  · -- R = 0: a single codeword
    subst hR0
    have hM1 : ∀ n, Msize 0 n = 1 := by intro n; simp [Msize]
    set h := hfun P W r P
    have hh : 0 < h := hfun_pos P hP hP1 W hW hW1 hν hrr hnd hP
    set g : X → ℝ := fun x => Real.logb 2 (aMom P W r x)
    set Var := ∑ x, P x * (g x - ∑ x', P x' * g x') ^ 2
    have hVar : 0 ≤ Var := Finset.sum_nonneg fun x _ => mul_nonneg (hP x).le (sq_nonneg _)
    refine ⟨Nat.ceil (Var / (ε * (h / 2) ^ 2)) + Nat.ceil (4 * r / h) + 1, fun n hn => ?_⟩
    have hn1 : 0 < n := by omega
    have hnr : (0:ℝ) < n := by exact_mod_cast hn1
    have hnV : Var / (ε * (h / 2) ^ 2) ≤ n := by
      have := Nat.le_ceil (Var / (ε * (h / 2) ^ 2))
      have : ((Nat.ceil (Var / (ε * (h / 2) ^ 2)) : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
      linarith
    have hnh : 4 * r / h ≤ n := by
      have := Nat.le_ceil (4 * r / h)
      have : ((Nat.ceil (4 * r / h) : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
      linarith
    rw [div_le_iff₀ hh] at hnh
    have hc := chebyshev P (fun x => (hP x).le) hP1 g (δ := h / 2) (by linarith) hn1
    change 1 - Var / (n * (h / 2) ^ 2) ≤
      iidExp P n (fun c => if |∑ k, g (c k) - n * h| ≤ n * (h / 2) then 1 else 0) at hc
    have hle : Var / (n * (h / 2) ^ 2) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hnV
      nlinarith
    have ha := fun x => aMom_pos P hP hP1 W hW hW1 hν hrr x
    have hpt : ∀ x : Fin n → X, (if |∑ k, g (x k) - n * h| ≤ n * (h / 2) then (1:ℝ) else 0) ≤
        (if (4:ℝ) ^ r ≤ ∏ k, aMom P W r (x k) then
          min 1 ((∏ k, aMom P W r (x k)) / ((1:ℕ):ℝ) ^ r) else 0) := by
      intro x
      have hA : ∏ k, aMom P W r (x k) = (2:ℝ) ^ (∑ k, g (x k)) := by
        rw [rpow_sum_of_pos (by norm_num)]
        refine Finset.prod_congr rfl fun k _ => ?_
        exact (Real.rpow_logb (by norm_num) (by norm_num) (ha _)).symm
      split_ifs with hE h4
      · have h41 : (1:ℝ) ≤ (4:ℝ) ^ r := one_le_rpow (by norm_num) (by linarith)
        rw [Nat.cast_one, one_rpow, div_one, min_eq_left (le_trans h41 h4)]
      · exfalso; apply h4
        rw [hA, show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]
        apply rpow_le_rpow_of_exponent_le (by norm_num)
        have := (abs_le.mp hE).1
        nlinarith
      · exact le_min zero_le_one (div_nonneg (Finset.prod_nonneg fun k _ => (ha _).le)
          (rpow_nonneg (by norm_num) _))
      · exact le_rfl
    have hE := iidExp_mono P (fun x => (hP x).le) n hpt
    rw [prod_Bprime P W hW hν, hM1 n]
    have hBp : ∀ z : ℝ, 1 - ε ≤ z → 1 - ε ≤ ((1:ℕ):ℝ) * z := fun z hz => by
      rw [Nat.cast_one, one_mul]; exact hz
    exact le_min (by linarith) (hBp _ (by linarith))

/-- Theorem 4(2): `I(X;Y) ≤ E_P[D_α(W‖P_Y)] ≤ R_qu ≤ D_α(P_XY‖P_X P_Y)`. -/
theorem threshold_sandwich {α : ℝ} (hα : 2 ≤ α) :
    mutInfo P W ≤ avgRenyi P W α ∧ avgRenyi P W α ≤ Rqu P W α ∧ Rqu P W α ≤ Djoint P W α := by
  have hα1 : 0 < α - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- per-row: D(W(·|x)‖P_Y) ≤ D_α(W(·|x)‖P_Y)
    unfold mutInfo avgRenyi
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hP x).le
    rw [le_div_iff₀ hα1]
    have hj := jensen_logb Finset.univ (fun y => W x y) (fun y => lr P W x y ^ (α - 1))
      (fun y _ => hW x y) (hW1 x)
      (fun y _ hy => rpow_pos_of_pos (div_pos hy (hν y)) _)
      (fun y _ => rpow_nonneg (lr_nonneg P W hW hν x y) _)
      (by
        have : ∑ y, W x y * lr P W x y ^ (α - 1) = aMom P W α x := by
          unfold aMom lrMoment
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [nu_lr_rpow P hP hP1 W hW hW1 hν (by linarith) x y]
        rw [this]; exact aMom_pos P hP hP1 W hW hW1 hν hα x)
    have e : ∑ y, W x y * lr P W x y ^ (α - 1) = aMom P W α x := by
      unfold aMom lrMoment
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [nu_lr_rpow P hP hP1 W hW hW1 hν (by linarith) x y]
    rw [e] at hj
    refine le_trans (le_of_eq ?_) hj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases (hW x y).lt_or_eq with hpos | hzero
    · have hL : 0 < lr P W x y := div_pos hpos (hν y)
      rw [Real.logb_rpow_eq_mul_logb_of_pos hL]
      unfold lr; ring
    · rw [← hzero]; simp
  · -- E_P D_α(W‖P_Y) ≤ R_{α,th} ≤ R_qu
    refine le_trans ?_ (le_max_right _ _)
    apply le_csInf (Rth_set_nonempty P hP hP1 W hW hW1 hν hα)
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 < s := lt_trans (by positivity) hs.1
    have hsr : 0 < s * α - 1 := by
      have := hs.1; rw [div_lt_iff₀ (by linarith)] at this; linarith
    set hP' := ∑ x, P x * Real.logb 2 (aMom P W α x)
    have hh0 : 0 ≤ hP' := Finset.sum_nonneg fun x _ => mul_nonneg (hP x).le
      (Real.logb_nonneg (by norm_num) (aMom_ge_one P hP hP1 W hW hW1 hν hα x))
    have havg : avgRenyi P W α = hP' / (α - 1) := by
      unfold avgRenyi
      rw [show hP' / (α - 1) = (∑ x, P x * Real.logb 2 (aMom P W α x)) / (α - 1) from rfl,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_; ring
    have hj := jensen_logb Finset.univ P (fun x => aMom P W α x ^ s) (fun x _ => (hP x).le) hP1
      (fun x _ _ => rpow_pos_of_pos (aMom_pos P hP hP1 W hW hW1 hν hα x) _)
      (fun x _ => (rpow_pos_of_pos (aMom_pos P hP hP1 W hW hW1 hν hα x) _).le)
      (Zf_pos P hP hP1 W hW hW1 hν hα s)
    have e : ∑ x, P x * Real.logb 2 (aMom P W α x ^ s) = s * hP' := by
      simp only [hP', Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Real.logb_rpow_eq_mul_logb_of_pos (aMom_pos P hP hP1 W hW hW1 hν hα x)]; ring
    rw [e] at hj
    change s * hP' ≤ Real.logb 2 (Zf P W α s) at hj
    rw [havg, div_le_div_iff₀ hα1 hsr]
    have : hP' * (s * α - 1) ≤ s * hP' * (α - 1) := by nlinarith [hs.2]
    nlinarith
  · -- R_qu ≤ D_α
    have hD := Djoint_mono P hP hP1 W hW hW1 hν hα
    have hle : ∀ r, 2 ≤ r → Rth P W r ≤ Djoint P W r := by
      intro r hr
      apply csInf_le (Rth_set_bdd P hP hP1 W hW hW1 hν hr)
      refine ⟨1, ⟨by rw [div_lt_one (by linarith)]; linarith, le_rfl⟩, ?_⟩
      simp only [one_mul]; rfl
    exact max_le (le_trans (hle 2 le_rfl) hD) (hle α hα)

end Thr

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
