import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddShare
import Mathlib.Data.Finset.Sum

/-! # Binary sources with a stronger alternative

Han's exponent is achieved at the rate `I(V;X|Y)` if the null channel is a mixture of the
alternative channel and the null output law. For a binary auxiliary the second exponent of the
Shimokawa-Han-Amari scheme is at least Han's exponent. A general auxiliary of a binary source is a
mixture of binary ones, and time sharing gives the general case. -/

open MeasureTheory ProbabilityTheory InformationTheory Real Finset
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

/-! ### Closed forms of the two cited bounds -/

section Closed

variable {X Y : Type} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] {p : X → ℝ} {W K : X → Y → ℝ}

theorem HanFinite.closed (hHan : HanFinite) (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (hW : IsChan W) (hK : IsChan K) {e r R : ℝ} (h : RegX p W K e r) (hR : 0 < R) (hr : r ≤ R) :
    DetAchievable (srcLaw p W) (srcLaw p K) R e := by
  classical
  have := isProbabilityMeasure_srcLaw hp hp1 hW
  have := isProbabilityMeasure_srcLaw hp hp1 hK
  exact DetAchievable.of_forall_rate hR fun R' hR' =>
    hHan X Y p W K hp hp1 hW hK e r R' h (hr.trans_lt hR')

/-- The two bounds together, for every rate that is at least `I(V;X|Y)`. -/
theorem ShaLowerBound.closed (hSha : ShaLowerBound) (hHan : HanFinite) (hp : ∀ x, 0 < p x)
    (hp1 : ∑ x, p x = 1) (hW : IsChan W) (hK : IsChan K) {U : Type} [Fintype U] {ρ : U → X → ℝ}
    (h1 : ∀ u x, 0 ≤ ρ u x) (h2 : ∀ x, ∑ u, ρ u x = p x) {e R : ℝ} (hR : 0 < R)
    (hc : condInfo p W ρ ≤ R) (h3 : e ≤ hanVal W K ρ)
    (h4 : ∀ A, IsShaLaw p W ρ A → e ≤ ∑ u, cost K (A u) (ρ u) + (R - condInfo p W ρ)) :
    DetAchievable (srcLaw p W) (srcLaw p K) R e := by
  classical
  have iP := isProbabilityMeasure_srcLaw hp hp1 hW
  have iQ := isProbabilityMeasure_srcLaw hp hp1 hK
  refine DetAchievable.of_forall_rate hR fun R' hR' => ?_
  have key (S : ℝ) (hS : R < S) (hne : S ≠ info p ρ) :
      DetAchievable (srcLaw p W) (srcLaw p K) S e := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hSha X Y p W K hp hp1 hW hK U ρ h1 h2 e S (hc.trans_lt hS) h h3 fun A hA =>
        (h4 A hA).trans (by linarith)
    · have h5 : RegX p W K (max e 0) (info p ρ) :=
        ⟨le_max_right _ _, info_nonneg hp hp1 h1, U, inferInstance, ρ, h1, h2,
          max_le h3 (hanVal_nonneg hW hK h1), le_rfl⟩
      exact (hHan X Y p W K hp hp1 hW hK _ _ S h5 h).mono_exp (le_max_left _ _)
  by_cases hne : R' = info p ρ
  · exact (key ((R + R') / 2) (by linarith) (by rw [← hne]; intro h; linarith)).mono_rate
      (by linarith)
  · exact key R' hR' hne

/-- The simple binning bound: the divergence term is dropped. -/
theorem ShaLowerBound.binning (hSha : ShaLowerBound) (hHan : HanFinite) (hp : ∀ x, 0 < p x)
    (hp1 : ∑ x, p x = 1) (hW : IsChan W) (hK : IsChan K) {e r R : ℝ} (h : RegC p W K e r)
    (hR : 0 < R) (hr : r ≤ R) (he : e ≤ R - r) :
    DetAchievable (srcLaw p W) (srcLaw p K) R e := by
  obtain ⟨-, -, U, hU, ρ, h1, h2, h3, h4⟩ := h
  have h5 : condInfo p W ρ ≤ r := h4
  refine hSha.closed hHan hp hp1 hW hK h1 h2 hR (h5.trans hr) h3 fun A hA => ?_
  have h6 : 0 ≤ ∑ u, cost K (A u) (ρ u) := sum_nonneg fun u _ =>
    (IsCoupling.mk (hA.nonneg u) (hA.row u) fun _ => rfl).cost_nonneg hK
  linarith

end Closed

/-! ### A binary auxiliary -/

theorem rl_mix {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : rl (t * a + (1 - t) * b) b ≤ t * rl a b := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp [rl_self]
  have h2 := rl_sum_le (univ : Finset Bool) (fun i => if i then t * a else (1 - t) * b)
    (fun i => if i then t * b else (1 - t) * b)
    (fun i _ => by
      cases i
      · simpa using mul_nonneg (sub_nonneg.mpr h1) hb
      · simpa using mul_nonneg h0 ha)
    (fun i _ => by
      cases i
      · simpa using mul_nonneg (sub_nonneg.mpr h1) hb
      · simpa using mul_nonneg h0 hb)
    (fun i _ hi => by
      cases i
      · simpa using hi
      · simp only [if_true] at hi ⊢
        rw [hab ((mul_eq_zero.mp hi).resolve_left h.ne'), mul_zero])
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, rl_self, add_zero,
    rl_smul h.ne'] at h2
  rwa [show t * b + (1 - t) * b = b by ring] at h2

theorem rl_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) : a - b ≤ rl a b := by
  have := rl_lower ha hb hab one_pos
  simpa using this

theorem rl_gt_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b = 0 → a = 0) (hne : a ≠ b) :
    a - b < rl a b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h] at hne ⊢
    rw [rl_zero_left]
    have := hb.lt_of_ne hne
    linarith
  · have hb' : 0 < b := hb.lt_of_ne fun h' => h.ne' (hab h'.symm)
    have h1 := log_lt_sub_one_of_pos (div_pos hb' h) (by
      intro h'; exact hne ((div_eq_one_iff_eq h.ne').mp h').symm)
    have h2 := mul_lt_mul_of_pos_left h1 h
    have h3 : a * (b / a - 1) = b - a := by field_simp
    rw [rl, ← inv_div b a, log_inv]
    linarith

theorem table_ext {f g : Bool → Bool → ℝ} (hr : ∀ u, f u true + f u false = g u true + g u false)
    (hc : ∀ y, f true y + f false y = g true y + g false y) (h : f true true = g true true)
    (u y : Bool) : f u y = g u y := by
  have a1 := hr true; have a2 := hr false; have a3 := hc true; have a4 := hc false
  cases u <;> cases y <;> linarith

theorem exists_between {a s b : ℝ} (h1 : a ≤ s) (h2 : s ≤ b) :
    ∃ c, 0 ≤ c ∧ c ≤ 1 ∧ s = c * a + (1 - c) * b := by
  rcases (h1.trans h2).eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · have hd : 0 < b - a := by linarith
    refine ⟨(b - s) / (b - a), div_nonneg (by linarith) hd.le,
      (div_le_one hd).mpr (by linarith), ?_⟩
    field_simp
    ring

section BinaryAux

variable {p : Bool → ℝ} {W K : Bool → Bool → ℝ}

/-- For a binary auxiliary the binning exponent is not smaller than Han's. -/
theorem hanVal_le_cost (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hW : IsChan W) (hK : IsChan K)
    (hmK : ∀ y, out W p y = out K p y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hm : ∀ x y, W x y = t * K x y + (1 - t) * out W p y) {ρ : Bool → Bool → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x) (hρ1 : ∀ x, ∑ u, ρ u x = p x)
    {A : Bool → Bool → Bool → ℝ} (hA : IsShaLaw p W ρ A) :
    hanVal W K ρ ≤ ∑ u, cost K (A u) (ρ u) := by
  let ν := out W p
  have hν (y) : 0 < ν y := sum_pos (fun x _ => mul_pos (hp x) (hW.pos x y)) univ_nonempty
  have hν1 : ν true + ν false = 1 := by
    have := mass_out hW.sum p
    rw [mass, mass, hp1, Fintype.sum_bool] at this
    exact this
  let m (u : Bool) := mass (ρ u)
  have hm0 (u) : 0 ≤ m u := mass_nonneg (hρ u)
  have hm1 : m true + m false = 1 := by
    have h : ∑ u, mass (ρ u) = 1 := by
      simp only [mass]; rw [sum_comm]; simp_rw [hρ1]; exact hp1
    rwa [Fintype.sum_bool] at h
  let α (u y : Bool) : ℝ := ∑ x, A u x y
  have hα0 (u y) : 0 ≤ α u y := sum_nonneg fun x _ => hA.nonneg u x y
  have hαr (u) : α u true + α u false = m u := by
    have : ∑ y, ∑ x, A u x y = ∑ x, ρ u x := by rw [sum_comm]; simp_rw [hA.row]
    rwa [Fintype.sum_bool] at this
  have hαc (y) : α true y + α false y = ν y := by
    have := hA.col y; rwa [Fintype.sum_bool] at this
  -- the alternative and the null table of `(V, Y)`
  let β (u y : Bool) : ℝ := out K (ρ u) y
  let κ (u y : Bool) : ℝ := out W (ρ u) y
  have hκ (u y) : κ u y = t * β u y + (1 - t) * (m u * ν y) := by
    simp only [κ, β, out, m, mass]
    rw [mul_sum, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [hm x y]; ring
  have hκr (u) : κ u true + κ u false = m u := by
    have := mass_out hW.sum (ρ u); rw [mass, Fintype.sum_bool] at this; exact this
  have hκc (y) : κ true y + κ false y = ν y := by
    have : ∑ u, out W (ρ u) y = out W p y := by
      simp only [out]; rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [← sum_mul, hρ1]
    rwa [Fintype.sum_bool] at this
  have hβr (u) : β u true + β u false = m u := by
    have := mass_out hK.sum (ρ u); rw [mass, Fintype.sum_bool] at this; exact this
  -- the three deviations from independence
  let sA := α true true - m true * ν true
  let sQ := β true true - m true * ν true
  have hsP : κ true true - m true * ν true = t * sQ := by simp only [sQ]; rw [hκ]; ring
  have hαt (u y) (h : m u * ν y = 0) : α u y = 0 := by
    have h2 : m u = 0 := (mul_eq_zero.mp h).resolve_right (hν y).ne'
    have h3 := hαr u; have h4 := hα0 u true; have h5 := hα0 u false
    cases y <;> linarith
  have hsum (u) : m u * ν true + m u * ν false = m u := by rw [← mul_add, hν1, mul_one]
  have hsum' (y) : m true * ν y + m false * ν y = ν y := by rw [← add_mul, hm1, one_mul]
  -- `(V, Y)` is not farther from independence under `A` than under the null law
  have hno (θ : ℝ) (t0 : 0 ≤ θ) (t1 : θ < 1) (ht : t * sQ = θ * sA) (hsA : sA ≠ 0) : False := by
    have hκα (u y) : κ u y = θ * α u y + (1 - θ) * (m u * ν y) := by
      refine table_ext (f := κ) (g := fun u y => θ * α u y + (1 - θ) * (m u * ν y)) (fun u => ?_)
        (fun y => ?_) ?_ u y
      · linear_combination hκr u - θ * hαr u - (1 - θ) * hsum u
      · linear_combination hκc y - θ * hαc y - (1 - θ) * hsum' y
      · change κ true true = _
        have : κ true true = t * sQ + m true * ν true := by linarith
        rw [this, ht]; simp only [sA]; ring
    have hmass (u) : mass (fun y => ∑ x, A u x y) = m u := by
      rw [mass, Fintype.sum_bool]; exact hαr u
    have hIA : info (out W p) (fun u y => ∑ x, A u x y) =
        ∑ u, ∑ y, rl (α u y) (m u * ν y) := by
      simp only [info, hmass]; rfl
    have hIP : info (out W p) (fun u => out W (ρ u)) = ∑ u, ∑ y, rl (κ u y) (m u * ν y) := by
      simp only [info, mass_out hW.sum]; rfl
    have hle := hA.info_le
    rw [hIA, hIP] at hle
    have hle2 : ∑ u, ∑ y, rl (κ u y) (m u * ν y) ≤ θ * ∑ u, ∑ y, rl (α u y) (m u * ν y) := by
      rw [mul_sum]; refine sum_le_sum fun u _ => ?_
      rw [mul_sum]; refine sum_le_sum fun y _ => ?_
      rw [hκα]
      exact rl_mix (hα0 u y) (mul_nonneg (hm0 u) (hν y).le) (hαt u y) t0 t1.le
    have hpos : 0 < ∑ u, ∑ y, rl (α u y) (m u * ν y) := by
      have g (u y) := rl_ge_sub (hα0 u y) (mul_nonneg (hm0 u) (hν y).le) (hαt u y)
      have g' := rl_gt_sub (hα0 true true) (mul_nonneg (hm0 true) (hν true).le) (hαt true true)
        (sub_ne_zero.mp hsA)
      simp only [Fintype.sum_bool]
      have g1 := g true false; have g2 := g false true; have g3 := g false false
      have a1 := hαr true; have a2 := hαr false
      have e1 := hsum true; have e2 := hsum false
      linarith
    nlinarith
  obtain ⟨c, c0, c1, hc⟩ : ∃ c, 0 ≤ c ∧ c ≤ 1 ∧ t * sQ = c * sA + (1 - c) * sQ := by
    rcases lt_trichotomy sQ 0 with h | h | h
    · have q1 : sQ ≤ t * sQ := by nlinarith
      have q2 : t * sQ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 h.le
      have q3 : t * sQ ≤ sA := by
        by_contra hlt
        push Not at hlt
        have q4 : sA < 0 := hlt.trans_le q2
        exact hno (t * sQ / sA) (div_nonneg_of_nonpos q2 q4.le) ((div_lt_one_of_neg q4).mpr hlt)
          (div_mul_cancel₀ _ q4.ne).symm q4.ne
      obtain ⟨c, c0, c1, hc⟩ := exists_between q1 q3
      exact ⟨1 - c, by linarith, by linarith, by rw [hc]; ring⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [h]; ring⟩
    · have q1 : t * sQ ≤ sQ := by nlinarith
      have q2 : 0 ≤ t * sQ := mul_nonneg h0 h.le
      have q3 : sA ≤ t * sQ := by
        by_contra hlt
        push Not at hlt
        have q4 : 0 < sA := q2.trans_lt hlt
        exact hno (t * sQ / sA) (div_nonneg q2 q4.le) ((div_lt_one q4).mpr hlt)
          (div_mul_cancel₀ _ q4.ne').symm q4.ne'
      exact exists_between q3 q1
  -- move from `A` towards the alternative until the null marginal of `(V, Y)` is reached
  have hβc (y : Bool) : β true y + β false y = ν y := by
    have : ∑ u, out K (ρ u) y = out K p y := by
      simp only [out]; rw [sum_comm]
      exact sum_congr rfl fun x _ => by rw [← sum_mul, hρ1]
    rw [Fintype.sum_bool, ← hmK] at this
    exact this
  have hκ' (u y) : κ u y = c * α u y + (1 - c) * β u y := by
    refine table_ext (f := κ) (g := fun u y => c * α u y + (1 - c) * β u y) (fun u => ?_)
      (fun y => ?_) ?_ u y
    · linear_combination hκr u - c * hαr u - (1 - c) * hβr u
    · linear_combination hκc y - c * hαc y - (1 - c) * hβc y
    · have e1 : κ true true = t * sQ + m true * ν true := by linarith
      change κ true true = c * α true true + (1 - c) * β true true
      rw [e1, hc]; simp only [sA, sQ]; ring
  refine sum_le_sum fun u _ => ?_
  have hAu : IsCoupling (A u) (ρ u) (α u) := ⟨hA.nonneg u, hA.row u, fun _ => rfl⟩
  have hB : IsCoupling (fun x y => c * A u x y + (1 - c) * (ρ u x * K x y)) (ρ u)
      (out W (ρ u)) := by
    refine ⟨fun x y => add_nonneg (mul_nonneg c0 (hA.nonneg u x y))
      (mul_nonneg (by linarith) (mul_nonneg (hρ u x) (hK.pos x y).le)), fun x => ?_, fun y => ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hA.row, hK.sum]; ring
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum]; exact (hκ' u y).symm
  refine (otc_le hK hB).trans ?_
  have h2 : cost K (fun x y => c * A u x y + (1 - c) * (ρ u x * K x y)) (ρ u) ≤
      c * cost K (A u) (ρ u) := by
    simp only [cost]
    rw [mul_sum]; refine sum_le_sum fun x _ => ?_
    rw [mul_sum]; refine sum_le_sum fun y _ => ?_
    exact rl_mix (hA.nonneg u x y) (mul_nonneg (hρ u x) (hK.pos x y).le) (hAu.ac hK.pos x y) c0 c1
  exact h2.trans (mul_le_of_le_one_left (hAu.cost_nonneg hK) c1)

end BinaryAux

/-! ### Every auxiliary of a binary source is a mixture of binary ones -/

section Split

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The pairing of letters with positive weights `f` and letters with negative weights `-g`. -/
theorem sum_pairs_smul {ι : Type*} (S T : Finset ι) (f g : ι → ℝ) {s : ℝ} (hs : s ≠ 0)
    (hf : ∑ i ∈ S, f i = s) (hg : ∑ j ∈ T, g j = s) (F : ι → V) :
    ∑ z ∈ S ×ˢ T, s⁻¹ • (g z.2 • F z.1 + f z.1 • F z.2) = ∑ i ∈ S, F i + ∑ j ∈ T, F j := by
  rw [sum_product]
  simp only [smul_add, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [← smul_sum, ← sum_smul, hg, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← smul_sum, ← sum_smul, hf, smul_smul, inv_mul_cancel₀ hs, one_smul]

/-- Split a sum by the sign of `D`. -/
theorem sum_sign_split {U E : Type*} [Fintype U] [AddCommMonoid E] (D : U → ℝ) (F : U → E) :
    ∑ u, F u = (∑ u with 0 < D u, F u + ∑ u with D u < 0, F u) + ∑ u with D u = 0, F u := by
  classical
  have h1 := sum_filter_add_sum_filter_not univ (fun u => 0 < D u) F
  have h3 := sum_filter_add_sum_filter_not (univ.filter fun u => ¬0 < D u) (fun u => D u < 0) F
  rw [filter_filter, filter_filter] at h3
  have e1 : (univ.filter fun u => ¬0 < D u ∧ D u < 0) = univ.filter fun u => D u < 0 := by
    ext u; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.not_gt, h⟩⟩
  have e2 : (univ.filter fun u => ¬0 < D u ∧ ¬D u < 0) = univ.filter fun u => D u = 0 := by
    ext u; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => le_antisymm (not_lt.mp h.1) (not_lt.mp h.2), fun h => by simp [h]⟩
  rw [e1, e2] at h3
  rw [← h1, ← h3, add_assoc]

/-- **Splitting.** A convex set that contains the value of every pair of posteriors with sum `p`
contains the value of every finite family of posteriors with sum `p`. -/
theorem split_mem {C : Set V} (hC : Convex ℝ C) {φ : (Bool → ℝ) → V}
    (hom : ∀ (c : ℝ) (μ : Bool → ℝ), 0 ≤ c → (∀ x, 0 ≤ μ x) → φ (fun x => c * μ x) = c • φ μ)
    {p : Bool → ℝ} (hp : ∀ x, 0 < p x)
    (h2 : ∀ μ ν : Bool → ℝ, (∀ x, 0 ≤ μ x) → (∀ x, 0 ≤ ν x) → (∀ x, μ x + ν x = p x) →
      φ μ + φ ν ∈ C) {U : Type*} [Fintype U] {ρ : U → Bool → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x)
    (hρ1 : ∀ x, ∑ u, ρ u x = p x) : ∑ u, φ (ρ u) ∈ C := by
  classical
  have pt := hp true; have pf := hp false
  let D (u : U) : ℝ := ρ u true * p false - ρ u false * p true
  have hD : ∑ u, D u = 0 := by
    simp only [D, sum_sub_distrib, ← sum_mul, hρ1]; ring
  let S : Finset U := univ.filter fun u => 0 < D u
  let T : Finset U := univ.filter fun u => D u < 0
  let Z : Finset U := univ.filter fun u => D u = 0
  let s := ∑ u ∈ S, D u
  have hsT : ∑ u ∈ T, -D u = s := by
    have h := sum_sign_split D D
    change ∑ u, D u = (∑ u ∈ S, D u + ∑ u ∈ T, D u) + ∑ u ∈ Z, D u at h
    have h0 : ∑ u ∈ Z, D u = 0 := sum_eq_zero fun u hu => (mem_filter.mp hu).2
    rw [hD, h0] at h
    rw [sum_neg_distrib]; simp only [s]; linarith
  -- the pairs and the constant letters
  have hzero : φ (fun _ => 0) = 0 := by
    have := hom 0 p le_rfl fun x => (hp x).le
    simpa using this
  have hpC : φ p ∈ C := by
    have := h2 p (fun _ => 0) (fun x => (hp x).le) (fun _ => le_rfl) fun x => add_zero _
    rwa [hzero, add_zero] at this
  let k (z : U × U) : ℝ := (-D z.2 * ρ z.1 true + D z.1 * ρ z.2 true) / p true
  have hφZ (u : U) (hu : u ∈ Z) : φ (ρ u) = (ρ u true / p true) • φ p := by
    have h0 : D u = 0 := (mem_filter.mp hu).2
    rw [← hom _ _ (div_nonneg (hρ u true) pt.le) fun x => (hp x).le]
    congr 1
    funext x
    cases x
    · rw [div_mul_eq_mul_div, eq_div_iff pt.ne']; simp only [D] at h0; linarith
    · rw [div_mul_cancel₀ _ pt.ne']
  have hkpos (z : U × U) (hz : z ∈ S ×ˢ T) : 0 < k z := by
    obtain ⟨z1, z2⟩ := mem_product.mp hz
    have d1 : 0 < D z.1 := (mem_filter.mp z1).2
    have d2 : D z.2 < 0 := (mem_filter.mp z2).2
    have r1 : 0 < ρ z.1 true := by
      refine (hρ z.1 true).lt_of_ne fun h => ?_
      simp only [D] at d1
      rw [← h] at d1
      have := mul_nonneg (hρ z.1 false) pt.le
      linarith
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith) r1)
      (mul_nonneg d1.le (hρ _ _))) pt
  let g (z : U × U) : V := φ (fun x => (-D z.2 / k z) * ρ z.1 x) + φ (fun x => (D z.1 / k z) * ρ z.2 x)
  have hg (z : U × U) (hz : z ∈ S ×ˢ T) : g z ∈ C ∧
      k z • g z = -D z.2 • φ (ρ z.1) + D z.1 • φ (ρ z.2) := by
    obtain ⟨z1, z2⟩ := mem_product.mp hz
    have d1 : 0 < D z.1 := (mem_filter.mp z1).2
    have d2 : D z.2 < 0 := (mem_filter.mp z2).2
    have kp := hkpos z hz
    have c1 : 0 ≤ -D z.2 / k z := div_nonneg (by linarith) kp.le
    have c2 : 0 ≤ D z.1 / k z := div_nonneg d1.le kp.le
    refine ⟨h2 _ _ (fun x => mul_nonneg c1 (hρ _ _)) (fun x => mul_nonneg c2 (hρ _ _)) fun x => ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff kp.ne']
      cases x
      · simp only [k]
        rw [mul_div_assoc', eq_div_iff pt.ne']
        simp only [D]; ring
      · simp only [k]; rw [mul_div_cancel₀ _ pt.ne']
    · simp only [g]
      rw [hom _ _ c1 (hρ _), hom _ _ c2 (hρ _), smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ kp.ne', mul_div_cancel₀ _ kp.ne']
  rcases eq_or_ne s 0 with hs | hs
  · -- no letter carries information
    have hS : S = ∅ := by
      by_contra hne
      have : 0 < s := sum_pos (fun u hu => (mem_filter.mp hu).2) (nonempty_iff_ne_empty.mpr hne)
      exact this.ne' hs
    have hT : T = ∅ := by
      by_contra hne
      have : 0 < ∑ u ∈ T, -D u := sum_pos (fun u hu => by
        have := (mem_filter.mp hu).2; linarith) (nonempty_iff_ne_empty.mpr hne)
      rw [hsT, hs] at this; exact lt_irrefl _ this
    have hw : ∑ u ∈ Z, ρ u true / p true = 1 := by
      have : ∑ u, ρ u true = (∑ u ∈ S, ρ u true + ∑ u ∈ T, ρ u true) + ∑ u ∈ Z, ρ u true :=
        sum_sign_split D _
      rw [hρ1, hS, hT] at this
      rw [← sum_div, div_eq_one_iff_eq pt.ne', this]; simp
    have hs2 : ∑ u, φ (ρ u) = (∑ u ∈ S, φ (ρ u) + ∑ u ∈ T, φ (ρ u)) + ∑ u ∈ Z, φ (ρ u) :=
      sum_sign_split D _
    rw [hs2, hS, hT, sum_empty, zero_add, zero_add, sum_congr rfl hφZ, ← sum_smul,
      hw, one_smul]
    exact hpC
  · have hs0 : 0 < s := (sum_nonneg fun u hu => (mem_filter.mp hu).2.le).lt_of_ne hs.symm
    have hpair (F : U → V) := sum_pairs_smul S T D (fun u => -D u) hs rfl hsT F
    have hpair' (F : U → ℝ) := sum_pairs_smul S T D (fun u => -D u) hs rfl hsT F
    let w : (U × U) ⊕ U → ℝ := Sum.elim (fun z => s⁻¹ * k z) fun u => ρ u true / p true
    let v : (U × U) ⊕ U → V := Sum.elim g fun _ => φ p
    have key := hC.sum_mem (t := (S ×ˢ T).disjSum Z) (w := w) (z := v) (fun i hi => ?_) ?_
      fun i hi => ?_
    · rw [sum_disjSum] at key
      convert key using 1
      have hs2 : ∑ u, φ (ρ u) = (∑ u ∈ S, φ (ρ u) + ∑ u ∈ T, φ (ρ u)) + ∑ u ∈ Z, φ (ρ u) :=
        sum_sign_split D _
      rw [hs2, ← hpair fun u => φ (ρ u)]
      congr 1
      · refine sum_congr rfl fun z hz => ?_
        simp only [w, v, Sum.elim_inl]
        rw [mul_smul, (hg z hz).2]
      · exact sum_congr rfl fun u hu => by simp only [w, v, Sum.elim_inr]; exact hφZ u hu
    · rcases i with z | u
      · have hz : z ∈ S ×ˢ T := by simpa using hi
        exact mul_nonneg (inv_nonneg.mpr hs0.le) (hkpos z hz).le
      · exact div_nonneg (hρ u true) pt.le
    · rw [sum_disjSum]
      simp only [w, Sum.elim_inl, Sum.elim_inr]
      have h3 := hpair' fun u => ρ u true / p true
      have h4 : ∑ u, ρ u true / p true = (∑ u ∈ S, ρ u true / p true +
          ∑ u ∈ T, ρ u true / p true) + ∑ u ∈ Z, ρ u true / p true := sum_sign_split D _
      rw [← sum_div, hρ1, div_self pt.ne'] at h4
      rw [h4, ← h3]
      congr 1
      refine sum_congr rfl fun z _ => ?_
      simp only [k, smul_eq_mul]
      ring
    · rcases i with z | u
      · have hz : z ∈ S ×ˢ T := by simpa using hi
        exact (hg z hz).1
      · exact hpC

end Split

/-! ### Achievability -/

theorem condInfo_nonneg {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] {p : X → ℝ}
    {W : X → Y → ℝ} (hW : IsChan W) (hp : ∀ x, 0 < p x) {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x) :
    0 ≤ condInfo p W ρ := sub_nonneg.mpr (info_out_le hW hp hρ)

/-- The contribution of one posterior to the conditional information and to Han's exponent. -/
def piece (p : Bool → ℝ) (W K : Bool → Bool → ℝ) (μ : Bool → ℝ) : ℝ × ℝ :=
  (∑ x, rl (μ x) (mass μ * p x) - ∑ y, rl (out W μ y) (mass (out W μ) * out W p y),
    otc K μ (out W μ))

theorem sum_piece {p : Bool → ℝ} {W K : Bool → Bool → ℝ} {U : Type} [Fintype U]
    (ρ : U → Bool → ℝ) : ∑ u, piece p W K (ρ u) = (condInfo p W ρ, hanVal W K ρ) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]; simp only [piece, condInfo, info, sum_sub_distrib]
  · rw [Prod.snd_sum]; rfl

theorem piece_smul {p : Bool → ℝ} {W K : Bool → Bool → ℝ} (hW : IsChan W) (hK : IsChan K) (c : ℝ)
    (μ : Bool → ℝ) (hc : 0 ≤ c) (hμ : ∀ x, 0 ≤ μ x) :
    piece p W K (fun x => c * μ x) = c • piece p W K μ := by
  have h1 : out W (fun x => c * μ x) = fun y => c * out W μ y := by
    funext y; simp only [out, mul_sum, mul_assoc]
  have h2 {Z : Type} [Fintype Z] (f : Z → ℝ) : mass (fun z => c * f z) = c * mass f := by
    simp only [mass, mul_sum]
  have h3 (a b : ℝ) : rl (c * a) (c * b) = c * rl a b := by
    rcases eq_or_ne c 0 with h | h
    · simp [h]
    · exact rl_smul h a b
  refine Prod.ext ?_ ?_
  · simp only [piece, h1, h2, mul_assoc, h3, ← mul_sum, ← mul_sub, Prod.smul_fst, smul_eq_mul]
  · simp only [piece, h1, Prod.smul_snd, smul_eq_mul]
    exact otc_smul hK ⟨_, isCoupling_out (fun i o => (hW.pos i o).le) hW.sum hμ⟩ hc

/-- **Achievability with a stronger alternative.** Let the hypotheses have the same marginals, and
let the null channel be a mixture of the alternative channel and the null output law. Then every
value of Han's exponent with `I(V;X|Y) ≤ R` is achievable at the rate `R`. -/
theorem binaryStronger (hHan : HanFinite) (hSha : ShaLowerBound) {p : Bool → ℝ}
    {W K : Bool → Bool → ℝ} (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1) (hW : IsChan W)
    (hK : IsChan K) (hmK : ∀ y, out W p y = out K p y) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hm : ∀ x y, W x y = t * K x y + (1 - t) * out W p y) {e r R : ℝ} (h : RegC p W K e r)
    (hR : 0 < R) (hr : r ≤ R) : DetAchievable (srcLaw p W) (srcLaw p K) R e := by
  have iP := isProbabilityMeasure_srcLaw hp hp1 hW
  have iQ := isProbabilityMeasure_srcLaw hp hp1 hK
  let C : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧
    ∀ δ : ℝ, 0 < δ → DetAchievable (srcLaw p W) (srcLaw p K) (z.1 + δ) z.2}
  have hC : Convex ℝ C := by
    intro z hz w hw a b ha hb hab
    refine ⟨add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hw.1), fun δ hδ => ?_⟩
    have h2 := convex_achievable (srcLaw p W) (srcLaw p K)
      (show (z.1 + δ, z.2) ∈ {z : ℝ × ℝ | 0 ≤ z.1 ∧ DetAchievable (srcLaw p W) (srcLaw p K) z.1 z.2}
        from ⟨add_nonneg hz.1 hδ.le, hz.2 δ hδ⟩)
      (show (w.1 + δ, w.2) ∈ {z : ℝ × ℝ | 0 ≤ z.1 ∧ DetAchievable (srcLaw p W) (srcLaw p K) z.1 z.2}
        from ⟨add_nonneg hw.1 hδ.le, hw.2 δ hδ⟩) ha hb hab
    have h3 := h2.2
    have e1 : a * (z.1 + δ) + b * (w.1 + δ) = a * z.1 + b * w.1 + δ := by
      linear_combination δ * hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, e1] at h3
    exact h3
  have h2 (μ ν : Bool → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (hs : ∀ x, μ x + ν x = p x) :
      piece p W K μ + piece p W K ν ∈ C := by
    let ρ (u : Bool) : Bool → ℝ := if u then μ else ν
    have r0 (u x) : 0 ≤ ρ u x := by cases u <;> simp [ρ, hμ, hν]
    have r1 (x) : ∑ u, ρ u x = p x := by simp [ρ, hs]
    have e1 := sum_piece (p := p) (W := W) (K := K) ρ
    rw [Fintype.sum_bool] at e1
    change piece p W K (ρ true) + piece p W K (ρ false) ∈ C
    rw [e1]
    refine ⟨condInfo_nonneg hW hp r0, fun δ hδ => ?_⟩
    refine hSha.closed hHan hp hp1 hW hK r0 r1
      (add_pos_of_nonneg_of_pos (condInfo_nonneg hW hp r0) hδ) (by simpa using hδ.le) le_rfl
      fun A hA => ?_
    have := hanVal_le_cost hp hp1 hW hK hmK h0 h1 hm r0 r1 hA
    change hanVal W K ρ ≤ _ + (condInfo p W ρ + δ - condInfo p W ρ)
    linarith
  obtain ⟨-, -, U, hU, ρ, r0, r1, h3, h4⟩ := h
  have h5 := split_mem hC (fun c μ hc hμ => piece_smul (p := p) hW hK c μ hc hμ) hp h2 r0 r1
  rw [sum_piece] at h5
  have h6 : condInfo p W ρ ≤ r := h4
  refine DetAchievable.of_forall_rate hR fun R' hR' => ?_
  have h7 := h5.2 (R' - condInfo p W ρ) (by linarith)
  rw [add_sub_cancel] at h7
  exact h7.mono_exp h3

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
