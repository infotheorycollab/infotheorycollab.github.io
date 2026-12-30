import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.DualityCor
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Exponents

/-! Theorem 4, Parts 1 and 2: two-bit XOR and AND.

* Every `f : {0,1}² → {0,1}` has `E^{Bob}_f(r) ≤ (1 - r)_+` and `E^{Both}_f(r) ≤ (1 - r/2)_+`
  (convexity of `E_f` between `r = 0` and the vanishing rate `log|𝒳|`, resp. `log|𝒳| + log|𝒴|`).
* XOR: `E^{Bob} = (1 - r)_+`, `Φ^{Both}(1/2) = 1`, `E^{Both} = (1 - r/2)_+`.
* AND: `E^{Bob} = (1 - r)_+`, `Φ^{Both}(1/2) = log₂ φ` attained at `μ*`, and
  `max{1 - r, log₂ φ - r/2, 0} ≤ E^{Both}_{AND}(r) ≤ (1 - r/2)_+`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

lemma log2_two_cdpd : log2 (2 : ℝ) = 1 := by
  unfold log2; exact div_self (Real.log_pos one_lt_two).ne'

lemma rBound_bool_bob : rBound Bool Bool .bobOnly = 1 := by
  show log2 (Fintype.card Bool : ℝ) = 1
  simp only [Fintype.card_bool, Nat.cast_ofNat]; exact log2_two_cdpd

lemma rBound_bool_both : rBound Bool Bool .bothLocal = 2 := by
  show log2 (Fintype.card Bool : ℝ) + log2 (Fintype.card Bool : ℝ) = 2
  simp only [Fintype.card_bool, Nat.cast_ofNat, log2_two_cdpd]; norm_num

variable (f : Bool → Bool → Bool)

/-- `E^{Bob}_f(r) ≤ (1 - r)_+` for every `f` on `{0,1}²`. -/
theorem Ef_bob_le_bool {r : ℝ} (hr : 0 ≤ r) : Ef f .bobOnly r ≤ max (1 - r) 0 := by
  rcases le_or_gt 1 r with h1 | h1
  · rw [Ef_eq_zero_of_ge f .bobOnly (by rw [rBound_bool_bob]; exact h1)]; exact le_max_right _ _
  · have hc := (Ef_convex f .bobOnly).2 (Set.mem_Ici.mpr (le_refl (0:ℝ)))
      (Set.mem_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1)) (show 0 ≤ 1 - r by linarith) hr (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    rw [Ef_eq_zero_of_ge f .bobOnly (r := 1) (by rw [rBound_bool_bob])] at hc
    have := Ef_le_one f .bobOnly (le_refl (0 : ℝ))
    refine le_trans hc (le_trans ?_ (le_max_left _ _))
    nlinarith

/-- `E^{Both}_f(r) ≤ (1 - r/2)_+` for every `f` on `{0,1}²`. -/
theorem Ef_both_le_bool {r : ℝ} (hr : 0 ≤ r) : Ef f .bothLocal r ≤ max (1 - r / 2) 0 := by
  rcases le_or_gt 2 r with h1 | h1
  · rw [Ef_eq_zero_of_ge f .bothLocal (by rw [rBound_bool_both]; exact h1)]
    exact le_max_right _ _
  · have hc := (Ef_convex f .bothLocal).2 (Set.mem_Ici.mpr (le_refl (0:ℝ)))
      (Set.mem_Ici.mpr (zero_le_two : (0:ℝ) ≤ 2)) (show 0 ≤ 1 - r / 2 by linarith)
      (show 0 ≤ r / 2 by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hc
    rw [show r / 2 * 2 = r by ring,
      Ef_eq_zero_of_ge f .bothLocal (r := 2) (by rw [rBound_bool_both])] at hc
    have := Ef_le_one f .bothLocal (le_refl (0 : ℝ))
    refine le_trans hc (le_trans ?_ (le_max_left _ _))
    nlinarith

/-- Lower bound from the dual: `E_f(r) ≥ max{Φ_f(λ) - λ r, 0}`. -/
lemma Ef_ge_dual (c : OutConv) {lam r : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 ≤ r) :
    max (Phi f c lam - lam * r) 0 ≤ Ef f c r :=
  max_le (Phi_sub_le_Ef f c h0 h1 hr) (Ef_nonneg f c hr)

/-- If `f` depends on `x`, then `E^{Bob}_f(r) = (1 - r)_+` on `{0,1}²`. -/
theorem Ef_bob_bool_of_dep (h : ∃ x₀ x₁ y₀, f x₀ y₀ ≠ f x₁ y₀) {r : ℝ} (hr : 0 ≤ r) :
    Ef f .bobOnly r = max (1 - r) 0 := by
  refine le_antisymm (Ef_bob_le_bool f hr) ?_
  have := Ef_ge_dual f .bobOnly zero_le_one le_rfl hr
  rw [← Ef_zero_eq_Phi_one, Ef_zero_bob_of_dep f h, one_mul] at this
  exact this

/-! ### Two-bit XOR -/

/-- `XOR(x, y) = x ⊕ y`. -/
def xorB : Bool → Bool → Bool := fun x y => xor x y

/-- `AND(x, y) = x ∧ y`. -/
def andB : Bool → Bool → Bool := fun x y => x && y

/-- The uniform law on `{0,1}²` as a product. -/
def unif2 : ProbDist (Bool × Bool) :=
  (bern (1 / 2) (by norm_num) (by norm_num)).prod (bern (1 / 2) (by norm_num) (by norm_num))

lemma unif2_ent_id : ent unif2 (fun x : Bool × Bool => (x.1, x.2)) = 2 := by
  unfold unif2
  rw [ent_label_mixture (bern (1 / 2) (by norm_num) (by norm_num))
    (bern (1 / 2) (by norm_num) (by norm_num)) (fun _ ω => ω)]
  have : ent (bern (1 / 2) (by norm_num) (by norm_num)) (fun ω => ω) = 1 := by
    unfold ent; rw [show (fun ω : Bool => ω) = id from rfl, map_id_cdpd]; exact bern_half_ent
  simp_rw [this, mul_one, (bern _ _ _).sum_one, bern_half_ent]
  norm_num

lemma HFY_xor_unif : HFY xorB unif2 = 1 := by
  unfold HFY
  rw [condEntropy_map]
  have e1 : ent unif2 (fun xy : Bool × Bool => (xorB xy.1 xy.2, xy.2)) =
      ent unif2 (fun x : Bool × Bool => (x.1, x.2)) :=
    ent_congr _ _ _ (fun q => (xor q.1 q.2, q.2)) (fun q => (xor q.1 q.2, q.2)) (fun _ => rfl)
      (fun xy => by rcases xy with ⟨_ | _, _ | _⟩ <;> rfl)
  have e2 : ent unif2 (fun xy : Bool × Bool => xy.2) = 1 := by
    refine (ent_prod_snd (bern (1 / 2) (by norm_num) (by norm_num))
      (bern (1 / 2) (by norm_num) (by norm_num)) (fun ω : Bool => ω)).trans ?_
    unfold ent; rw [show (fun ω : Bool => ω) = id from rfl, map_id_cdpd]
    exact bern_half_ent
  rw [e1, e2, unif2_ent_id]; norm_num

lemma HFX_xor_unif : HFX xorB unif2 = 1 := by
  unfold HFX
  rw [condEntropy_map]
  have e1 : ent unif2 (fun xy : Bool × Bool => (xorB xy.1 xy.2, xy.1)) =
      ent unif2 (fun x : Bool × Bool => (x.1, x.2)) :=
    ent_congr _ _ _ (fun q => (xor q.1 q.2, q.1)) (fun q => (q.2, xor q.1 q.2)) (fun _ => rfl)
      (fun xy => by rcases xy with ⟨_ | _, _ | _⟩ <;> rfl)
  have e2 : ent unif2 (fun xy : Bool × Bool => xy.1) = 1 := by
    refine (ent_prod_fst (bern (1 / 2) (by norm_num) (by norm_num))
      (bern (1 / 2) (by norm_num) (by norm_num)) (fun ω : Bool => ω)).trans ?_
    unfold ent; rw [show (fun ω : Bool => ω) = id from rfl, map_id_cdpd]
    exact bern_half_ent
  rw [e1, e2, unif2_ent_id]; norm_num

/-- **Theorem 4, Part 1.** `E^{Bob}_{XOR}(r) = (1 - r)_+`. -/
theorem xor_bob {r : ℝ} (hr : 0 ≤ r) : Ef xorB .bobOnly r = max (1 - r) 0 :=
  Ef_bob_bool_of_dep xorB ⟨false, true, false, by decide⟩ hr

/-- **Theorem 4, Part 1.** `Φ^{Both}_{XOR}(1/2) = 1`. -/
theorem xor_phi_half : Phi xorB .bothLocal (1 / 2) = 1 := by
  apply le_antisymm (Phi_le_one xorB _ (by norm_num) (by norm_num))
  rw [phi_half_both]
  have hbdd : BddAbove (Set.range fun μ : ProbDist (Bool × Bool) =>
      (1 / 2 : ℝ) * (HFY xorB μ + HFX xorB μ)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨μ, rfl⟩
    show (1 / 2 : ℝ) * (HFY xorB μ + HFX xorB μ) ≤ 1
    rw [← phiMu_half_both]
    exact PhiMu_le_one xorB _ μ (by norm_num) (by norm_num)
  refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨unif2, rfl⟩)
  simp only [HFY_xor_unif, HFX_xor_unif]; norm_num

/-- **Theorem 4, Part 1.** `E^{Both}_{XOR}(r) = (1 - r/2)_+`. -/
theorem xor_both {r : ℝ} (hr : 0 ≤ r) : Ef xorB .bothLocal r = max (1 - r / 2) 0 := by
  refine le_antisymm (Ef_both_le_bool xorB hr) ?_
  have := Ef_ge_dual xorB .bothLocal (lam := 1 / 2) (by norm_num) (by norm_num) hr
  rw [xor_phi_half] at this
  convert this using 2; ring

/-! ### Two-bit AND -/

/-- `H(A | B)` for a law on `{0,1}²`. -/
lemma condEntropy_bool (ν : ProbDist (Bool × Bool)) :
    condEntropy ν =
      (negPLogP (ν.pmf (false, false)) + negPLogP (ν.pmf (true, false))
        - negPLogP (ν.pmf (false, false) + ν.pmf (true, false))) +
      (negPLogP (ν.pmf (false, true)) + negPLogP (ν.pmf (true, true))
        - negPLogP (ν.pmf (false, true) + ν.pmf (true, true))) := by
  unfold condEntropy shannonEntropy ProbDist.snd
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring_nf

/-- `(x + y) H₂(x / (x + y)) = η(x) + η(y) - η(x + y)`. -/
lemma slice_identity {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) * binaryEntropy (x / (x + y)) = negPLogP x + negPLogP y - negPLogP (x + y) := by
  rcases (add_nonneg hx hy).eq_or_lt with hs | hs
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0; simp [negPLogP]
  set s := x + y with hsdef
  have h1 : 1 - x / s = y / s := by field_simp; linarith
  have ex : negPLogP x = s * negPLogP (x / s) + (x / s) * negPLogP s := by
    rw [← InfoTheory.PaperProofs.CommunicationDirectProductDuality.negPLogP_mul
      (div_nonneg hx hs.le) hs.le]
    congr 1; field_simp
  have ey : negPLogP y = s * negPLogP (y / s) + (y / s) * negPLogP s := by
    rw [← InfoTheory.PaperProofs.CommunicationDirectProductDuality.negPLogP_mul
      (div_nonneg hy hs.le) hs.le]
    congr 1; field_simp
  have hsum : x / s * negPLogP s + y / s * negPLogP s = negPLogP s := by
    rw [← add_mul, ← add_div, ← hsdef, div_self hs.ne', one_mul]
  unfold binaryEntropy
  rw [h1, ex, ey]
  linarith

lemma HFY_and (μ : ProbDist (Bool × Bool)) :
    HFY andB μ = (μ.pmf (true, true) + μ.pmf (false, true)) *
      binaryEntropy (μ.pmf (true, true) / (μ.pmf (true, true) + μ.pmf (false, true))) := by
  unfold HFY
  rw [condEntropy_bool, slice_identity (μ.nonneg _) (μ.nonneg _)]
  simp [ProbDist.map, Fintype.sum_prod_type, andB, negPLogP_zero]
  ring_nf

lemma HFX_and (μ : ProbDist (Bool × Bool)) :
    HFX andB μ = (μ.pmf (true, true) + μ.pmf (true, false)) *
      binaryEntropy (μ.pmf (true, true) / (μ.pmf (true, true) + μ.pmf (true, false))) := by
  unfold HFX
  rw [condEntropy_bool, slice_identity (μ.nonneg _) (μ.nonneg _)]
  simp [ProbDist.map, Fintype.sum_prod_type, andB, negPLogP_zero]
  ring_nf

/-- The optimizer `μ*(0,0) = 0`, `μ*(0,1) = μ*(1,0) = (5 - √5)/10`, `μ*(1,1) = 1/√5`. -/
def muStar : ProbDist (Bool × Bool) where
  pmf := fun xy => match xy with
    | (false, false) => 0
    | (false, true) => (5 - Real.sqrt 5) / 10
    | (true, false) => (5 - Real.sqrt 5) / 10
    | (true, true) => 1 / Real.sqrt 5
  nonneg := by
    have h5 : Real.sqrt 5 ≤ 5 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rintro ⟨_ | _, _ | _⟩ <;> simp <;> first | positivity | linarith
  sum_one := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    field_simp
    nlinarith

/-- **Theorem 4, Part 2 (`eq:and-phi`).** `Φ^{Both}_{AND}(1/2) = log₂ φ`. -/
theorem and_phi_half : Phi andB .bothLocal (1 / 2) = log2 goldenRatio' := by
  rw [phi_half_both]
  apply le_antisymm
  · refine csSup_le (range_mu_nonempty _) ?_
    rintro _ ⟨μ, rfl⟩
    have hsum : μ.pmf (false, true) + μ.pmf (true, false) + μ.pmf (true, true) +
        μ.pmf (false, false) = 1 := by
      have := μ.sum_one
      rw [Fintype.sum_prod_type] at this
      simp only [Fintype.sum_bool] at this
      linarith
    have := and_half_objective_le (μ.nonneg (false, true)) (μ.nonneg (true, false))
      (μ.nonneg (true, true)) (μ.nonneg (false, false)) hsum
    show (1 / 2 : ℝ) * (HFY andB μ + HFX andB μ) ≤ _
    rw [HFY_and, HFX_and]
    linarith
  · have hbdd : BddAbove (Set.range fun μ : ProbDist (Bool × Bool) =>
        (1 / 2 : ℝ) * (HFY andB μ + HFX andB μ)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨μ, rfl⟩
      show (1 / 2 : ℝ) * (HFY andB μ + HFX andB μ) ≤ 1
      rw [← phiMu_half_both]
      exact PhiMu_le_one andB _ μ (by norm_num) (by norm_num)
    refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨muStar, rfl⟩)
    show log2 goldenRatio' = (1 / 2 : ℝ) * (HFY andB muStar + HFX andB muStar)
    rw [HFY_and, HFX_and, ← and_half_objective_attained]
    simp only [muStar]
    ring

/-- `μ*` attains `Φ^{Both}_{AND}(1/2)`: `½(H(F|Y) + H(F|X)) = log₂ φ` at `μ*`. -/
theorem and_muStar_attains :
    (1 / 2 : ℝ) * (HFY andB muStar + HFX andB muStar) = log2 goldenRatio' := by
  rw [HFY_and, HFX_and, ← and_half_objective_attained]
  simp only [muStar]
  ring

/-- **Theorem 4, Part 2.** `E^{Bob}_{AND}(r) = (1 - r)_+`. -/
theorem and_bob {r : ℝ} (hr : 0 ≤ r) : Ef andB .bobOnly r = max (1 - r) 0 :=
  Ef_bob_bool_of_dep andB ⟨false, true, true, by decide⟩ hr

/-- **Theorem 4, Part 2 (`eq:and-bracket`).**
`max{1 - r, log₂ φ - r/2, 0} ≤ E^{Both}_{AND}(r) ≤ (1 - r/2)_+`. -/
theorem and_both_bracket {r : ℝ} (hr : 0 ≤ r) :
    max (max (1 - r) (log2 goldenRatio' - r / 2)) 0 ≤ Ef andB .bothLocal r ∧
      Ef andB .bothLocal r ≤ max (1 - r / 2) 0 := by
  refine ⟨?_, Ef_both_le_bool andB hr⟩
  have h1 := Ef_ge_dual andB .bothLocal zero_le_one le_rfl hr
  rw [← Ef_zero_eq_Phi_one, Ef_zero_both_of_nonconst andB ⟨true, true, false, false, by decide⟩,
    one_mul] at h1
  have h2 := Ef_ge_dual andB .bothLocal (lam := 1 / 2) (by norm_num) (by norm_num) hr
  rw [and_phi_half] at h2
  refine max_le (max_le ?_ ?_) (Ef_nonneg _ _ hr)
  · exact le_trans (le_max_left _ _) h1
  · refine le_trans (le_of_eq (by ring)) (le_trans (le_max_left _ _) h2)

/-- `log₂ φ > 1/2` (so `E^{Both}_{AND}(1) > 0 = E^{Bob}_{AND}(1)`). -/
theorem log2_phi_gt_half : (1 / 2 : ℝ) < log2 goldenRatio' := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hφ : Real.sqrt 2 < goldenRatio' := by
    unfold goldenRatio'
    have h2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : (2 : ℝ) < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlog : Real.log (Real.sqrt 2) < Real.log goldenRatio' :=
    Real.log_lt_log (Real.sqrt_pos.mpr (by norm_num)) hφ
  rw [Real.log_sqrt (by norm_num)] at hlog
  unfold log2
  rw [lt_div_iff₀ (Real.log_pos one_lt_two)]
  linarith

/-- `E^{Both}_{AND}(1) ≥ log₂ φ - 1/2 > 0`, while `E^{Bob}_{AND}(1) = 0`. -/
theorem and_rate_one :
    log2 goldenRatio' - 1 / 2 ≤ Ef andB .bothLocal 1 ∧ 0 < log2 goldenRatio' - 1 / 2 ∧
      Ef andB .bobOnly 1 = 0 := by
  refine ⟨le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (and_both_bracket zero_le_one).1), by linarith [log2_phi_gt_half], ?_⟩
  rw [and_bob zero_le_one]; simp

/-- `r_0^{Both}(AND) ≥ 2 log₂ φ`. -/
theorem and_r0_ge : 2 * log2 goldenRatio' ≤ r0 andB .bothLocal := by
  rw [(r0_formula andB .bothLocal).1]
  refine le_trans (le_of_eq ?_) (le_csSup (ratio_bdd andB .bothLocal) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
  show 2 * log2 goldenRatio' = Phi andB .bothLocal (1 / 2) / (1 / 2)
  rw [and_phi_half]; ring

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
