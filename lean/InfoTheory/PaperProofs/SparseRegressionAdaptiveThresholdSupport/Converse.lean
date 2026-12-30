import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Dyadic
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Rounds

/-! Definition 1 and Theorem 2(b): no oracle-batch monotone screening sequence reaches `⌈ka⌉` true
selections when `c > c_*`. -/

open MeasureTheory Real Filter Finset
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

/-- Definition 1: a finite strictly increasing chain `∅ = A₀ ⊊ A₁ ⊊ ⋯ ⊊ A_R` in which every newly added
coordinate passes the screening test against the current nonzero residual. The choice of the new
coordinates is otherwise arbitrary. -/
structure OracleBatch (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (t : ℝ) (R : ℕ)
    (A : ℕ → Finset (Fin p)) : Prop where
  start : A 0 = ∅
  strict : ∀ r < R, A r ⊂ A (r+1)
  residual : ∀ r < R, screeningResidual X y (A r) ≠ 0
  test : ∀ r < R, ∀ j ∈ A (r+1) \ A r,
    t * ‖screeningResidual X y (A r)‖ ≤ columnScore X (screeningResidual X y (A r)) j

/-- The sequence respects the false-selection budget `|A_r \ S| ≤ k L^{-3}`. -/
def RespectsBudget (k : ℕ) (S : Finset (Fin p)) (R : ℕ) (A : ℕ → Finset (Fin p)) : Prop :=
  ∀ r ≤ R, ((A r \ S).card : ℝ) ≤ k / parL p k ^ 3

/-- The batch index `r(u)`: the first `r` with `u ∈ A_r`. -/
def batchIndex (A : ℕ → Finset (Fin p)) (u : Fin p) : ℕ := sInf {r | u ∈ A r}

namespace OracleBatch
variable {X : Matrix (Fin n) (Fin p) ℝ} {y : Obs n} {t : ℝ} {R : ℕ} {A : ℕ → Finset (Fin p)}

theorem mono (h : OracleBatch X y t R A) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ R) : A r ⊆ A s := by
  induction s, hrs using Nat.le_induction with
  | base => exact Subset.refl _
  | succ s _ ih => exact (ih (by omega)).trans (h.strict s (by omega)).subset

theorem batchIndex_spec (h : OracleBatch X y t R A) {u : Fin p} (hu : u ∈ A R) :
    1 ≤ batchIndex A u ∧ batchIndex A u ≤ R ∧
      u ∈ A (batchIndex A u) \ A (batchIndex A u - 1) := by
  have hne : {r | u ∈ A r}.Nonempty := ⟨R, hu⟩
  have h1 : u ∈ A (batchIndex A u) := Nat.sInf_mem hne
  have h2 : batchIndex A u ≤ R := Nat.sInf_le hu
  have h3 : 1 ≤ batchIndex A u := by
    by_contra h0
    have h4 : batchIndex A u = 0 := by omega
    rw [h4, h.start] at h1
    simp at h1
  refine ⟨h3, h2, Finset.mem_sdiff.mpr ⟨h1, fun h4 => ?_⟩⟩
  have h5 : batchIndex A u ≤ batchIndex A u - 1 := Nat.sInf_le h4
  omega

/-- `u ∈ A_r ↔ r(u) ≤ r` inside the chain. -/
theorem mem_iff (h : OracleBatch X y t R A) {u : Fin p} (hu : u ∈ A R) {r : ℕ} (hr : r ≤ R) :
    u ∈ A r ↔ batchIndex A u ≤ r := by
  constructor
  · exact fun h1 => Nat.sInf_le h1
  · intro h1
    exact h.mono h1 hr (Finset.mem_sdiff.mp (h.batchIndex_spec hu).2.2).1

theorem truncate (h : OracleBatch X y t R A) {R' : ℕ} (hR : R' ≤ R) : OracleBatch X y t R' A :=
  ⟨h.start, fun r hr => h.strict r (by omega), fun r hr => h.residual r (by omega),
    fun r hr => h.test r (by omega)⟩

end OracleBatch

/-- `Σ_{u ∈ A} G_{j,u}` is the normalized score of the fitted part. -/
theorem columnScore_design (X : Matrix (Fin n) (Fin p) ℝ) (A : Finset (Fin p)) (j : Fin p) :
    columnScore X (designApply X (regressionIndicator A)) j / n = ∑ u ∈ A, gramMatrix X j u := by
  have h : columnScore X (designApply X (regressionIndicator A)) j =
      ∑ l, (∑ i, X i j * X i l) * regressionIndicator A l := by
    unfold columnScore designApply
    simp only [Matrix.mulVec, dotProduct, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  rw [h, sum_div, ← sum_subset (subset_univ A) fun u _ hu => by simp [regressionIndicator, hu]]
  refine sum_congr rfl fun u hu => ?_
  have hg : gramMatrix X j u = (1/(n:ℝ)) * ∑ i, X i j * X i u := by
    simp [gramMatrix, Matrix.mul_apply, Matrix.smul_apply]
  rw [hg]; simp [regressionIndicator, hu]; ring

theorem parMu_mul_sqrt (hn : 0 < n) {k : ℕ} (hk : 0 < k) : parMu n k * √((n:ℝ)*k) = n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  unfold parMu
  rw [← sqrt_mul (by positivity), show (n:ℝ)/k*(n*k) = n^2 by field_simp, sqrt_sq hnR.le]

/-- The score gain is `Δ_j = -μ Σ_{u ∈ A} G_{j,u}`. -/
theorem scoreDrift_gram (hn : 0 < n) {k : ℕ} (hk : 0 < k) (S A : Finset (Fin p)) (ω : Sample n p) (j : Fin p) :
    scoreDrift k S A ω j = -(parMu n k * ∑ u ∈ A, gramMatrix ω.1 j u) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hN : 0 < √((n:ℝ)*k) := sqrt_pos.mpr (by positivity)
  rw [scoreDrift_eq, ← columnScore_design]
  congr 1
  have h1 : parMu n k / n = 1/√((n:ℝ)*k) := by
    rw [div_eq_div_iff hnR.ne' hN.ne', parMu_mul_sqrt hn hk, one_mul]
  calc _ = columnScore ω.1 (designApply ω.1 (regressionIndicator A)) j * (1/√((n:ℝ)*k)) := by ring
    _ = _ := by rw [← h1]; ring

/-- Joint `ℓ₂` bound of the gain vector via Lemma 6:
`‖Δ‖₂ ≤ μ (2 S δ_{D₀}(k) √|B| + 2 S δ_{D₀}(p) √|F|)`. -/
theorem gain_upper {k : ℕ} (hk : 0 < k) (hn : 0 < n) {σ : ℝ} {S : Finset (Fin p)} (hS : S.card = k)
    {ω : Sample n p} (hω : ω ∈ GramEvent k σ S) {B F' : Finset (Fin p)} (hB : B ⊆ S)
    (hF : Disjoint F' S) (r : Fin p → ℕ) (hD : dyadicSize (B ∪ F').card ≤ k) {Δ : Fin p → ℝ}
    (hΔ : ∀ j ∈ B, Δ j = -(parMu n k * ∑ u ∈ (B ∪ F').filter fun u => r u < r j, gramMatrix ω.1 j u)) :
    √(∑ j ∈ B, Δ j ^ 2) ≤ parMu n k * (2 * dyadicConstant * gramDelta n (dyadicSize (B ∪ F').card) k * √(B.card : ℝ) +
      2 * dyadicConstant * gramDelta n (dyadicSize (B ∪ F').card) p * √(F'.card : ℝ)) := by
  obtain ⟨h1, h2⟩ := dyadic_operator_norm hS hω hB hF r hD
  have hBF : Disjoint B F' := disjoint_of_subset_left hB hF.symm
  set c₁ := 2 * dyadicConstant * gramDelta n (dyadicSize (B ∪ F').card) k
  set c₂ := 2 * dyadicConstant * gramDelta n (dyadicSize (B ∪ F').card) p
  set Q := √(∑ j ∈ B, Δ j ^ 2) with hQ
  have hQ0 : 0 ≤ Q := sqrt_nonneg _
  have hQ2 : Q^2 = ∑ j ∈ B, Δ j ^ 2 := sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
  have hμ0 : 0 ≤ parMu n k := sqrt_nonneg _
  let x : B → ℝ := fun j => Δ j.1
  have hxn : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ B)‖ = Q := by
    rw [EuclideanSpace.norm_eq, hQ]
    congr 1
    rw [← sum_coe_sort B]
    exact sum_congr rfl fun j _ => by simp [x]
  have hone (P : Finset (Fin p)) : ‖(WithLp.toLp 2 (fun _ : P => (1:ℝ)) : EuclideanSpace ℝ P)‖ = √(P.card : ℝ) := by
    rw [EuclideanSpace.norm_eq]; simp
  have b1 := (abs_dotProduct_mulVec_le (causalMatrix ω.1 r B B) x fun _ => 1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _))
  have b2 := (abs_dotProduct_mulVec_le (causalMatrix ω.1 r B F') x fun _ => 1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _))
  rw [hxn, hone] at b1 b2
  have hform : Q^2 = -(parMu n k * (x ⬝ᵥ (causalMatrix ω.1 r B B).mulVec (fun _ => 1) +
      x ⬝ᵥ (causalMatrix ω.1 r B F').mulVec (fun _ => 1))) := by
    rw [hQ2, ← sum_coe_sort B]
    simp only [dotProduct, Matrix.mulVec, mul_one]
    rw [← sum_add_distrib, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h3 : ∑ u ∈ (B ∪ F').filter (fun u => r u < r j.1), gramMatrix ω.1 j.1 u =
        ∑ u : B, causalMatrix ω.1 r B B j u + ∑ u : F', causalMatrix ω.1 r B F' j u := by
      rw [sum_filter, sum_union hBF, ← sum_coe_sort B, ← sum_coe_sort F']
      rfl
    rw [← mul_add, ← h3, sq]
    conv_lhs => rw [hΔ j.1 j.2]
    simp only [x]
    rw [hΔ j.1 j.2]
    ring
  have hmain : Q^2 ≤ Q * (parMu n k * (c₁ * √(B.card : ℝ) + c₂ * √(F'.card : ℝ))) := by
    have h3 := (abs_le.mp b1).1
    have h4 := (abs_le.mp b2).1
    have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) hμ0
    rw [hform]
    linarith
  rcases hQ0.eq_or_lt with h0 | h0
  · have hc₁ : 0 ≤ c₁ := (norm_nonneg _).trans h1
    have hc₂ : 0 ≤ c₂ := (norm_nonneg _).trans h2
    rw [← h0]
    exact mul_nonneg hμ0 (add_nonneg (mul_nonneg hc₁ (sqrt_nonneg _)) (mul_nonneg hc₂ (sqrt_nonneg _)))
  · rw [sq] at hmain; exact le_of_mul_le_mul_left hmain h0

/-- Squaring a two-term bound with `S ≤ 6`. -/
theorem two_term_square {Q μ s d₁ d₂ d₃ b f ν : ℝ} (hQ : 0 ≤ Q)
    (h : √Q ≤ μ * (2 * s * d₁ * √b + 2 * s * d₂ * √f)) (hs : 0 ≤ s) (hs6 : s ≤ 6) (h₁ : 0 ≤ d₁)
    (h₂ : 0 ≤ d₂) (h₃ : d₂ ≤ d₃) (hμ : 0 ≤ μ) (hν : μ^2 = ν) (hb : 0 ≤ b) (hf : 0 ≤ f) :
    Q ≤ 144 * (2 * ν * (d₁^2 * b + d₃^2 * f)) := by
  have hsb := sqrt_nonneg b
  have hsf := sqrt_nonneg f
  have h4 : 2 * s * d₁ * √b + 2 * s * d₂ * √f ≤ 12 * (d₁ * √b + d₃ * √f) := by
    have e1 : 2 * s * (d₁ * √b) ≤ 12 * (d₁ * √b) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h₁ hsb)
    have e2 : 2 * s * (d₂ * √f) ≤ 12 * (d₃ * √f) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h₃ hsf) (mul_nonneg h₂ hsf) (by norm_num)
    linarith
  have h5 := h.trans (mul_le_mul_of_nonneg_left h4 hμ)
  have h6 := pow_le_pow_left₀ (sqrt_nonneg _) h5 2
  have h7 := add_sq_le (a := d₁ * √b) (b := d₃ * √f)
  rw [mul_pow, mul_pow, sq_sqrt hb, sq_sqrt hf] at h7
  rw [sq_sqrt hQ, mul_pow, mul_pow, hν] at h6
  have hν0 : 0 ≤ ν := by rw [← hν]; exact sq_nonneg _
  have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg hν0 (by norm_num : (0:ℝ) ≤ 12^2))
  linarith

/-- The deterministic contradiction: a respecting chain cannot collect `q = ⌈ka⌉` true coordinates. -/
theorem oracle_batch_stalls {k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hn : (k:ℝ) * (parL p k + 1) ≤ n)
    (hL : 2 ≤ parL p k) (hl : 8 ≤ parEll p k) (ha1 : parA p k * parEll p k < 1/8)
    (hka : 1 ≤ (k:ℝ) * parA p k) (hFq : (k:ℝ)/parL p k^3 ≤ k * parA p k)
    {η γ σ : ℝ} (hη : 0 < η) (hη2 : 2*η ≤ 1) (hγ : 0 < γ)
    (hsmall : 144 * (20000 * (24 * (parA p k * parEll p k^4) + 2 * (parEll p k^2 / √(parL p k)))) < γ*η^2)
    {S : Finset (Fin p)} (hS : S.card = k) {ω : Sample n p} (hω : ω ∈ GramEvent k σ S)
    (hcut : ω ∈ CutoffEvent η k S)
    (hN : (tailCount k S ω (1 + 2*η) : ℝ) ≤ (1-γ) * (k * parA p k))
    {R : ℕ} {A : ℕ → Finset (Fin p)} (hA : OracleBatch ω.1 (observation S ω) (parT p k) R A)
    (hbud : RespectsBudget k S R A) : ∀ r ≤ R, (A r ∩ S).card < ⌈(k:ℝ) * parA p k⌉₊ := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨r₀, hr₀, hq₀⟩ := hcon
  -- the first round that reaches `q`
  set q := ⌈(k:ℝ) * parA p k⌉₊ with hq
  have hex : ∃ r, q ≤ (A r ∩ S).card := ⟨r₀, hq₀⟩
  obtain ⟨T, hT, hTmin⟩ : ∃ T, q ≤ (A T ∩ S).card ∧ ∀ r < T, (A r ∩ S).card < q :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r hr => not_le.mp (Nat.find_min hex hr)⟩
  have hTR : T ≤ R := by
    by_contra h; exact absurd hq₀ (not_le.mpr (hTmin r₀ (by omega)))
  have hA' := hA.truncate hTR
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hka0 : (0:ℝ) < k * parA p k := by linarith
  have hqpos : 0 < q := Nat.ceil_pos.mpr hka0
  have hqge : (k:ℝ) * parA p k ≤ q := Nat.le_ceil _
  have hqle : (q:ℝ) ≤ 2 * (k * parA p k) := by
    have := Nat.ceil_lt_add_one hka0.le; rw [← hq] at this; linarith
  have hT1 : 1 ≤ T := by
    by_contra h
    have h0 : T = 0 := by omega
    rw [h0, hA.start, empty_inter, card_empty] at hT
    omega
  -- thinning the last batch to exactly `q` true coordinates
  obtain ⟨B, hB1, hB2, hBc⟩ : ∃ B, A (T-1) ∩ S ⊆ B ∧ B ⊆ A T ∩ S ∧ B.card = q :=
    exists_subsuperset_card_eq (inter_subset_inter_right (hA'.mono (Nat.sub_le T 1) le_rfl))
      (hTmin (T-1) (by omega)).le hT
  have hBS : B ⊆ S := hB2.trans inter_subset_right
  have hBA : B ⊆ A T := hB2.trans inter_subset_left
  set F' := A T \ S with hF'
  have hFS : Disjoint F' S := sdiff_disjoint
  have hFc : (F'.card : ℝ) ≤ k / parL p k^3 := hbud T hTR
  have hBF : Disjoint B F' := disjoint_of_subset_left hBS hFS.symm
  have hn0R : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hn0R
  have hl0 : 0 < parEll p k := by linarith
  have hsl : 0 < √(parEll p k) := sqrt_pos.mpr hl0
  have hL0 : 0 < parL p k := by linarith
  have ha0 : 0 < parA p k := pos_of_mul_pos_right hka0 hkR.le
  let ρ : Fin p → ℕ := batchIndex A
  let Δ : Fin p → ℝ := fun j => scoreDrift k S (A (ρ j - 1)) ω j
  -- the active set before the round of `j` consists of the earlier batches
  have hprev (j : Fin p) (hj : j ∈ B) : A (ρ j - 1) = (B ∪ F').filter fun u => ρ u < ρ j := by
    obtain ⟨h1, h2, -⟩ := hA'.batchIndex_spec (hBA hj)
    change 1 ≤ ρ j at h1
    change ρ j ≤ T at h2
    have hsub : A (ρ j - 1) ⊆ A (T-1) := hA'.mono (by omega) (by omega)
    have hsubT : A (ρ j - 1) ⊆ A T := hA'.mono (by omega) le_rfl
    ext u
    rw [mem_filter, Finset.mem_union]
    constructor
    · intro hu
      refine ⟨?_, ?_⟩
      · by_cases huS : u ∈ S
        · exact Or.inl (hB1 (Finset.mem_inter.mpr ⟨hsub hu, huS⟩))
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hsubT hu, huS⟩)
      · have h3 := (hA'.mem_iff (hsubT hu) (by omega : ρ j - 1 ≤ T)).mp hu
        change ρ u ≤ ρ j - 1 at h3
        omega
    · rintro ⟨hu, hlt⟩
      have huT : u ∈ A T := hu.elim (fun h => hBA h) fun h => (Finset.mem_sdiff.mp h).1
      refine (hA'.mem_iff huT (by omega : ρ j - 1 ≤ T)).mpr ?_
      change ρ u ≤ ρ j - 1
      omega
  -- every hit passes the test at level `b - (1+η)/√ℓ`
  have hhit (j : Fin p) (hj : j ∈ B) :
      parB p k - (1+η)/√(parEll p k) ≤ initialScore k S ω j + Δ j := by
    obtain ⟨h1, h2, h3⟩ := hA'.batchIndex_spec (hBA hj)
    change 1 ≤ ρ j at h1
    change ρ j ≤ T at h2
    have hlt : ρ j - 1 < T := by omega
    have hmem : j ∈ A (ρ j - 1 + 1) \ A (ρ j - 1) := by rw [Nat.sub_add_cancel h1]; exact h3
    have htest := hA'.test _ hlt j hmem
    have hcount := hTmin _ hlt
    have hcountR : ((A (ρ j - 1) ∩ S).card : ℝ) ≤ k * parA p k := (Nat.lt_ceil.mp hcount).le
    have hcap : (A (ρ j - 1) ∩ S).card ≤ cascadeCap p k := by
      have h4 : ((A (ρ j - 1) ∩ S).card : ℝ) ≤ cascadeCap p k := by
        refine le_trans (hcountR.trans ?_) (Nat.le_ceil _)
        nlinarith
      exact_mod_cast h4
    have hc := hcut (A (ρ j - 1) ∩ S) (A (ρ j - 1) \ S)
      ⟨inter_subset_right, hcap, sdiff_disjoint, hbud _ (by omega)⟩
    rw [inter_union_sdiff_self] at hc
    have h5 := (abs_le.mp hc).1
    have h6 : ((A (ρ j - 1) ∩ S).card : ℝ)/(k * parA p k) ≤ 1 := (div_le_one hka0).mpr hcountR
    have h7 : ((A (ρ j - 1) ∩ S).card : ℝ)/(k * parA p k)/√(parEll p k) ≤ 1/√(parEll p k) :=
      div_le_div_of_nonneg_right h6 hsl.le
    have h8 : parT p k * ‖screeningResidual ω.1 (observation S ω) (A (ρ j - 1))‖ / √((n:ℝ)*k) ≤
        columnScore ω.1 (screeningResidual ω.1 (observation S ω) (A (ρ j - 1))) j / √((n:ℝ)*k) :=
      div_le_div_of_nonneg_right htest (sqrt_nonneg _)
    have h9 : initialScore k S ω j + Δ j =
        columnScore ω.1 (screeningResidual ω.1 (observation S ω) (A (ρ j - 1))) j / √((n:ℝ)*k) := by
      simp only [Δ, scoreDrift]; ring
    rw [h9, add_div]
    linarith
  -- at least `γ q` hits have gain at least `η/√ℓ`
  let G := B.filter fun j => initialScore k S ω j < parB p k - (1 + 2*η)/√(parEll p k)
  have hGcount : (B.card : ℝ) ≤ G.card + tailCount k S ω (1 + 2*η) := by
    have h1 : B ⊆ G ∪ S.filter fun j => parB p k - (1 + 2*η)/√(parEll p k) ≤ initialScore k S ω j := by
      intro j hj
      by_cases h2 : initialScore k S ω j < parB p k - (1 + 2*η)/√(parEll p k)
      · exact mem_union_left _ (mem_filter.mpr ⟨hj, h2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hBS hj, not_lt.mp h2⟩)
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    unfold tailCount
    exact_mod_cast h3
  have hGq : γ * (k * parA p k) ≤ G.card := by
    rw [hBc] at hGcount
    linarith
  have hlow : (G.card : ℝ) * (η^2/parEll p k) ≤ ∑ j ∈ B, Δ j ^ 2 := by
    calc (G.card : ℝ) * (η^2/parEll p k) = ∑ _j ∈ G, η^2/parEll p k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ G, Δ j ^ 2 := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hjB, hjW⟩ := mem_filter.mp hj
          have h1 := hhit j hjB
          have h2 : η/√(parEll p k) ≤ Δ j := by
            have h3 : (1 + 2*η)/√(parEll p k) = (1+η)/√(parEll p k) + η/√(parEll p k) := by ring
            linarith
          have h4 := pow_le_pow_left₀ (by positivity) h2 2
          rwa [div_pow, sq_sqrt hl0.le] at h4
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  -- sizes
  have hFlt : F'.card ≤ q := by
    have h1 : (F'.card : ℝ) ≤ q := (hFc.trans hFq).trans hqge
    exact_mod_cast h1
  have hUc : (B ∪ F').card = q + F'.card := by rw [card_union_of_disjoint hBF, hBc]
  obtain ⟨D₀, hD₀⟩ : ∃ D, D = dyadicSize (B ∪ F').card := ⟨_, rfl⟩
  have hD1 : D₀ < 4*q := by
    have := dyadicSize_lt (N := (B ∪ F').card) (by omega)
    omega
  have hD2 : q ≤ D₀ := by
    have := le_dyadicSize (B ∪ F').card
    omega
  have hD1R : (D₀:ℝ) ≤ 8 * (k * parA p k) := by
    have h1 : (D₀:ℝ) < 4*q := by exact_mod_cast hD1
    linarith
  have hkal : (k:ℝ) * parA p k * 8 ≤ k * parA p k * parEll p k := mul_le_mul_of_nonneg_left hl hka0.le
  have hDk : D₀ ≤ k := by
    have h1 : (D₀:ℝ) ≤ k := by nlinarith
    exact_mod_cast h1
  have hup := gain_upper (Δ := Δ) hk hn0 hS hω hBS hFS ρ (by rw [← hD₀]; exact hDk) fun j hj => by
    rw [← hprev j hj]; exact scoreDrift_gram hn0 hk S _ ω j
  rw [← hD₀] at hup
  -- numerical comparison
  have hS6 : dyadicConstant ≤ 6 := dyadicConstant_mem.2.trans (by norm_num)
  have hS0 := dyadicConstant_nonneg
  have hδk := gramDelta_nonneg n D₀ k
  have hδp := gramDelta_nonneg n D₀ p
  have hδp' : gramDelta n D₀ p ≤ gramDelta n k p := gramDelta_mono hDk hkp
  have hμ0 : 0 ≤ parMu n k := sqrt_nonneg _
  have hsum0 : 0 ≤ ∑ j ∈ B, Δ j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  have hμ2 : parMu n k^2 = n/k := sq_sqrt (by positivity)
  have hup3 := two_term_square hsum0 hup hS0 hS6 hδk hδp hδp' hμ0 hμ2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hE' : entropyScale p k = k * (parL p k + 1) := by
    have hpR : (0:ℝ) < p := by exact_mod_cast (Nat.lt_of_lt_of_le hk hkp)
    unfold entropyScale parL
    rw [log_e_div hk (Nat.lt_of_lt_of_le hk hkp), log_div hpR.ne' hkR.ne']; ring
  rw [gramDelta_sq hDk, gramDelta_sq hkp, hE'] at hup3
  have hent := entropyScale_drift_le (p := p) (k := k) (s := D₀) hk (by omega) (by linarith) (by linarith)
    (hqge.trans (by exact_mod_cast hD2))
  have haeq : parA p k = √2/(√(parL p k)*√(parEll p k)) := by
    unfold parA; rw [sqrt_div two_pos.le, sqrt_mul hL0.le]
  have hfin := drift_numeric hkR hn0R (by linarith) (by linarith) haeq hent (by linarith)
    (Nat.cast_nonneg B.card) (by rw [hBc]; linarith) (Nat.cast_nonneg F'.card) hFc
  have hP : 0 < (k:ℝ) * parA p k / parEll p k := by positivity
  have h1 : (G.card : ℝ) * (η^2/parEll p k) <
      (k * parA p k / parEll p k) * (γ * η^2) := by
    calc _ ≤ 144 * ((k * parA p k / parEll p k) *
          (20000 * (24 * (parA p k * parEll p k^4) + 2 * (parEll p k^2 / √(parL p k))))) :=
          (hlow.trans hup3).trans (mul_le_mul_of_nonneg_left hfin (by norm_num))
      _ = (k * parA p k / parEll p k) *
          (144 * (20000 * (24 * (parA p k * parEll p k^4) + 2 * (parEll p k^2 / √(parL p k))))) := by ring
      _ < _ := mul_lt_mul_of_pos_left hsmall hP
  have h2 : (k * parA p k / parEll p k) * (γ * η^2) ≤ (G.card : ℝ) * (η^2/parEll p k) := by
    calc _ = (γ * (k * parA p k)) * (η^2/parEll p k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hGq (by positivity)
  linarith

/-- Theorem 2(b). For `c > c_*`, with probability `1 - o(1)` uniformly over the supports, no oracle-batch
monotone screening sequence at threshold `t = b + 6ℓ/b` that respects the false-selection budget
contains `⌈ka⌉` true coordinates at any of its rounds. -/
theorem oracle_batch_converse {k : ℕ → ℕ} (h : Regime k) {α : ℝ} (hα : 0 < α) {c : ℝ}
    (hc : criticalConstant < c) : Whp k (fun p => sampleSize c p (k p)) (noiseLevel α)
      (fun p S => {ω | ∀ (R : ℕ) (A : ℕ → Finset (Fin p)),
        OracleBatch ω.1 (observation S ω) (parT p (k p)) R A → RespectsBudget (k p) S R A →
          ∀ r ≤ R, (A r ∩ S).card < ⌈(k p : ℝ) * parA p (k p)⌉₊}) := by
  have hH := cascadeParameter_pos c
  have hHe : cascadeParameter c * exp 1 < 1 := by
    have h1 := (cascadeParameter_subcritical c).mpr hc
    calc _ < (exp 1)⁻¹ * exp 1 := mul_lt_mul_of_pos_right h1 (exp_pos 1)
      _ = 1 := inv_mul_cancel₀ (exp_pos 1).ne'
  -- choose `η` with `(1+η) H e^{1+2η} < 1`
  obtain ⟨η, hη0, hη2, hθ⟩ : ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧
      (1+η) * (cascadeParameter c * exp (1 + 2*η)) < 1 := by
    have hcont : Continuous fun s : ℝ => (1+s) * (cascadeParameter c * exp (1 + 2*s)) := by fun_prop
    have h0 : (1 + (0:ℝ)) * (cascadeParameter c * exp (1 + 2*0)) < 1 := by
      rw [mul_zero, add_zero, one_mul]; exact hHe
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, (1+s) * (cascadeParameter c * exp (1 + 2*s)) < 1 :=
      hcont.continuousAt.eventually_lt continuousAt_const h0
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < 1/2 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with s hs using hs
    obtain ⟨s, h3, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
    exact ⟨s, h4.1, h4.2, h3⟩
  set γ := 1 - (1+η) * (cascadeParameter c * exp (1 + 2*η)) with hγ
  have hγ0 : 0 < γ := by linarith
  refine (((gram_whp h α c).inter (tail_count_uniform h hα c hη0)).inter
    (residual_shrinkage h hα c hη0)).mono ?_
  have hlim : Tendsto (fun p => 144 * (20000 * (24 * (parA p (k p) * parEll p (k p)^4) +
      2 * (parEll p (k p)^2 / √(parL p (k p)))))) atTop (𝓝 0) := by
    have h1 := ((((h.a_ell_pow 4).const_mul 24).add ((ell_pow_div_sqrtL h.L_top 2).const_mul 2)).const_mul
      20000).const_mul 144
    simpa using h1
  filter_upwards [h.k_pos, h.kpos_le, h.L_top.eventually_ge_atTop 2, h.ell_top.eventually_ge_atTop 8,
    (h.a_ell_pow 1).eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
    sampleSize_large h.L_top h.k_pos c, h.large.eventually_ge_atTop 1,
    hlim.eventually (gt_mem_nhds (show 0 < γ*η^2 by positivity))]
    with p hk hkp hL hl ha1 hn hka hsmall S hS ω hω R A hA hbud
  obtain ⟨⟨hG, hN⟩, hcut⟩ := hω
  rw [pow_one] at ha1
  have hkR : (0:ℝ) < k p := by exact_mod_cast hk
  have hL0 : 0 < parL p (k p) := by linarith
  have hl0 : 0 < parEll p (k p) := by linarith
  have hFq : (k p:ℝ)/parL p (k p)^3 ≤ k p * parA p (k p) := by
    have h1 : 1/parL p (k p)^3 ≤ parA p (k p) := by
      unfold parA
      refine le_sqrt_of_sq_le ?_
      have hlL : parEll p (k p) ≤ parL p (k p) := (log_le_sub_one_of_pos hL0).trans (by linarith)
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : parL p (k p)^2 ≤ (parL p (k p)^3)^2 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    calc _ = k p * (1/parL p (k p)^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hkR.le
  have hNb : (tailCount (k p) S ω (1 + 2*η) : ℝ) ≤ (1-γ) * (k p * parA p (k p)) := by
    have h1 := hN (1 + 2*η) ⟨by linarith, by linarith [log_nonneg (by linarith : 1 ≤ parEll p (k p))]⟩
    have hka0 : (0:ℝ) < k p * parA p (k p) := by linarith
    have h2 : 0 < k p * parA p (k p) * cascadeParameter c * exp (1 + 2*η) := by positivity
    have h3 := (abs_le.mp h1).2
    have h4 : (tailCount (k p) S ω (1 + 2*η) : ℝ) / (k p * parA p (k p) * cascadeParameter c * exp (1 + 2*η)) ≤
        1 + η := by linarith
    rw [div_le_iff₀ h2] at h4
    refine h4.trans (le_of_eq ?_)
    rw [hγ]; ring
  exact oracle_batch_stalls hk hkp hn hL hl ha1 hka hFq hη0 (by linarith) hγ0 hsmall hS hG hcut hNb hA hbud

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
