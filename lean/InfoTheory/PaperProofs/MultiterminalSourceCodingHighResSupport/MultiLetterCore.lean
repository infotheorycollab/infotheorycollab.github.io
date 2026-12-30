import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.EntropyHelpers

/-!
# Theorem 6 (`thm:multiletter`): Multi-Letter `k`-Block Fourier Obstruction

Proves Theorem 6 (`thm:multiletter`): for `p ∈ (0, 1/2)`, `ρ = 1 - 2p`, and `k ≥ 1`,
for any finite-alphabet auxiliary channels `(U, V)` forming `U - X₁^k - X₂^k - V` on `k`
independent copies of `DSBS(p)`, and for the time-sharing closure of this `k`-letter
super-source Berger–Tung region (in particular, for any deterministic blocklength-`k`
operational code), the per-symbol sum rate `R` (in nats) required to achieve average
symmetric distortions `D₁ = D₂ = 1/2 - ε` satisfies
  `4 ε ≤ g_ρ √(2 R) + 10 k (1 + ρ)^k R`, where `g_ρ = max(√2, 1 + ρ)`.
Consequently, uniformly along any sequence `k = k(ε)` with `k (1 + ρ)^k ε → 0`,
  `R_bits ≥ (2 / (κ(ρ) ln 2) - o(1)) ε²`.
-/

open scoped BigOperators
open Real Set Filter InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. Walsh–Fourier Characters and `k`-Block DSBS Distribution -/

/-- Walsh–Fourier character `χ_S(x) = ∏_{j ∈ S} boolSign (x j)` on `Fin k → Bool`. -/
def walshChar {k : ℕ} (S : Finset (Fin k)) (x : Fin k → Bool) : ℝ :=
  ∏ j ∈ S, boolSign (x j)

lemma walshChar_empty {k : ℕ} (x : Fin k → Bool) : walshChar (∅ : Finset (Fin k)) x = 1 := by
  simp [walshChar]

lemma walshChar_singleton {k : ℕ} (i : Fin k) (x : Fin k → Bool) :
    walshChar ({i} : Finset (Fin k)) x = boolSign (x i) := by
  simp [walshChar]

lemma walshChar_sq {k : ℕ} (S : Finset (Fin k)) (x : Fin k → Bool) :
    walshChar S x ^ 2 = 1 := by
  unfold walshChar
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun j _ => boolSign_sq (x j)

lemma walshChar_abs_le_one {k : ℕ} (S : Finset (Fin k)) (x : Fin k → Bool) :
    |walshChar S x| ≤ 1 := by
  have h := walshChar_sq S x
  nlinarith [sq_abs (walshChar S x)]

lemma walshChar_mul {k : ℕ} (S T : Finset (Fin k)) (x : Fin k → Bool) :
    walshChar S x * walshChar T x = walshChar (symmDiff S T) x := by
  classical
  unfold walshChar
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter T S).symm
  have hsd : symmDiff S T = (S \ T) ∪ (T \ S) := Finset.symmDiff_def S T
  have hdisj1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hdisj2 : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.disjoint_iff_ne]; intro a ha b hb; simp at ha hb; rintro rfl; exact ha.2 hb.1
  have hdisj3 : Disjoint (S \ T) (T \ S) := by
    rw [Finset.disjoint_iff_ne]; intro a ha b hb; simp at ha hb; rintro rfl; exact ha.2 hb.1
  conv_lhs =>
    rw [hS, Finset.prod_union hdisj1]
    rhs
    rw [hT, Finset.prod_union hdisj2]
  conv_rhs => rw [hsd, Finset.prod_union hdisj3]
  have hsq : (∏ j ∈ S ∩ T, boolSign (x j)) * (∏ j ∈ S ∩ T, boolSign (x j)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => by
      have := boolSign_sq (x j); nlinarith
  calc ((∏ j ∈ S \ T, boolSign (x j)) * (∏ j ∈ S ∩ T, boolSign (x j))) *
        ((∏ j ∈ T \ S, boolSign (x j)) * (∏ j ∈ S ∩ T, boolSign (x j)))
      = ((∏ j ∈ S \ T, boolSign (x j)) * (∏ j ∈ T \ S, boolSign (x j))) *
        ((∏ j ∈ S ∩ T, boolSign (x j)) * (∏ j ∈ S ∩ T, boolSign (x j))) := by ring
    _ = (∏ j ∈ S \ T, boolSign (x j)) * (∏ j ∈ T \ S, boolSign (x j)) := by rw [hsq, mul_one]

/-- Orthogonality of Walsh characters over `Fin k → Bool`. -/
lemma sum_walshChar {k : ℕ} (S : Finset (Fin k)) :
    ∑ x : Fin k → Bool, walshChar S x = if S = ∅ then (2 : ℝ) ^ k else 0 := by
  classical
  have hprod : ∑ x : Fin k → Bool, walshChar S x =
      ∏ j : Fin k, ∑ b : Bool, (if j ∈ S then boolSign b else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold walshChar
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext j; simp) fun j _ => rfl
  rw [hprod]
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte, Finset.notMem_empty, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_fin]
    norm_num
  · simp only [hS, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [hj₀, boolSign]

/-- `k`-fold product DSBS distribution on `(Fin k → Bool) × (Fin k → Bool)`. -/
noncomputable def dsbsBlockDist (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbDist ((Fin k → Bool) × (Fin k → Bool)) where
  pmf xy := ∏ i : Fin k, (dsbsDist p hp0 hp1).pmf (xy.1 i, xy.2 i)
  nonneg xy := Finset.prod_nonneg fun i _ => (dsbsDist p hp0 hp1).nonneg _
  sum_one := by
    let e : ((Fin k → Bool) × (Fin k → Bool)) ≃ (Fin k → Bool × Bool) :=
      { toFun := fun xy i => (xy.1 i, xy.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    trans (∑ f : Fin k → Bool × Bool, ∏ i : Fin k, (dsbsDist p hp0 hp1).pmf (f i))
    · exact Fintype.sum_equiv e (fun xy => ∏ i : Fin k, (dsbsDist p hp0 hp1).pmf (xy.1 i, xy.2 i))
        (fun f => ∏ i : Fin k, (dsbsDist p hp0 hp1).pmf (f i)) (fun _ => rfl)
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (dsbsDist p hp0 hp1).sum_one

/-- Exact Walsh–Fourier expansion of `dsbsBlockDist`. -/
lemma dsbsBlockDist_pmf_walsh {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : Fin k → Bool) :
    (dsbsBlockDist k p hp0 hp1).pmf (x, y) =
      (1 / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ k) *
        ∑ S : Finset (Fin k), rho p ^ S.card * walshChar S x * walshChar S y := by
  have h1 : ∀ i : Fin k, (dsbsDist p hp0 hp1).pmf (x i, y i) =
      (1 / 4 : ℝ) * (1 + rho p * (boolSign (x i) * boolSign (y i))) := by
    intro i; cases x i <;> cases y i <;> simp [dsbsDist, boolSign, rho] <;> ring
  dsimp only [dsbsBlockDist]
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_add : ∏ i : Fin k, (1 + rho p * (boolSign (x i) * boolSign (y i))) =
      ∑ S : Finset (Fin k), ∏ i ∈ S, (rho p * (boolSign (x i) * boolSign (y i))) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  rw [hprod_add]
  have hpow : ((1 / 4 : ℝ) ^ k) = (1 / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ k) := by
    rw [one_div_pow, one_div_mul_one_div, ← mul_pow]; norm_num
  rw [hpow]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold walshChar
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- Marginal of `dsbsBlockDist` on `X^k` is uniform `1 / 2^k`. -/
lemma dsbsBlockDist_fst_pmf {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin k → Bool) :
    (dsbsBlockDist k p hp0 hp1).fst.pmf x = 1 / (2 : ℝ) ^ k := by
  unfold ProbDist.fst
  simp_rw [dsbsBlockDist_pmf_walsh hp0 hp1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ S : Finset (Fin k), ∑ y : Fin k → Bool,
      rho p ^ S.card * walshChar S x * walshChar S y = (2 : ℝ) ^ k := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin k))]
    · simp [walshChar_empty]
    · intro S _ hS
      rw [← Finset.mul_sum, sum_walshChar, if_neg hS, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinner]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k]

lemma dsbsBlockDist_snd_pmf {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin k → Bool) :
    (dsbsBlockDist k p hp0 hp1).snd.pmf y = 1 / (2 : ℝ) ^ k := by
  unfold ProbDist.snd
  simp_rw [dsbsBlockDist_pmf_walsh hp0 hp1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∑ S : Finset (Fin k), ∑ x : Fin k → Bool,
      rho p ^ S.card * walshChar S x * walshChar S y = (2 : ℝ) ^ k := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin k))]
    · simp [walshChar_empty]
    · intro S _ hS
      have : ∀ x : Fin k → Bool, rho p ^ S.card * walshChar S x * walshChar S y =
          (rho p ^ S.card * walshChar S y) * walshChar S x := fun x => by ring
      simp_rw [this, ← Finset.mul_sum, sum_walshChar, if_neg hS, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinner]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k]

/-! ### 2. `k`-Block Berger–Tung Auxiliary Joint Law and Fourier Posterior Means -/

/-- `k`-block Berger–Tung joint distribution on `((Fin k → Bool) × (Fin k → Bool)) × (U × V)`
    formed from `dsbsBlockDist` and independent auxiliary channels `W₁`, `W₂`. -/
noncomputable def btBlockJoint {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V) :
    ProbDist (((Fin k → Bool) × (Fin k → Bool)) × (U × V)) where
  pmf xyuv := (dsbsBlockDist k p hp0 hp1).pmf xyuv.1 * (W₁ xyuv.1.1).pmf xyuv.2.1 *
      (W₂ xyuv.1.2).pmf xyuv.2.2
  nonneg xyuv := mul_nonneg (mul_nonneg ((dsbsBlockDist k p hp0 hp1).nonneg _)
    ((W₁ _).nonneg _)) ((W₂ _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ xy : (Fin k → Bool) × (Fin k → Bool),
        ∑ uv : U × V, (dsbsBlockDist k p hp0 hp1).pmf xy * (W₁ xy.1).pmf uv.1 *
          (W₂ xy.2).pmf uv.2 = (dsbsBlockDist k p hp0 hp1).pmf xy := by
      intro xy
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (W₂ xy.2).sum_one, mul_one, ← Finset.mul_sum, (W₁ xy.1).sum_one, mul_one]
    simp_rw [hinner]
    exact (dsbsBlockDist k p hp0 hp1).sum_one

/-- Marginal `P_U(u) = (1 / 2^k) ∑_x W₁(u | x)`. -/
noncomputable def btBlockPU {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) (u : U) : ℝ :=
  (1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, (W₁ x).pmf u

/-- Marginal `P_V(v) = (1 / 2^k) ∑_y W₂(v | y)`. -/
noncomputable def btBlockPV {k : ℕ} {V : Type*} [Fintype V]
    (W₂ : (Fin k → Bool) → ProbDist V) (v : V) : ℝ :=
  (1 / (2 : ℝ) ^ k) * ∑ y : Fin k → Bool, (W₂ y).pmf v

/-- Fourier posterior mean `a_S(u) = E[χ_S(X^k) | U = u]` (`0` if `P_U(u) = 0`). -/
noncomputable def fourierPostA {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) (S : Finset (Fin k)) (u : U) : ℝ :=
  if btBlockPU W₁ u = 0 then 0
  else ((1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, (W₁ x).pmf u * walshChar S x) / btBlockPU W₁ u

/-- Fourier posterior mean `b_S(v) = E[χ_S(Y^k) | V = v]` (`0` if `P_V(v) = 0`). -/
noncomputable def fourierPostB {k : ℕ} {V : Type*} [Fintype V]
    (W₂ : (Fin k → Bool) → ProbDist V) (S : Finset (Fin k)) (v : V) : ℝ :=
  if btBlockPV W₂ v = 0 then 0
  else ((1 / (2 : ℝ) ^ k) * ∑ y : Fin k → Bool, (W₂ y).pmf v * walshChar S y) / btBlockPV W₂ v

lemma btBlockPU_nonneg {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) (u : U) : 0 ≤ btBlockPU W₁ u := by
  unfold btBlockPU
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => (W₁ x).nonneg u)

lemma btBlockPV_nonneg {k : ℕ} {V : Type*} [Fintype V]
    (W₂ : (Fin k → Bool) → ProbDist V) (v : V) : 0 ≤ btBlockPV W₂ v := by
  unfold btBlockPV
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => (W₂ y).nonneg v)

lemma sum_btBlockPU {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) : ∑ u : U, btBlockPU W₁ u = 1 := by
  unfold btBlockPU
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [fun x => (W₁ x).sum_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k]

lemma sum_btBlockPV {k : ℕ} {V : Type*} [Fintype V]
    (W₂ : (Fin k → Bool) → ProbDist V) : ∑ v : V, btBlockPV W₂ v = 1 :=
  sum_btBlockPU W₂

lemma btBlockPU_mul_fourierPostA {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) (S : Finset (Fin k)) (u : U) :
    btBlockPU W₁ u * fourierPostA W₁ S u =
      (1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, (W₁ x).pmf u * walshChar S x := by
  unfold fourierPostA
  by_cases h : btBlockPU W₁ u = 0
  · rw [if_pos h, mul_zero]
    have hsum0 : ∑ x : Fin k → Bool, (W₁ x).pmf u = 0 := by
      unfold btBlockPU at h
      rcases mul_eq_zero.mp h with h2 | h2
      · exfalso; exact (show (0 : ℝ) < 1 / (2 : ℝ) ^ k by positivity).ne' h2
      · exact h2
    have hall0 : ∀ x : Fin k → Bool, (W₁ x).pmf u = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => (W₁ x').nonneg u)).mp hsum0 x (Finset.mem_univ x)
    simp [hall0]
  · rw [if_neg h, mul_div_cancel₀ _ h]

lemma btBlockPV_mul_fourierPostB {k : ℕ} {V : Type*} [Fintype V]
    (W₂ : (Fin k → Bool) → ProbDist V) (S : Finset (Fin k)) (v : V) :
    btBlockPV W₂ v * fourierPostB W₂ S v =
      (1 / (2 : ℝ) ^ k) * ∑ y : Fin k → Bool, (W₂ y).pmf v * walshChar S y :=
  btBlockPU_mul_fourierPostA W₂ S v

lemma fourierPostA_empty {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) {u : U} (hu : btBlockPU W₁ u ≠ 0) :
    fourierPostA W₁ ∅ u = 1 := by
  unfold fourierPostA
  rw [if_neg hu]
  simp only [walshChar_empty, mul_one]
  exact div_self hu

lemma fourierPostB_empty {k : ℕ} {V : Type*} [Fintype V]
    (W₂ : (Fin k → Bool) → ProbDist V) {v : V} (hv : btBlockPV W₂ v ≠ 0) :
    fourierPostB W₂ ∅ v = 1 :=
  fourierPostA_empty W₂ hv

lemma fourierPostA_zero_mean {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) {S : Finset (Fin k)} (hS : S ≠ ∅) :
    ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u = 0 := by
  simp_rw [btBlockPU_mul_fourierPostA]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ x : Fin k → Bool, ∑ u : U, (W₁ x).pmf u * walshChar S x = walshChar S x := by
    intro x; rw [← Finset.sum_mul, (W₁ x).sum_one, one_mul]
  simp_rw [hinner, sum_walshChar, if_neg hS, mul_zero]

lemma fourierPostB_zero_mean {k : ℕ} {V : Type*} [Fintype V]
    (W₂ : (Fin k → Bool) → ProbDist V) {S : Finset (Fin k)} (hS : S ≠ ∅) :
    ∑ v : V, btBlockPV W₂ v * fourierPostB W₂ S v = 0 :=
  fourierPostA_zero_mean W₂ hS

lemma fourierPostA_abs_le_one {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) (S : Finset (Fin k)) (u : U) :
    |fourierPostA W₁ S u| ≤ 1 := by
  unfold fourierPostA
  by_cases h : btBlockPU W₁ u = 0
  · simp [h]
  · rw [if_neg h, abs_div, abs_of_pos (lt_of_le_of_ne (btBlockPU_nonneg W₁ u) (Ne.symm h)),
      div_le_one (lt_of_le_of_ne (btBlockPU_nonneg W₁ u) (Ne.symm h))]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ k)]
    unfold btBlockPU
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ x : Fin k → Bool, (W₁ x).pmf u * walshChar S x|
        ≤ ∑ x : Fin k → Bool, |(W₁ x).pmf u * walshChar S x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin k → Bool, (W₁ x).pmf u := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg ((W₁ x).nonneg u)]
          exact mul_le_of_le_one_right ((W₁ x).nonneg u) (walshChar_abs_le_one S x)

/-- Joint `(U, V)` marginal PMF expansion:
    `P_{U,V}(u, v) = P_U(u) P_V(v) (1 + ∑_{S ≠ ∅} ρ^{|S|} a_S(u) b_S(v))`. -/
theorem btBlock_uv_pmf {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V)
    (u : U) (v : V) :
    (btBlockJoint p hp0 hp1 W₁ W₂).snd.pmf (u, v) =
      btBlockPU W₁ u * btBlockPV W₂ v *
        (1 + ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
          rho p ^ S.card * fourierPostA W₁ S u * fourierPostB W₂ S v) := by
  unfold ProbDist.snd btBlockJoint
  dsimp only
  simp_rw [dsbsBlockDist_pmf_walsh hp0 hp1]
  have h1 : ∑ xy : (Fin k → Bool) × (Fin k → Bool),
      ((1 / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ k) *
        ∑ S : Finset (Fin k), rho p ^ S.card * walshChar S xy.1 * walshChar S xy.2) *
        (W₁ xy.1).pmf u * (W₂ xy.2).pmf v =
      ∑ S : Finset (Fin k), rho p ^ S.card *
        ((1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, (W₁ x).pmf u * walshChar S x) *
        ((1 / (2 : ℝ) ^ k) * ∑ y : Fin k → Bool, (W₂ y).pmf v * walshChar S y) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  simp_rw [← btBlockPU_mul_fourierPostA W₁, ← btBlockPV_mul_fourierPostB W₂]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
  by_cases hu : btBlockPU W₁ u = 0
  · simp [hu]
  by_cases hv : btBlockPV W₂ v = 0
  · simp [hv]
  rw [Finset.card_empty, pow_zero, one_mul, fourierPostA_empty W₁ hu, fourierPostB_empty W₂ hv]
  rw [mul_add, mul_one, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun S _ => by ring

/-- Coordinatewise `X_i` posterior numerator expansion:
    `∑_{x,y} P(x, y, u, v) s_i(x) = P_U(u) P_V(v) (a_{i}(u) + ρ b_{i}(v) + ∑_{T ∉ {∅, {i}}} ρ^{|T|} a_{T Δ {i}}(u) b_T(v))`. -/
theorem btBlock_cond_mean_X_num {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V)
    (i : Fin k) (u : U) (v : V) :
    ∑ xy : (Fin k → Bool) × (Fin k → Bool),
      (btBlockJoint p hp0 hp1 W₁ W₂).pmf (xy, (u, v)) * boolSign (xy.1 i) =
      btBlockPU W₁ u * btBlockPV W₂ v *
        (fourierPostA W₁ {i} u + rho p * fourierPostB W₂ {i} v +
          ∑ T ∈ ((Finset.univ : Finset (Finset (Fin k))).erase ∅).erase {i},
            rho p ^ T.card * fourierPostA W₁ (symmDiff T {i}) u * fourierPostB W₂ T v) := by
  unfold btBlockJoint
  dsimp only
  simp_rw [dsbsBlockDist_pmf_walsh hp0 hp1]
  have h1 : ∑ xy : (Fin k → Bool) × (Fin k → Bool),
      ((1 / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ k) *
        ∑ T : Finset (Fin k), rho p ^ T.card * walshChar T xy.1 * walshChar T xy.2) *
        (W₁ xy.1).pmf u * (W₂ xy.2).pmf v * boolSign (xy.1 i) =
      ∑ T : Finset (Fin k), rho p ^ T.card *
        ((1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, (W₁ x).pmf u * walshChar (symmDiff T {i}) x) *
        ((1 / (2 : ℝ) ^ k) * ∑ y : Fin k → Bool, (W₂ y).pmf v * walshChar T y) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← walshChar_singleton i x, ← walshChar_mul T {i} x]
    ring
  rw [h1]
  simp_rw [← btBlockPU_mul_fourierPostA W₁, ← btBlockPV_mul_fourierPostB W₂]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
  have hi_mem : ({i} : Finset (Fin k)) ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅ :=
    Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hi_mem]
  by_cases hu : btBlockPU W₁ u = 0
  · simp [hu]
  by_cases hv : btBlockPV W₂ v = 0
  · simp [hv]
  have hsd0 : symmDiff (∅ : Finset (Fin k)) {i} = {i} := by simp
  have hsdi : symmDiff ({i} : Finset (Fin k)) {i} = ∅ := by simp
  rw [hsd0, hsdi, Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one,
    fourierPostB_empty W₂ hv, fourierPostA_empty W₁ hu]
  rw [← add_assoc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun T _ => by ring

/-- Symmetric `Y_i` posterior numerator expansion. -/
theorem btBlock_cond_mean_Y_num {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W₁ : (Fin k → Bool) → ProbDist U) (W₂ : (Fin k → Bool) → ProbDist V)
    (i : Fin k) (u : U) (v : V) :
    ∑ xy : (Fin k → Bool) × (Fin k → Bool),
      (btBlockJoint p hp0 hp1 W₁ W₂).pmf (xy, (u, v)) * boolSign (xy.2 i) =
      btBlockPU W₁ u * btBlockPV W₂ v *
        (rho p * fourierPostA W₁ {i} u + fourierPostB W₂ {i} v +
          ∑ T ∈ ((Finset.univ : Finset (Finset (Fin k))).erase ∅).erase {i},
            rho p ^ T.card * fourierPostA W₁ T u * fourierPostB W₂ (symmDiff T {i}) v) := by
  unfold btBlockJoint
  dsimp only
  simp_rw [dsbsBlockDist_pmf_walsh hp0 hp1]
  have h1 : ∑ xy : (Fin k → Bool) × (Fin k → Bool),
      ((1 / (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ k) *
        ∑ T : Finset (Fin k), rho p ^ T.card * walshChar T xy.1 * walshChar T xy.2) *
        (W₁ xy.1).pmf u * (W₂ xy.2).pmf v * boolSign (xy.2 i) =
      ∑ T : Finset (Fin k), rho p ^ T.card *
        ((1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, (W₁ x).pmf u * walshChar T x) *
        ((1 / (2 : ℝ) ^ k) * ∑ y : Fin k → Bool, (W₂ y).pmf v * walshChar (symmDiff T {i}) y) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [← walshChar_singleton i y, ← walshChar_mul T {i} y]
    ring
  rw [h1]
  simp_rw [← btBlockPU_mul_fourierPostA W₁, ← btBlockPV_mul_fourierPostB W₂]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
  have hi_mem : ({i} : Finset (Fin k)) ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅ :=
    Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty i, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hi_mem]
  by_cases hu : btBlockPU W₁ u = 0
  · simp [hu]
  by_cases hv : btBlockPV W₂ v = 0
  · simp [hv]
  have hsd0 : symmDiff (∅ : Finset (Fin k)) {i} = {i} := by simp
  have hsdi : symmDiff ({i} : Finset (Fin k)) {i} = ∅ := by simp
  rw [hsd0, hsdi, Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one,
    fourierPostB_empty W₂ hv, fourierPostA_empty W₁ hu]
  rw [← add_assoc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun T _ => by ring

/-! ### 3. Information-Theoretic Bounds in Nats -/

/-- `(X^k, U)` marginal joint distribution of `btBlockJoint`. -/
noncomputable def btBlockXU {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) : ProbDist ((Fin k → Bool) × U) where
  pmf xu := (1 / (2 : ℝ) ^ k) * (W₁ xu.1).pmf xu.2
  nonneg xu := mul_nonneg (by positivity) ((W₁ xu.1).nonneg xu.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin k → Bool, ∑ u : U, (1 / (2 : ℝ) ^ k) * (W₁ x).pmf u = 1 / (2 : ℝ) ^ k := fun x => by
      rw [← Finset.mul_sum, (W₁ x).sum_one, mul_one]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2k]

/-- Mutual information `I_nats(X^k; U) = (ln 2) * I(X^k; U)`. -/
noncomputable def btBlockUI {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) : ℝ :=
  Real.log 2 * mutualInfo (btBlockXU W₁)

/-- For any nonempty subset `S`, `∑_u P_U(u) a_S(u)² ≤ 2 I_nats(X^k; U)`. -/
theorem fourierPostA_l2_le {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) {S : Finset (Fin k)} (hS : S ≠ ∅) :
    ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u ^ 2 ≤ 2 * btBlockUI W₁ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Map `(x, u) ↦ (decide (walshChar S x = 1), u)` and apply data processing + `phiNats_ge_half_sq`.
  classical
  let f : (Fin k → Bool) → Bool := fun x => decide (walshChar S x = -1)
  have hf_sign : ∀ x : Fin k → Bool, boolSign (f x) = walshChar S x := by
    intro x
    have hsq := walshChar_sq S x
    have hpm : walshChar S x = 1 ∨ walshChar S x = -1 := by
      rcases sq_eq_one_iff.mp hsq with h | h <;> [left; right] <;> exact h
    rcases hpm with h | h
    · have hne : walshChar S x ≠ -1 := by linarith
      have : f x = false := by dsimp only [f]; simp [hne]
      rw [this, h]; simp [boolSign]
    · have : f x = true := by dsimp only [f]; simp [h]
      rw [this, h]; simp [boolSign]
  have hdp : mutualInfo ((btBlockXU W₁).map (Prod.map f id)) ≤ mutualInfo (btBlockXU W₁) :=
    InfoTheory.Known.Certificates.MultiterminalSourceCoding.mutualInfo_map_prodMap_le (btBlockXU W₁) f id
  -- Compute `mutualInfo ((btBlockXU W₁).map (Prod.map f id)) = ∑ u, P_U(u) * phiBits (a_S u)`.
  let Q := (btBlockXU W₁).map (Prod.map f id)
  have hQ_pmf : ∀ (b : Bool) (u : U),
      Q.pmf (b, u) = btBlockPU W₁ u * ((1 + boolSign b * fourierPostA W₁ S u) / 2) := by
    intro b u
    dsimp only [Q, ProbDist.map, btBlockXU]
    rw [Fintype.sum_prod_type]
    have hsum : ∑ x : Fin k → Bool, ∑ u' : U,
        (if (f x, u') = (b, u) then (1 / (2 : ℝ) ^ k) * (W₁ x).pmf u' else 0) =
        (1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, (W₁ x).pmf u * ((1 + boolSign b * walshChar S x) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single u (fun u' _ hne => by simp [Prod.mk.injEq, hne]) (fun h => absurd (Finset.mem_univ _) h)]
      rw [← hf_sign x]
      cases hfx : f x <;> cases b <;> simp [boolSign] <;> ring
    trans ((1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, (W₁ x).pmf u * ((1 + boolSign b * walshChar S x) / 2))
    · exact (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u' _ => by congr 1).trans hsum
    have hsplit : (1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool,
          (W₁ x).pmf u * ((1 + boolSign b * walshChar S x) / 2) =
        (btBlockPU W₁ u + boolSign b * (btBlockPU W₁ u * fourierPostA W₁ S u)) / 2 := by
      rw [btBlockPU_mul_fourierPostA]
      unfold btBlockPU
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit]; ring
  have hQ_fst : ∀ b : Bool, Q.fst.pmf b = 1 / 2 := by
    intro b; unfold ProbDist.fst; simp_rw [hQ_pmf]
    have : ∑ u : U, btBlockPU W₁ u * ((1 + boolSign b * fourierPostA W₁ S u) / 2) =
        (∑ u : U, btBlockPU W₁ u + boolSign b * ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [this, sum_btBlockPU, fourierPostA_zero_mean W₁ hS]; ring
  have hQ_snd : ∀ u : U, Q.snd.pmf u = btBlockPU W₁ u := by
    intro u; dsimp only [ProbDist.snd]
    rw [Fintype.sum_bool, hQ_pmf true u, hQ_pmf false u]; simp [boolSign]; ring
  have hMI_Q : Real.log 2 * mutualInfo Q = ∑ u : U, btBlockPU W₁ u * phiNats (fourierPostA W₁ S u) := by
    rw [mutualInfo_eq_klDivergence]; unfold klDivergence
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_bool]
    simp only [ProbDist.prod, hQ_pmf, hQ_fst, hQ_snd]
    by_cases hu : btBlockPU W₁ u = 0
    · simp [hu]
    have hupos : 0 < btBlockPU W₁ u := lt_of_le_of_ne (btBlockPU_nonneg W₁ u) (Ne.symm hu)
    have ha := fourierPostA_abs_le_one W₁ S u
    have ha1 : -1 ≤ fourierPostA W₁ S u := (abs_le.mp ha).1
    have ha2 : fourierPostA W₁ S u ≤ 1 := (abs_le.mp ha).2
    rw [phiNats_eq ha1 ha2]
    unfold Real.binEntropy
    rw [Real.log_inv, Real.log_inv]
    have hterm : ∀ b : Bool,
        let q := (1 + boolSign b * fourierPostA W₁ S u) / 2
        Real.log 2 * (if btBlockPU W₁ u * q ≤ 0 then 0
          else btBlockPU W₁ u * q * log2 (btBlockPU W₁ u * q / (1 / 2 * btBlockPU W₁ u))) =
        btBlockPU W₁ u * (q * Real.log (2 * q)) := by
      intro b; dsimp only
      set q := (1 + boolSign b * fourierPostA W₁ S u) / 2
      have hq0 : 0 ≤ q := by
        dsimp only [q]; cases b <;> simp [boolSign] <;> linarith
      by_cases hq : q = 0
      · simp [hq]
      · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
        have hpos : 0 < btBlockPU W₁ u * q := mul_pos hupos hqpos
        rw [if_neg (not_le.mpr hpos)]
        have hratio : btBlockPU W₁ u * q / (1 / 2 * btBlockPU W₁ u) = 2 * q := by
          field_simp [hu]
        rw [hratio]; unfold log2; field_simp [hlog2.ne']
    rw [mul_add, hterm true, hterm false]
    simp only [boolSign, Bool.false_eq_true, ↓reduceIte]
    set a := fourierPostA W₁ S u
    set q1 := (1 + a) / 2
    set q0 := (1 - a) / 2
    have hq0_eq : 1 - q1 = q0 := by dsimp only [q1, q0]; ring
    have hq1_0 : 0 ≤ q1 := by dsimp only [q1]; linarith
    have hq0_0 : 0 ≤ q0 := by dsimp only [q0]; linarith
    have hq1_sum : q1 + q0 = 1 := by dsimp only [q1, q0]; ring
    have hlog_mul : ∀ q : ℝ, 0 ≤ q → q * Real.log (2 * q) = q * Real.log 2 + q * Real.log q := by
      intro q hq
      rcases hq.eq_or_lt with rfl | hqpos
      · simp
      · rw [Real.log_mul two_ne_zero hqpos.ne']; ring
    rw [show (1 + 1 * a) / 2 = q1 by dsimp only [q1]; ring,
        show (1 + -1 * a) / 2 = q0 by dsimp only [q0]; ring,
        hlog_mul q1 hq1_0, hlog_mul q0 hq0_0, hq0_eq]
    linear_combination btBlockPU W₁ u * Real.log 2 * hq1_sum
  -- Combine `phiNats_ge_half_sq` with `hMI_Q` and `hdp`
  have h1 : ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ S u ^ 2 ≤
      2 * ∑ u : U, btBlockPU W₁ u * phiNats (fourierPostA W₁ S u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have ha := abs_le.mp (fourierPostA_abs_le_one W₁ S u)
    have hphi : fourierPostA W₁ S u ^ 2 / 2 ≤ phiNats (fourierPostA W₁ S u) := by
      have h := phiBits_ge_sq_div ha.1 ha.2
      unfold phiNats
      rw [div_le_iff₀ (by positivity)] at h
      linarith
    nlinarith [btBlockPU_nonneg W₁ u]
  unfold btBlockUI
  linarith [h1, hMI_Q, mul_le_mul_of_nonneg_left hdp hlog2.le]

private lemma condEntropy_eq_sum_cond {α β : Type*} [Fintype α] [Fintype β]
    (R : ProbDist (α × β)) :
    condEntropy R = ∑ u : β,
      if hu : R.snd.pmf u = 0 then 0
      else R.snd.pmf u * shannonEntropy
        ({ pmf := fun a => R.pmf (a, u) / R.snd.pmf u
           nonneg := fun a => div_nonneg (R.nonneg _) (R.snd.nonneg u)
           sum_one := by
             rw [← Finset.sum_div]
             exact div_self (show (∑ a : α, R.pmf (a, u)) ≠ 0 from hu) } : ProbDist α) := by
  unfold condEntropy shannonEntropy negPLogP
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hHR : (∑ u : β, ∑ a : α, if R.pmf (a, u) ≤ 0 then (0 : ℝ) else -R.pmf (a, u) * log2 (R.pmf (a, u))) -
      (∑ u : β, if R.snd.pmf u ≤ 0 then (0 : ℝ) else -R.snd.pmf u * log2 (R.snd.pmf u)) =
      ∑ u : β, ((∑ a : α, if R.pmf (a, u) ≤ 0 then (0 : ℝ) else -R.pmf (a, u) * log2 (R.pmf (a, u))) -
        (if R.snd.pmf u ≤ 0 then (0 : ℝ) else -R.snd.pmf u * log2 (R.snd.pmf u))) := by
    rw [Finset.sum_sub_distrib]
  rw [hHR]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : R.snd.pmf u = 0
  · rw [dif_pos hu, if_pos hu.le, sub_zero]
    have hall0 : ∀ a : α, R.pmf (a, u) = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => R.nonneg (a', u))).mp hu a (Finset.mem_univ a)
    exact Finset.sum_eq_zero fun a _ => by simp [hall0 a]
  · have hupos : 0 < R.snd.pmf u := lt_of_le_of_ne (R.snd.nonneg u) (Ne.symm hu)
    rw [dif_neg hu, if_neg (not_le.mpr hupos), Finset.mul_sum]
    have hsum_log : ∑ a : α, (if R.pmf (a, u) ≤ 0 then (0 : ℝ) else -R.pmf (a, u) * log2 (R.snd.pmf u)) =
        -R.snd.pmf u * log2 (R.snd.pmf u) := by
      have : ∀ a : α, (if R.pmf (a, u) ≤ 0 then (0 : ℝ) else -R.pmf (a, u) * log2 (R.snd.pmf u)) =
          -R.pmf (a, u) * log2 (R.snd.pmf u) := by
        intro a
        by_cases ha : R.pmf (a, u) ≤ 0
        · have ha0 : R.pmf (a, u) = 0 := le_antisymm ha (R.nonneg _)
          simp [ha, ha0]
        · rw [if_neg ha]
      simp_rw [this, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      rfl
    rw [← hsum_log, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : R.pmf (a, u) ≤ 0
    · have ha0 : R.pmf (a, u) = 0 := le_antisymm ha (R.nonneg _)
      simp [ha, ha0]
    · have hapos : 0 < R.pmf (a, u) := lt_of_not_ge ha
      have hdivpos : 0 < R.pmf (a, u) / R.snd.pmf u := div_pos hapos hupos
      dsimp only
      simp only [if_neg ha, if_neg (not_le.mpr hdivpos)]
      have hlog_div : log2 (R.pmf (a, u) / R.snd.pmf u) = log2 (R.pmf (a, u)) - log2 (R.snd.pmf u) := by
        unfold log2; rw [Real.log_div hapos.ne' hupos.ne', sub_div]
      rw [hlog_div]; field_simp [hu]; ring

/-- Singleton sum bound: `∑_{i : Fin k} ∑_u P_U(u) a_{i}(u)² ≤ 2 I_nats(X^k; U)`. -/
theorem sum_singleton_fourierPostA_l2_le {k : ℕ} {U : Type*} [Fintype U]
    (W₁ : (Fin k → Bool) → ProbDist U) :
    ∑ i : Fin k, ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ {i} u ^ 2 ≤ 2 * btBlockUI W₁ := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Step 1: For each `i`, `∑_u P_U(u) a_{i}(u)² ≤ 2 (ln 2) I(X_i; U)` where `X_i = (x ↦ x i)`.
  have hcoord : ∀ i : Fin k,
      ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ {i} u ^ 2 ≤
        2 * Real.log 2 * mutualInfo ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)) := by
    intro i
    let Q := (btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)
    -- Same calculation as `fourierPostA_l2_le` for `S = {i}`!
    have hQ_pmf : ∀ (b : Bool) (u : U),
        Q.pmf (b, u) = btBlockPU W₁ u * ((1 + boolSign b * fourierPostA W₁ {i} u) / 2) := by
      intro b u
      dsimp only [Q, ProbDist.map, btBlockXU]
      rw [Fintype.sum_prod_type]
      have hsum : ∑ x : Fin k → Bool, ∑ u' : U,
          (if (x i, u') = (b, u) then (1 / (2 : ℝ) ^ k) * (W₁ x).pmf u' else 0) =
          (1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, (W₁ x).pmf u * ((1 + boolSign b * walshChar {i} x) / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single u (fun u' _ hne => by simp [Prod.mk.injEq, hne]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [walshChar_singleton]
        cases hxi : x i <;> cases b <;> simp [boolSign] <;> ring
      trans ((1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, (W₁ x).pmf u * ((1 + boolSign b * walshChar {i} x) / 2))
      · exact (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u' _ => by congr 1).trans hsum
      have hsplit : (1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool,
            (W₁ x).pmf u * ((1 + boolSign b * walshChar {i} x) / 2) =
          (btBlockPU W₁ u + boolSign b * (btBlockPU W₁ u * fourierPostA W₁ {i} u)) / 2 := by
        rw [btBlockPU_mul_fourierPostA]
        unfold btBlockPU
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsplit]; ring
    have hQ_fst : ∀ b : Bool, Q.fst.pmf b = 1 / 2 := by
      intro b; unfold ProbDist.fst; simp_rw [hQ_pmf]
      have : ∑ u : U, btBlockPU W₁ u * ((1 + boolSign b * fourierPostA W₁ {i} u) / 2) =
          (∑ u : U, btBlockPU W₁ u + boolSign b * ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ {i} u) / 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [this, sum_btBlockPU, fourierPostA_zero_mean W₁ (Finset.singleton_ne_empty i)]; ring
    have hQ_snd : ∀ u : U, Q.snd.pmf u = btBlockPU W₁ u := by
      intro u; dsimp only [ProbDist.snd]
      rw [Fintype.sum_bool, hQ_pmf true u, hQ_pmf false u]; simp [boolSign]; ring
    have hMI_Q : Real.log 2 * mutualInfo Q = ∑ u : U, btBlockPU W₁ u * phiNats (fourierPostA W₁ {i} u) := by
      rw [mutualInfo_eq_klDivergence]; unfold klDivergence
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_bool]
      simp only [ProbDist.prod, hQ_pmf, hQ_fst, hQ_snd]
      by_cases hu : btBlockPU W₁ u = 0
      · simp [hu]
      have hupos : 0 < btBlockPU W₁ u := lt_of_le_of_ne (btBlockPU_nonneg W₁ u) (Ne.symm hu)
      have ha := abs_le.mp (fourierPostA_abs_le_one W₁ {i} u)
      rw [phiNats_eq ha.1 ha.2]
      unfold Real.binEntropy
      rw [Real.log_inv, Real.log_inv]
      have hterm : ∀ b : Bool,
          let q := (1 + boolSign b * fourierPostA W₁ {i} u) / 2
          Real.log 2 * (if btBlockPU W₁ u * q ≤ 0 then 0
            else btBlockPU W₁ u * q * log2 (btBlockPU W₁ u * q / (1 / 2 * btBlockPU W₁ u))) =
          btBlockPU W₁ u * (q * Real.log (2 * q)) := by
        intro b; dsimp only
        set q := (1 + boolSign b * fourierPostA W₁ {i} u) / 2
        have hq0 : 0 ≤ q := by dsimp only [q]; cases b <;> simp [boolSign] <;> linarith [ha.1, ha.2]
        by_cases hq : q = 0
        · simp [hq]
        · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
          rw [if_neg (not_le.mpr (mul_pos hupos hqpos))]
          have hratio : btBlockPU W₁ u * q / (1 / 2 * btBlockPU W₁ u) = 2 * q := by field_simp [hu]
          rw [hratio]; unfold log2; field_simp [hlog2.ne']
      rw [mul_add, hterm true, hterm false]
      simp only [boolSign, Bool.false_eq_true, ↓reduceIte]
      set a := fourierPostA W₁ {i} u
      set q1 := (1 + a) / 2
      set q0 := (1 - a) / 2
      have hq0_eq : 1 - q1 = q0 := by dsimp only [q1, q0]; ring
      have hq1_0 : 0 ≤ q1 := by dsimp only [q1]; linarith [ha.1]
      have hq0_0 : 0 ≤ q0 := by dsimp only [q0]; linarith [ha.2]
      have hq1_sum : q1 + q0 = 1 := by dsimp only [q1, q0]; ring
      have hlog_mul : ∀ q : ℝ, 0 ≤ q → q * Real.log (2 * q) = q * Real.log 2 + q * Real.log q := by
        intro q hq
        rcases hq.eq_or_lt with rfl | hqpos
        · simp
        · rw [Real.log_mul two_ne_zero hqpos.ne']; ring
      rw [show (1 + 1 * a) / 2 = q1 by dsimp only [q1]; ring,
          show (1 + -1 * a) / 2 = q0 by dsimp only [q0]; ring,
          hlog_mul q1 hq1_0, hlog_mul q0 hq0_0, hq0_eq]
      linear_combination btBlockPU W₁ u * Real.log 2 * hq1_sum
    calc ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ {i} u ^ 2
        ≤ 2 * ∑ u : U, btBlockPU W₁ u * phiNats (fourierPostA W₁ {i} u) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ => ?_
          have ha := abs_le.mp (fourierPostA_abs_le_one W₁ {i} u)
          have hphi : fourierPostA W₁ {i} u ^ 2 / 2 ≤ phiNats (fourierPostA W₁ {i} u) := by
            have h := phiBits_ge_sq_div ha.1 ha.2
            unfold phiNats
            rw [div_le_iff₀ (by positivity)] at h
            linarith
          nlinarith [btBlockPU_nonneg W₁ u]
      _ = 2 * Real.log 2 * mutualInfo Q := by rw [← hMI_Q]; ring
  -- Step 2: Subadditivity `∑_i I(X_i; U) ≤ I(X^k; U)` via `H(X^k) = k = ∑_i H(X_i)` and
  -- `H(X^k | U) ≤ ∑_i H(X_i | U)`.
  have hsubadd : ∑ i : Fin k, mutualInfo ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)) ≤
      mutualInfo (btBlockXU W₁) := by
    -- Rewrite each `I(X_i; U) = H(X_i) - H(X_i | U)` and `I(X^k; U) = H(X^k) - H(X^k | U)`.
    have hH_Xk : shannonEntropy (btBlockXU W₁).fst = k := by
      have hfst : ∀ x : Fin k → Bool, (btBlockXU W₁).fst.pmf x = 1 / (2 : ℝ) ^ k := by
        intro x; unfold ProbDist.fst btBlockXU; dsimp only; simp_rw [← Finset.mul_sum, (W₁ x).sum_one, mul_one]
      unfold shannonEntropy negPLogP
      simp_rw [hfst]
      have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
      simp_rw [if_neg (not_le.mpr hpos)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hlog : log2 (1 / (2 : ℝ) ^ k) = -(k : ℝ) := by
        unfold log2
        rw [one_div, Real.log_inv, Real.log_pow]
        have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp [h2]
      rw [hlog]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
    have hH_Xi : ∀ i : Fin k,
        shannonEntropy ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).fst = 1 := by
      intro i
      have hfst : ∀ b : Bool,
          ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).fst.pmf b = 1 / 2 := by
        intro b; unfold ProbDist.fst ProbDist.map btBlockXU; dsimp only
        rw [Finset.sum_comm]
        have hinner : ∀ xu : (Fin k → Bool) × U,
            ∑ u : U, (if (xu.1 i, xu.2) = (b, u) then (1 / (2 : ℝ) ^ k) * (W₁ xu.1).pmf xu.2 else 0) =
            if xu.1 i = b then (1 / (2 : ℝ) ^ k) * (W₁ xu.1).pmf xu.2 else 0 := by
          intro xu
          rw [Finset.sum_eq_single xu.2 (fun u _ hne => by simp [Prod.mk.injEq, hne.symm])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
        trans (∑ xu : (Fin k → Bool) × U, if xu.1 i = b then (1 / (2 : ℝ) ^ k) * (W₁ xu.1).pmf xu.2 else 0)
        · exact Finset.sum_congr rfl fun xu _ => (Finset.sum_congr rfl fun u _ => by congr 1).trans (hinner xu)
        rw [Fintype.sum_prod_type]
        have h2 : ∑ x : Fin k → Bool, ∑ u : U,
            (if x i = b then (1 / (2 : ℝ) ^ k) * (W₁ x).pmf u else 0) =
            (1 / (2 : ℝ) ^ k) * ∑ x : Fin k → Bool, if x i = b then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : x i = b
          · simp [h, ← Finset.mul_sum, (W₁ x).sum_one]
          · simp [h]
        rw [h2]
        have hsum_b : ∑ x : Fin k → Bool, (if x i = b then (1 : ℝ) else 0) = (2 : ℝ) ^ k / 2 := by
          have hcard : (Finset.univ.filter (fun x : Fin k → Bool => x i = b)).card * 2 = 2 ^ k := by
            -- Bijection with flipping bit `i`
            have hdisj : Disjoint
                (Finset.univ.filter (fun x : Fin k → Bool => x i = b))
                (Finset.univ.filter (fun x : Fin k → Bool => x i = !b)) := by
              rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; cases b <;> simp at h2
            have heq_card : (Finset.univ.filter (fun x : Fin k → Bool => x i = b)).card =
                (Finset.univ.filter (fun x : Fin k → Bool => x i = !b)).card := by
              refine Finset.card_bij (fun x _ => Function.update x i (!b)) ?_ ?_ ?_
              · intro x _; simp
              · intro x₁ hx₁ x₂ hx₂ heq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
                funext j
                by_cases hj : j = i
                · subst hj; rw [hx₁, hx₂]
                · have := congr_fun heq j; simp [hj] at this; exact this
              · intro y hy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                refine ⟨Function.update y i b, by simp, ?_⟩
                funext j
                by_cases hj : j = i
                · subst hj; simp [hy]
                · simp [hj]
            have hunion : (Finset.univ.filter (fun x : Fin k → Bool => x i = b)) ∪
                (Finset.univ.filter (fun x : Fin k → Bool => x i = !b)) = Finset.univ := by
              ext x; simp; cases x i <;> cases b <;> simp
            have htot := Finset.card_union_of_disjoint hdisj
            rw [hunion, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin] at htot
            omega
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcast : ((Finset.univ.filter (fun x : Fin k → Bool => x i = b)).card : ℝ) * 2 = (2 : ℝ) ^ k := by
            exact_mod_cast hcard
          linarith
        rw [hsum_b]
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h2k]
      unfold shannonEntropy negPLogP
      rw [Fintype.sum_bool, hfst true, hfst false]
      have hpos : (0 : ℝ) < 1 / 2 := by norm_num
      simp only [if_neg (not_le.mpr hpos)]
      have hlog : log2 (1 / 2) = -1 := by
        unfold log2; rw [one_div, Real.log_inv, neg_div, div_self (Real.log_pos one_lt_two).ne']
      rw [hlog]; ring
    -- Now use `mutualInfo P = H(P.fst) - H(P.fst | P.snd)` and conditional entropy subadditivity
    -- `H(X^k | U) ≤ ∑_i H(X_i | U)` proved by induction on `k` (via `condEntropy_chain_rule` or direct KL)!
    -- Actually even simpler: for each fixed `u` with `P_U(u) > 0`, the conditional distribution
    -- `P_{X^k | U = u}` satisfies `H(P_{X^k | U=u}) ≤ ∑_i H((P_{X^k | U=u})_i)` (subadditivity of Shannon entropy)!
    -- Wait: we can prove `shannonEntropy P ≤ ∑ i : Fin k, shannonEntropy (P.map (fun x => x i))`
    -- for ANY `P : ProbDist (Fin k → Bool)` in 12 lines by induction on `k` using `shannonEntropy_le_sum`!
    have hent_subadd : ∀ (m : ℕ) (P : ProbDist (Fin m → Bool)),
        shannonEntropy P ≤ ∑ i : Fin m, shannonEntropy (P.map (fun x => x i)) := by
      intro m
      induction m with
      | zero =>
        intro P
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        -- `Fin 0 → Bool` has 1 element, so `P.pmf = 1` and `shannonEntropy P = 0`!
        have huniq : ∀ x : Fin 0 → Bool, P.pmf x = 1 := by
          intro x
          have h1 := P.sum_one
          rw [Finset.sum_eq_single x (fun y _ hne => absurd (Subsingleton.elim y x) hne)
            (fun h => absurd (Finset.mem_univ _) h)] at h1
          exact h1
        unfold shannonEntropy negPLogP
        have h0 : ∑ x : Fin 0 → Bool, (if P.pmf x ≤ 0 then (0 : ℝ) else -(P.pmf x * log2 (P.pmf x))) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [huniq x, log2]
        have h0' : (∑ x : Fin 0 → Bool, if P.pmf x ≤ 0 then (0 : ℝ) else -P.pmf x * log2 (P.pmf x)) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [huniq x, log2]
        linarith
      | succ m ih =>
        intro P
        let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
          { toFun := fun x => (x 0, fun j => x j.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun x => by funext j; refine Fin.cases ?_ ?_ j <;> simp
            right_inv := fun ⟨b, y⟩ => by ext <;> simp }
        let Q := P.map e
        have hH_eq : shannonEntropy P = shannonEntropy Q := (shannonEntropy_map_equiv e P).symm
        have hQ_sub : shannonEntropy Q ≤ shannonEntropy Q.fst + shannonEntropy Q.snd := by
          have hmi := mutualInfo_nonneg Q
          unfold mutualInfo at hmi
          linarith
        have hQ_fst_eq : Q.fst = P.map (fun x => x 0) := by
          rw [← map_fst_eq_fst, map_comp_eq]; rfl
        have hQ_snd_eq : Q.snd = P.map (fun x j => x j.succ) := by
          rw [← map_snd_eq_snd, map_comp_eq]; rfl
        have hih := ih Q.snd
        have hmap_succ : ∀ j : Fin m, Q.snd.map (fun y => y j) = P.map (fun x => x j.succ) := by
          intro j; rw [hQ_snd_eq, map_comp_eq]; rfl
        simp_rw [hmap_succ] at hih
        rw [hH_eq, Fin.sum_univ_succ, ← hQ_fst_eq]
        linarith
    -- Apply `hent_subadd` to each conditional distribution `P_{X^k | U = u}`!
    have hcond_sub : condEntropy (btBlockXU W₁) ≤
        ∑ i : Fin k, condEntropy ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)) := by
      rw [condEntropy_eq_sum_cond (btBlockXU W₁)]
      simp_rw [condEntropy_eq_sum_cond]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun u _ => ?_
      have hsnd_eq : ∀ i : Fin k,
          ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).snd.pmf u =
            (btBlockXU W₁).snd.pmf u := by
        intro i
        have h : ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).snd =
            (btBlockXU W₁).snd := by
          rw [← map_snd_eq_snd, map_comp_eq, ← map_snd_eq_snd]; rfl
        rw [h]
      by_cases hu : (btBlockXU W₁).snd.pmf u = 0
      · rw [dif_pos hu]
        refine le_of_eq (Finset.sum_eq_zero fun i _ => ?_).symm
        have hi : ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).snd.pmf u = 0 := by
          rw [hsnd_eq i]; exact hu
        rw [dif_pos hi]
      · rw [dif_neg hu]
        let Pu : ProbDist (Fin k → Bool) :=
          { pmf := fun x => (btBlockXU W₁).pmf (x, u) / (btBlockXU W₁).snd.pmf u
            nonneg := fun x => div_nonneg ((btBlockXU W₁).nonneg _) ((btBlockXU W₁).snd.nonneg u)
            sum_one := by rw [← Finset.sum_div]; exact div_self (show (∑ x, (btBlockXU W₁).pmf (x, u)) ≠ 0 from hu) }
        have hsub := hent_subadd k Pu
        have hmap_eq : ∀ i : Fin k,
            Pu.map (fun x => x i) =
              ({ pmf := fun b =>
                  ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).pmf (b, u) /
                  ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).snd.pmf u
                 nonneg := fun b => div_nonneg (ProbDist.nonneg _ _) (ProbDist.nonneg _ _)
                 sum_one := by
                   rw [← Finset.sum_div]
                   exact div_self (show (∑ b, ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).pmf (b, u)) ≠ 0 by
                     change ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).snd.pmf u ≠ 0
                     rw [hsnd_eq i]; exact hu) } : ProbDist Bool) := by
          intro i
          apply probDist_ext; intro b
          dsimp only [Pu]
          rw [hsnd_eq i]
          dsimp only [ProbDist.map]
          rw [Fintype.sum_prod_type, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single u (fun u' _ hne => by simp [Prod.mk.injEq, hne]) (fun h => absurd (Finset.mem_univ _) h)]
          by_cases hx : x i = b <;> simp [hx]
        calc (btBlockXU W₁).snd.pmf u * shannonEntropy Pu
            ≤ (btBlockXU W₁).snd.pmf u * ∑ i : Fin k, shannonEntropy (Pu.map (fun x => x i)) :=
              mul_le_mul_of_nonneg_left hsub ((btBlockXU W₁).snd.nonneg u)
          _ = ∑ i : Fin k, if h : ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).snd.pmf u = 0
                then 0
                else ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).snd.pmf u *
                  shannonEntropy
                    ({ pmf := fun b =>
                        ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).pmf (b, u) /
                        ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).snd.pmf u
                       nonneg := fun b => div_nonneg (ProbDist.nonneg _ _) (ProbDist.nonneg _ _)
                       sum_one := by
                         rw [← Finset.sum_div]
                         exact div_self (show (∑ b, _) ≠ 0 from h) } : ProbDist Bool) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hi : ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).snd.pmf u ≠ 0 := by
                rw [hsnd_eq i]; exact hu
              rw [dif_neg hi, hmap_eq i]
              congr 1; exact (hsnd_eq i).symm
    -- Combine `hH_Xk`, `hH_Xi`, `hcond_sub`
    have hmi_k : mutualInfo (btBlockXU W₁) = shannonEntropy (btBlockXU W₁).fst - condEntropy (btBlockXU W₁) := by
      unfold mutualInfo condEntropy; ring
    have hmi_i : ∀ i : Fin k,
        mutualInfo ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)) =
        shannonEntropy ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)).fst -
        condEntropy ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)) := fun i => by
      unfold mutualInfo condEntropy; ring
    rw [hmi_k, hH_Xk]
    simp_rw [hmi_i, hH_Xi]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  calc ∑ i : Fin k, ∑ u : U, btBlockPU W₁ u * fourierPostA W₁ {i} u ^ 2
      ≤ ∑ i : Fin k, 2 * Real.log 2 *
          mutualInfo ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)) :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = 2 * Real.log 2 *
          ∑ i : Fin k, mutualInfo ((btBlockXU W₁).map (Prod.map (fun x : Fin k → Bool => x i) id)) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * Real.log 2 * mutualInfo (btBlockXU W₁) :=
        mul_le_mul_of_nonneg_left hsubadd (by positivity)
    _ = 2 * btBlockUI W₁ := by unfold btBlockUI; ring


end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
