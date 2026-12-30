import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.CitedInputs

/-!
# Consequences for linear images, and a separation criterion along `(2^{m+1}, c m)`
-/

open Filter Topology

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

/-- Preimages of semialgebraic sets under polynomial maps are semialgebraic. -/
theorem IsSemialgebraic.preimage {ι κ : Type} (F : κ → MvPolynomial ι ℝ) {S : Set (κ → ℝ)}
    (h : IsSemialgebraic S) :
    IsSemialgebraic {x : ι → ℝ | (fun k => MvPolynomial.eval x (F k)) ∈ S} := by
  induction h with
  | pos p =>
    convert IsSemialgebraic.pos (MvPolynomial.bind₁ F p) using 1
    ext x
    have : MvPolynomial.eval x (MvPolynomial.bind₁ F p) =
        MvPolynomial.eval (fun k => MvPolynomial.eval x (F k)) p := by
      simp only [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_bind₁]
    simp only [Set.mem_ofPred_eq, this]
  | compl _ ih => exact ih.compl
  | inter _ _ ih ih' => exact ih.inter ih'

/-- Eliminating `j` coordinates at once. -/
theorem TarskiSeidenberg.many (hTS : TarskiSeidenberg) (k j : ℕ) (S : Set (Fin (k + j) → ℝ))
    (hS : IsSemialgebraic S) :
    IsSemialgebraic {x : Fin k → ℝ | ∃ y : Fin j → ℝ, Fin.append x y ∈ S} := by
  induction j with
  | zero =>
    convert hS using 1
    ext x
    have h (y : Fin 0 → ℝ) : Fin.append x y = x := by
      funext i; exact Fin.append_left x y i
    simp only [Set.mem_ofPred_eq, h]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨default, h⟩⟩
  | succ j ih =>
    convert ih _ (hTS (k + j) S hS) using 1
    ext x
    have h (y : Fin j → ℝ) (t : ℝ) : Fin.append x (Fin.snoc y t : Fin (j + 1) → ℝ) =
        (Fin.snoc (Fin.append x y) t : Fin (k + j + 1) → ℝ) := Fin.append_snoc _ _ _
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, y (Fin.last j), ?_⟩
      rw [← h, Fin.snoc_init_self]; exact hy
    · rintro ⟨y, t, hy⟩
      exact ⟨Fin.snoc y t, by rw [h]; exact hy⟩

/-- The polynomial of a linear functional. -/
noncomputable def linPoly {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    MvPolynomial ι ℝ := ∑ i, MvPolynomial.C (f (Pi.single i 1)) * MvPolynomial.X i

theorem eval_linPoly {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (linPoly f) = f x := by
  simp only [linPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pi.single i (x i) : ι → ℝ) = x i • Pi.single i (1 : ℝ) := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul, smul_eq_mul, mul_comm]

theorem isSemialgebraic_linear_eq {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (c : ℝ) : IsSemialgebraic {x : ι → ℝ | f x = c} := by
  convert isSemialgebraic_zero (linPoly f - MvPolynomial.C c) using 1
  ext x; simp [eval_linPoly, sub_eq_zero]

/-- Linear images of semialgebraic sets are semialgebraic (given Tarski--Seidenberg). -/
theorem IsSemialgebraic.image_linear (hTS : TarskiSeidenberg) {ι : Type} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (A : (ι → ℝ) →ₗ[ℝ] (Fin k → ℝ)) {S : Set (ι → ℝ)}
    (hS : IsSemialgebraic S) : IsSemialgebraic (A '' S) := by
  let e := Fintype.equivFin ι
  let N := Fintype.card ι
  -- the graph, in the coordinates `(x, y)`
  have h1 : IsSemialgebraic {z : Fin (k + N) → ℝ | (fun i => z (Fin.natAdd k (e i))) ∈ S} := by
    have := hS.preimage (fun i => (MvPolynomial.X (Fin.natAdd k (e i)) : MvPolynomial (Fin (k + N)) ℝ))
    simpa using this
  let L (i : Fin k) : (Fin (k + N) → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj i ∘ₗ A ∘ₗ LinearMap.funLeft ℝ ℝ (fun i => Fin.natAdd k (e i))
      - LinearMap.proj (Fin.castAdd N i)
  have h2 (s : Finset (Fin k)) :
      IsSemialgebraic {z : Fin (k + N) → ℝ | ∀ i ∈ s, L i z = 0} := by
    induction s using Finset.induction_on with
    | empty => simpa using isSemialgebraic_univ
    | insert a s _ ih =>
      convert (isSemialgebraic_linear_eq (L a) 0).inter ih using 1
      ext z; simp
  convert hTS.many k N _ (h1.inter (h2 Finset.univ)) using 1
  ext x
  have hz (y : Fin N → ℝ) : (fun i => Fin.append x y (Fin.natAdd k (e i))) = y ∘ e := by
    funext i; simp
  have hL (y : Fin N → ℝ) (i : Fin k) : L i (Fin.append x y) = A (y ∘ e) i - x i := by
    simp only [L, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, Fin.append_left]
    exact congrArg (fun w => A w i - x i) (hz y)
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h ∘ e.symm, ?_, fun i _ => ?_⟩
    · change (fun i => Fin.append _ _ (Fin.natAdd k (e i))) ∈ S
      rw [hz]; convert hh using 1; funext i; simp
    · rw [hL]
      have : (h ∘ e.symm) ∘ e = h := by funext i; simp
      rw [this, sub_self]
  · rintro ⟨y, hy, hy'⟩
    change (fun i => Fin.append _ _ (Fin.natAdd k (e i))) ∈ S at hy
    rw [hz] at hy
    refine ⟨_, hy, funext fun i => ?_⟩
    have := hy' i (Finset.mem_univ i)
    rw [hL] at this
    linarith

/-! ### Signs along the two test sequences -/

/-- The test points `(2^{m+1}, c m)`. -/
def testPt (c m : ℕ) : Fin 2 → ℝ := ![2 ^ (m + 1), (c * m : ℕ)]

private theorem tendsto_ratio {c : ℕ} (hc : 1 ≤ c) (i i0 k k0 : ℕ)
    (h : i < i0 ∨ i = i0 ∧ k < k0) :
    Tendsto (fun m : ℕ => ((2 : ℝ) ^ (m + 1)) ^ i * ((c * m : ℕ) : ℝ) ^ k /
      (((2 : ℝ) ^ (m + 1)) ^ i0 * ((c * m : ℕ) : ℝ) ^ k0)) atTop (𝓝 0) := by
  have hcm : Tendsto (fun m : ℕ => ((c * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by omega))
  rcases h with h | ⟨rfl, h⟩
  · -- the power of two wins
    have h1 : Tendsto (fun m : ℕ => (c : ℝ) ^ k * ((m : ℝ) ^ k / 2 ^ m)) atTop (𝓝 0) := by
      have := (tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_two : (1 : ℝ) < 2)).const_mul
        ((c : ℝ) ^ k)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ h1
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hz : (1 : ℝ) ≤ ((c * m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
    have ht : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ one_le_two
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : ((c * m : ℕ) : ℝ) ^ k = (c : ℝ) ^ k * (m : ℝ) ^ k := by push_cast; ring
    have e2 : ((2 : ℝ) ^ (m + 1)) ^ i * 2 ^ m ≤ (2 ^ (m + 1)) ^ i0 := by
      calc ((2 : ℝ) ^ (m + 1)) ^ i * 2 ^ m ≤ ((2 : ℝ) ^ (m + 1)) ^ i * 2 ^ (m + 1) := by
            gcongr
            · exact one_le_two
            · omega
        _ = (2 ^ (m + 1)) ^ (i + 1) := by ring
        _ ≤ (2 ^ (m + 1)) ^ i0 := pow_le_pow_right₀ ht h
    have e3 : (1 : ℝ) ≤ ((c * m : ℕ) : ℝ) ^ k0 := one_le_pow₀ hz
    rw [e1]
    have e4 : (0 : ℝ) ≤ (c : ℝ) ^ k * (m : ℝ) ^ k := by positivity
    calc ((2 : ℝ) ^ (m + 1)) ^ i * ((c : ℝ) ^ k * (m : ℝ) ^ k) * 2 ^ m
        = (c : ℝ) ^ k * (m : ℝ) ^ k * (((2 : ℝ) ^ (m + 1)) ^ i * 2 ^ m) := by ring
      _ ≤ (c : ℝ) ^ k * (m : ℝ) ^ k * ((2 ^ (m + 1)) ^ i0 * ((c * m : ℕ) : ℝ) ^ k0) := by
          refine mul_le_mul_of_nonneg_left (e2.trans ?_) e4
          exact le_mul_of_one_le_right (by positivity) e3
  · -- equal powers of two, smaller power of `m`
    have h1 : Tendsto (fun m : ℕ => (((c * m : ℕ) : ℝ) ^ (k0 - k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp hcm)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hz : ((c * m : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.pos_iff_ne_zero.1 (Nat.mul_pos (by omega) (by omega))
    have ht : ((2 : ℝ) ^ (m + 1)) ^ i ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ ht, eq_div_iff (pow_ne_zero _ hz)]
    rw [show ((c * m : ℕ) : ℝ) ^ k0 = ((c * m : ℕ) : ℝ) ^ (k0 - k) * ((c * m : ℕ) : ℝ) ^ k by
      rw [← pow_add]; congr 1; omega]
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ hz)]

/-- A nonzero polynomial has, along `(2^{m+1}, c m)`, eventually the sign of one of its
coefficients, and this coefficient does not depend on `c`. -/
theorem exists_sign (p : MvPolynomial (Fin 2) ℝ) (hp : p ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ c : ℕ, 1 ≤ c →
      ∀ᶠ m : ℕ in atTop, (0 < MvPolynomial.eval (testPt c m) p ↔ 0 < a) := by
  obtain ⟨s0, hs0, hmax⟩ := p.support.exists_max_image
    (fun s : Fin 2 →₀ ℕ => toLex (s 0, s 1)) (MvPolynomial.support_nonempty.2 hp)
  refine ⟨p.coeff s0, MvPolynomial.mem_support_iff.1 hs0, fun c hc => ?_⟩
  set den : ℕ → ℝ := fun m => ((2 : ℝ) ^ (m + 1)) ^ s0 0 * ((c * m : ℕ) : ℝ) ^ s0 1 with hden
  have hpos : ∀ᶠ m in atTop, 0 < den m := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hz : (0 : ℝ) < ((c * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    simp only [hden]; positivity
  have hlim : Tendsto (fun m => MvPolynomial.eval (testPt c m) p / den m) atTop
      (𝓝 (p.coeff s0)) := by
    have h1 (m : ℕ) : MvPolynomial.eval (testPt c m) p / den m =
        ∑ s ∈ p.support, p.coeff s * (((2 : ℝ) ^ (m + 1)) ^ s 0 * ((c * m : ℕ) : ℝ) ^ s 1 / den m) := by
      rw [MvPolynomial.eval_eq', Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fin.prod_univ_two, mul_div_assoc]; rfl
    simp only [h1]
    have h2 : p.coeff s0 = ∑ s ∈ p.support, if s = s0 then p.coeff s0 else 0 := by
      rw [Finset.sum_ite_eq' p.support s0]; simp [hs0]
    rw [h2]
    refine tendsto_finsetSum _ fun s hs => ?_
    by_cases h : s = s0
    · subst h
      rw [if_pos rfl]
      refine (tendsto_const_nhds).congr' ?_
      filter_upwards [hpos] with m hm
      have h1 : ((2 : ℝ) ^ (m + 1)) ^ s 0 * ((c * m : ℕ) : ℝ) ^ s 1 / den m = 1 := div_self hm.ne'
      rw [h1, mul_one]
    · rw [if_neg h]
      have h3 := hmax s hs
      rw [Prod.Lex.toLex_le_toLex] at h3
      have h4 : s 0 < s0 0 ∨ s 0 = s0 0 ∧ s 1 < s0 1 := by
        rcases h3 with h3 | ⟨h3, h3'⟩
        · exact Or.inl h3
        · refine Or.inr ⟨h3, lt_of_le_of_ne h3' fun h5 => h ?_⟩
          ext i; fin_cases i
          · exact h3
          · exact h5
      have h5 := (tendsto_ratio hc _ _ _ _ h4).const_mul (p.coeff s)
      rw [mul_zero] at h5
      exact h5
  have ha : p.coeff s0 ≠ 0 := MvPolynomial.mem_support_iff.1 hs0
  rcases lt_or_gt_of_ne ha with h | h
  · filter_upwards [hlim.eventually_lt_const h, hpos] with m h1 h2
    have := mul_neg_of_neg_of_pos h1 h2
    rw [div_mul_cancel₀ _ h2.ne'] at this
    exact ⟨fun h3 => absurd h3 (not_lt.2 this.le), fun h3 => absurd h3 (not_lt.2 h.le)⟩
  · filter_upwards [hlim.eventually_const_lt h, hpos] with m h1 h2
    have := mul_pos h1 h2
    rw [div_mul_cancel₀ _ h2.ne'] at this
    exact ⟨fun _ => h, fun _ => this⟩

/-- A semialgebraic set in the plane cannot eventually separate `(2^{m+1}, m)` from
`(2^{m+1}, 2m)`. -/
theorem IsSemialgebraic.eventually_iff {S : Set (Fin 2 → ℝ)} (h : IsSemialgebraic S) :
    ∀ᶠ m : ℕ in atTop, (testPt 1 m ∈ S ↔ testPt 2 m ∈ S) := by
  induction h with
  | pos p =>
    by_cases hp : p = 0
    · subst hp; simp
    · obtain ⟨a, -, ha⟩ := exists_sign p hp
      filter_upwards [ha 1 le_rfl, ha 2 one_le_two] with m h1 h2
      exact h1.trans h2.symm
  | compl _ ih => filter_upwards [ih] with m hm using not_congr hm
  | inter _ _ ih ih' => filter_upwards [ih, ih'] with m hm hm' using and_congr hm hm'

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
