import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.SmallGraphs

/-!
# Symmetry-Reduced Cube Fractional Coloring of `Q₁₂` (Theorem 4)

This module proves **Theorem 4** unconditionally (zero cited inputs):
- The 9 explicit sets `I₁, …, I₉ ⊂ V(Q₁₂)³` from Table V are independent in `Q₁₂^{⊠ 3}`
  (kernel-verified by `decide`).
- Symmetrizing with integer numerators `n₁, …, n₉` (denominator `74`, sum `2385`) under
  `Γ = Γ₁ ≀ S₃ ≤ Aut(Q₁₂^{⊠ 3})` yields a fractional cover of `Q₁₂^{⊠ 3}` of total weight `2385 / 74`.
- Consequently `χ_∞(Q₁₂) ≤ (2385 / 74)^{1/3} < 3.1824`, saving more than `0.024` bits per symbol
  relative to `log₂(1 + √5)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity

namespace InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

/-! ## The order-6 automorphism subgroup `Γ₁ ≤ Aut(Q₁₂)` -/

/-- The 6 automorphisms in `Γ₁ ≤ Aut(Q₁₂)` preserving orbits `O_A = {0,2,6}`, `O_B = {3,4,5}`,
`O_C = {1}`. -/
def autQ12Fun : Fin 6 → Fin 7 → Fin 7
  | 0 => ![0, 1, 2, 3, 4, 5, 6]
  | 1 => ![0, 1, 6, 3, 5, 4, 2]
  | 2 => ![2, 1, 0, 4, 3, 5, 6]
  | 3 => ![2, 1, 6, 4, 5, 3, 0]
  | 4 => ![6, 1, 0, 5, 3, 4, 2]
  | 5 => ![6, 1, 2, 5, 4, 3, 0]

def autQ12Inv : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]

theorem autQ12_left_inv : ∀ (g : Fin 6) (v : Fin 7), autQ12Fun (autQ12Inv g) (autQ12Fun g v) = v := by
  decide

theorem autQ12_right_inv : ∀ (g : Fin 6) (v : Fin 7), autQ12Fun g (autQ12Fun (autQ12Inv g) v) = v := by
  decide

theorem autQ12_map_adj : ∀ (g : Fin 6) (u v : Fin 7),
    Q12.Adj (autQ12Fun g u) (autQ12Fun g v) ↔ Q12.Adj u v := by
  decide

/-- Orbit index of a vertex of `Q₁₂`: `0` for `O_A = {0,2,6}`, `1` for `O_B = {3,4,5}`, `2` for `O_C = {1}`. -/
def q12Orbit (v : Fin 7) : Fin 3 :=
  if v = 0 ∨ v = 2 ∨ v = 6 then 0 else if v = 1 then 2 else 1

theorem autQ12_preserves_orbit : ∀ (g : Fin 6) (v : Fin 7), q12Orbit (autQ12Fun g v) = q12Orbit v := by
  decide

/-- Number of `g ∈ Γ₁` mapping `u` to `v`: equals `2` if both in `O_A` or both in `O_B`,
`6` if both equal `1` (`O_C`), and `0` if in different orbits. -/
def orbitStabSize (o : Fin 3) : ℕ := if o = 2 then 6 else 2

theorem autQ12_fiber_card : ∀ (u v : Fin 7),
    (Finset.univ.filter fun g : Fin 6 => autQ12Fun g u = v).card =
      if q12Orbit u = q12Orbit v then orbitStabSize (q12Orbit v) else 0 := by
  decide

/-! ## Wreath-product action `Γ = Γ₁ ≀ S₃` on `V(Q₁₂)³` -/

/-- Index type for `Γ = Γ₁ ≀ S₃`: triples of `Γ₁` elements paired with a permutation of `Fin 3`. -/
abbrev GammaQ12 := (Fin 3 → Fin 6) × Equiv.Perm (Fin 3)

/-- Action of `γ = (g, σ) ∈ Γ` on `x : Fin 3 → Fin 7`. -/
def actGamma (γ : GammaQ12) (x : Fin 3 → Fin 7) : Fin 3 → Fin 7 :=
  fun i => autQ12Fun (γ.1 i) (x (γ.2 i))

def invGamma (γ : GammaQ12) : GammaQ12 :=
  (fun i => autQ12Inv (γ.1 (γ.2.symm i)), γ.2.symm)

theorem actGamma_left_inv (γ : GammaQ12) (x : Fin 3 → Fin 7) :
    actGamma (invGamma γ) (actGamma γ x) = x := by
  funext i
  simp [actGamma, invGamma, autQ12_left_inv]

theorem actGamma_injective (γ : GammaQ12) : Function.Injective (actGamma γ) :=
  Function.LeftInverse.injective (actGamma_left_inv γ)

theorem actGamma_preserves_indep (γ : GammaQ12) {I : Finset (Fin 3 → Fin 7)}
    (hI : IsIndepSet (strongPower Q12 3) I) :
    IsIndepSet (strongPower Q12 3) (I.image (actGamma γ)) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  apply hI x hx y hy
  refine ⟨fun h => hab.1 (congrArg (actGamma γ) h), fun i => ?_⟩
  have hco := hab.2 (γ.2.symm i)
  simp only [actGamma, Equiv.apply_symm_apply] at hco
  rcases hco with heq | hadj
  · left
    have h1 := congrArg (autQ12Fun (autQ12Inv (γ.1 (γ.2.symm i)))) heq
    simpa [autQ12_left_inv] using h1
  · right
    exact (autQ12_map_adj _ _ _).mp hadj

/-- Orbit signature of `x : Fin 3 → Fin 7`: the pair `(count of O_A coords, count of O_B coords)`. -/
def cubeOrbitSig (x : Fin 3 → Fin 7) : ℕ × ℕ :=
  ((Finset.univ.filter fun i : Fin 3 => q12Orbit (x i) = 0).card,
   (Finset.univ.filter fun i : Fin 3 => q12Orbit (x i) = 1).card)

/-- Explicit orbit size `|O_τ|` from signature `(nA, nB)` (`nC = 3 - nA - nB`). -/
def orbitCardOfSig (sig : ℕ × ℕ) : ℕ :=
  match sig with
  | (3, 0) => 27
  | (0, 3) => 27
  | (0, 0) => 1
  | (2, 1) => 81
  | (1, 2) => 81
  | (2, 0) => 27
  | (0, 2) => 27
  | (1, 1) => 54
  | (1, 0) => 9
  | (0, 1) => 9
  | _ => 1

/-- Exact fiber size `|{γ ∈ Γ : actGamma γ x = v}|`: equals `1296 / |O_τ|` when `x, v` share
the same orbit signature, and `0` otherwise. -/
theorem actGamma_fiber_card (x v : Fin 3 → Fin 7) :
    (Finset.univ.filter fun γ : GammaQ12 => actGamma γ x = v).card * orbitCardOfSig (cubeOrbitSig v) =
      if cubeOrbitSig x = cubeOrbitSig v then 1296 else 0 := by
  -- Factor the filter over `σ : Equiv.Perm (Fin 3)` and `g : Fin 3 → Fin 6`:
  -- for each `σ`, the number of `g` with `∀ i, autQ12Fun (g i) (x (σ i)) = v i` is
  -- `∏ i, (if q12Orbit (x (σ i)) = q12Orbit (v i) then orbitStabSize (q12Orbit (v i)) else 0)`.
  have hsplit : (Finset.univ.filter fun γ : GammaQ12 => actGamma γ x = v).card =
      ∑ σ : Equiv.Perm (Fin 3),
        ∏ i : Fin 3, (if q12Orbit (x (σ i)) = q12Orbit (v i) then orbitStabSize (q12Orbit (v i)) else 0) := by
    rw [Finset.card_filter]
    change ∑ γ : (Fin 3 → Fin 6) × Equiv.Perm (Fin 3),
        (if actGamma γ x = v then 1 else 0) = _
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hfun : ∀ g : Fin 3 → Fin 6,
        (if actGamma (g, σ) x = v then (1 : ℕ) else 0) =
        ∏ i : Fin 3, (if autQ12Fun (g i) (x (σ i)) = v i then 1 else 0) := by
      intro g
      by_cases h : actGamma (g, σ) x = v
      · rw [if_pos h]
        have hi : ∀ i, autQ12Fun (g i) (x (σ i)) = v i := fun i => congrFun h i
        simp [hi]
      · rw [if_neg h]
        have hex : ∃ i, autQ12Fun (g i) (x (σ i)) ≠ v i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i, hi⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    simp only [hfun]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (f := fun (i : Fin 3) (g : Fin 6) =>
      if autQ12Fun g (x (σ i)) = v i then (1 : ℕ) else 0)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.card_filter, autQ12_fiber_card]
  rw [hsplit]
  -- Now the expression depends ONLY on `ox := fun i => q12Orbit (x i)` and `ov := fun i => q12Orbit (v i)`
  -- (just `3^3 × 3^3 = 729` cases, verified by `decide`!).
  have hcomb : ∀ (ox ov : Fin 3 → Fin 3),
      (∑ σ : Equiv.Perm (Fin 3),
        ∏ i : Fin 3, (if ox (σ i) = ov i then orbitStabSize (ov i) else 0)) *
      orbitCardOfSig ((Finset.univ.filter fun i : Fin 3 => ov i = 0).card,
                      (Finset.univ.filter fun i : Fin 3 => ov i = 1).card) =
      if ((Finset.univ.filter fun i : Fin 3 => ox i = 0).card,
          (Finset.univ.filter fun i : Fin 3 => ox i = 1).card) =
         ((Finset.univ.filter fun i : Fin 3 => ov i = 0).card,
          (Finset.univ.filter fun i : Fin 3 => ov i = 1).card)
      then 1296 else 0 := by
    decide
  exact hcomb (fun i => q12Orbit (x i)) (fun i => q12Orbit (v i))

/-! ## The 9 explicit independent sets and numerators from Table V -/

/-- Helper to construct a word in `Fin 3 → Fin 7`. -/
def w3 (a b c : Fin 7) : Fin 3 → Fin 7 := ![a, b, c]

def q12Set : Fin 9 → Finset (Fin 3 → Fin 7)
  | 0 => {w3 1 1 1, w3 1 6 3, w3 2 0 4, w3 4 0 0, w3 4 1 3, w3 5 3 4, w3 5 5 2, w3 5 6 1, w3 6 3 0, w3 6 5 3}
  | 1 => {w3 0 2 1, w3 0 4 6, w3 1 2 3, w3 2 2 0, w3 2 4 5, w3 2 6 1, w3 3 5 6, w3 4 5 5, w3 4 6 0, w3 5 1 3, w3 6 6 3}
  | 2 => {w3 1 0 4, w3 1 2 1, w3 2 3 4, w3 4 2 6, w3 4 4 4, w3 5 1 5, w3 5 5 2, w3 5 6 1, w3 6 2 5, w3 6 4 2}
  | 3 => {w3 0 2 2, w3 0 5 4, w3 0 6 4, w3 1 4 2, w3 2 1 3, w3 3 0 0, w3 3 3 5, w3 3 5 6, w3 4 0 2, w3 5 6 1, w3 6 6 6}
  | 4 => {w3 1 2 3, w3 1 6 1, w3 2 2 0, w3 2 4 5, w3 4 5 5, w3 4 6 0, w3 5 0 1, w3 5 1 3, w3 5 3 6, w3 6 5 1, w3 6 6 3}
  | 5 => {w3 0 4 2, w3 3 4 2, w3 5 2 2, w3 5 5 4, w3 5 6 4, w3 6 2 2, w3 6 5 4, w3 6 6 4}
  | 6 => {w3 1 1 4, w3 1 3 6, w3 1 6 2, w3 2 5 5, w3 4 2 4, w3 4 4 3, w3 5 1 2, w3 5 5 1, w3 5 6 0, w3 6 2 2, w3 6 4 0}
  | 7 => {w3 0 4 3, w3 1 0 0, w3 1 1 3, w3 1 3 1, w3 2 3 5, w3 3 0 3, w3 3 3 6, w3 4 2 5, w3 4 4 0, w3 5 1 1}
  | 8 => {w3 0 5 4, w3 1 6 5, w3 2 2 5, w3 2 5 6, w3 2 6 6, w3 3 4 0, w3 4 1 5, w3 4 2 1, w3 4 6 6, w3 5 4 2, w3 6 5 3}

def q12Num : Fin 9 → ℕ := ![74, 846, 250, 117, 495, 90, 126, 180, 207]

theorem q12Num_sum : ∑ s : Fin 9, q12Num s = 2385 := by decide

theorem q12Set_indep : ∀ s : Fin 9, IsIndepSet (strongPower Q12 3) (q12Set s) := by
  decide

/-- The 10 orbit-covering inequalities `∑_s n_s |I_s ∩ O_τ| ≥ 74 |O_τ|` checked for all
10 valid signatures `(nA, nB)` with `nA + nB ≤ 3`. -/
def allOrbitSigs : List (ℕ × ℕ) :=
  [(3, 0), (0, 3), (0, 0), (2, 1), (1, 2), (2, 0), (0, 2), (1, 1), (1, 0), (0, 1)]

theorem cubeOrbitSig_mem (v : Fin 3 → Fin 7) : cubeOrbitSig v ∈ allOrbitSigs := by
  have h : ∀ ov : Fin 3 → Fin 3,
      ((Finset.univ.filter fun i : Fin 3 => ov i = 0).card,
       (Finset.univ.filter fun i : Fin 3 => ov i = 1).card) ∈ allOrbitSigs := by decide
  exact h (fun i => q12Orbit (v i))

theorem q12_orbit_cover_ineq :
    ∀ sig ∈ allOrbitSigs,
      74 * orbitCardOfSig sig ≤
        ∑ s : Fin 9, q12Num s * ((q12Set s).filter fun x => cubeOrbitSig x = sig).card := by
  decide

/-- **Theorem 4, fractional cover bound:** `χ_f(Q₁₂^{⊠ 3}) ≤ 2385 / 74`. -/
theorem fractionalChromatic_Q12_cube_le :
    fractionalChromatic (strongPower Q12 3) ≤ (2385 : ℝ) / 74 := by
  classical
  let J := Fin 9 × GammaQ12
  let S : J → Finset (Fin 3 → Fin 7) := fun p => (q12Set p.1).image (actGamma p.2)
  let w : J → ℝ := fun p => (q12Num p.1 : ℝ) / (74 * 1296 : ℝ)
  have hI : ∀ p : J, IsIndepSet (strongPower Q12 3) (S p) :=
    fun p => actGamma_preserves_indep p.2 (q12Set_indep p.1)
  have hw : ∀ p : J, 0 ≤ w p := fun p => by dsimp [w]; positivity
  have hcov : ∀ v : Fin 3 → Fin 7, 1 ≤ ∑ p : J with v ∈ S p, w p := by
    intro v
    set sig := cubeOrbitSig v
    set orb := orbitCardOfSig sig
    have horb_pos : 0 < orb := by
      have hmem := cubeOrbitSig_mem v
      have : ∀ s ∈ allOrbitSigs, 0 < orbitCardOfSig s := by decide
      exact this sig hmem
    -- Double-count `|{γ : v ∈ γ(I_s)}| = ∑_{x ∈ I_s} |{γ : γ(x) = v}|` (since `γ` is injective!)
    have hcount_s : ∀ s : Fin 9,
        (Finset.univ.filter fun γ : GammaQ12 => v ∈ (q12Set s).image (actGamma γ)).card * orb =
        1296 * ((q12Set s).filter fun x => cubeOrbitSig x = sig).card := by
      intro s
      have hcard_eq : (Finset.univ.filter fun γ : GammaQ12 => v ∈ (q12Set s).image (actGamma γ)).card =
          ∑ x ∈ q12Set s, (Finset.univ.filter fun γ : GammaQ12 => actGamma γ x = v).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        by_cases hv : v ∈ (q12Set s).image (actGamma γ)
        · rw [if_pos hv]
          obtain ⟨x₀, hx₀, hγx₀⟩ := Finset.mem_image.mp hv
          rw [Finset.sum_eq_single x₀]
          · simp [hγx₀]
          · intro x _ hxne
            rw [if_neg]
            intro h; exact hxne (actGamma_injective γ (h.trans hγx₀.symm))
          · intro h; exact absurd hx₀ h
        · rw [if_neg hv]
          symm
          refine Finset.sum_eq_zero fun x hx => if_neg ?_
          intro h; exact hv (Finset.mem_image.mpr ⟨x, hx, h⟩)
      rw [hcard_eq, Finset.sum_mul]
      calc ∑ x ∈ q12Set s, (Finset.univ.filter fun γ : GammaQ12 => actGamma γ x = v).card * orb
          = ∑ x ∈ q12Set s, (if cubeOrbitSig x = sig then 1296 else 0) :=
            Finset.sum_congr rfl fun x _ => actGamma_fiber_card x v
        _ = 1296 * ((q12Set s).filter fun x => cubeOrbitSig x = sig).card := by
            rw [Finset.card_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have hsum_eq : (∑ p : J with v ∈ S p, w p) * (74 * 1296 * (orb : ℝ)) =
        1296 * (∑ s : Fin 9, (q12Num s : ℝ) * (((q12Set s).filter fun x => cubeOrbitSig x = sig).card : ℝ)) := by
      have hprod_sum : ∑ p : J with v ∈ S p, w p =
          ∑ s : Fin 9, ((Finset.univ.filter fun γ : GammaQ12 => v ∈ (q12Set s).image (actGamma γ)).card : ℝ) *
            ((q12Num s : ℝ) / (74 * 1296 : ℝ)) := by
        rw [Finset.sum_filter]
        change ∑ p : Fin 9 × GammaQ12, (if v ∈ S p then w p else 0) = _
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [S, w]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hprod_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcs : ((Finset.univ.filter fun γ : GammaQ12 => v ∈ (q12Set s).image (actGamma γ)).card : ℝ) *
          (orb : ℝ) = 1296 * (((q12Set s).filter fun x => cubeOrbitSig x = sig).card : ℝ) := by
        exact_mod_cast hcount_s s
      calc ((Finset.univ.filter fun γ : GammaQ12 => v ∈ (q12Set s).image (actGamma γ)).card : ℝ) *
            ((q12Num s : ℝ) / (74 * 1296 : ℝ)) * (74 * 1296 * (orb : ℝ))
          = (q12Num s : ℝ) *
            (((Finset.univ.filter fun γ : GammaQ12 => v ∈ (q12Set s).image (actGamma γ)).card : ℝ) *
              (orb : ℝ)) := by ring
        _ = 1296 * ((q12Num s : ℝ) * (((q12Set s).filter fun x => cubeOrbitSig x = sig).card : ℝ)) := by
            rw [hcs]; ring
    have hineq : (74 * orb : ℝ) ≤
        ∑ s : Fin 9, (q12Num s : ℝ) * (((q12Set s).filter fun x => cubeOrbitSig x = sig).card : ℝ) := by
      exact_mod_cast q12_orbit_cover_ineq sig (cubeOrbitSig_mem v)
    have hden_pos : (0 : ℝ) < 74 * 1296 * (orb : ℝ) := by positivity
    have hmul : 1 * (74 * 1296 * (orb : ℝ)) ≤ (∑ p : J with v ∈ S p, w p) * (74 * 1296 * (orb : ℝ)) := by
      rw [hsum_eq]; linarith
    exact le_of_mul_le_mul_right hmul hden_pos
  let C := FractionalCover.ofIndexed S hI w hw (fun v => by convert hcov v)
  have hle := fractionalChromatic_le_cost C
  rw [FractionalCover.cost_ofIndexed S hI w hw (fun v => by convert hcov v)] at hle
  have hcost : ∑ p : J, w p = (2385 : ℝ) / 74 := by
    change ∑ p : Fin 9 × GammaQ12, (q12Num p.1 : ℝ) / (74 * 1296 : ℝ) = _
    rw [Fintype.sum_prod_type]
    have hcardG : (Fintype.card GammaQ12 : ℝ) = 1296 := by
      have hnat : Fintype.card GammaQ12 = 1296 := by
        dsimp only [GammaQ12]
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
        decide
      exact_mod_cast hnat
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardG]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    have hsumR : (∑ s : Fin 9, (q12Num s : ℝ)) = 2385 := by exact_mod_cast q12Num_sum
    rw [hsumR]
    norm_num
  exact hle.trans_eq hcost

/-- **Theorem 4 (Complete Statement):**
`χ_∞(Q₁₂) ≤ (2385 / 74)^{1/3} < 3.1824` and the rate saving relative to `log₂(1 + √5)` is
strictly greater than `0.024` bits per symbol. -/
theorem chiInf_Q12_cube_bound :
    chiInf Q12 ≤ ((2385 : ℝ) / 74) ^ ((1 : ℝ) / 3) ∧
    ((2385 : ℝ) / 74) ^ ((1 : ℝ) / 3) < 3.1824 ∧
    (0.024 : ℝ) < log2 (1 + Real.sqrt 5) - (1 / 3 : ℝ) * log2 (2385 / 74) := by
  have h1 : chiInf Q12 ≤ ((2385 : ℝ) / 74) ^ ((1 : ℝ) / 3) := by
    have h := chiInf_le_fractionalChromatic_rpow Q12 (m := 3) (by decide)
    have hFnn : 0 ≤ fractionalChromatic (strongPower Q12 3) :=
      (zero_le_one).trans (one_le_fractionalChromatic _)
    exact h.trans (by
      simpa using Real.rpow_le_rpow hFnn fractionalChromatic_Q12_cube_le (by positivity : (0 : ℝ) ≤ 1 / 3))
  have h2 : ((2385 : ℝ) / 74) ^ ((1 : ℝ) / 3) < 3.1824 := by
    have hpow : (2385 : ℝ) / 74 < (3.1824 : ℝ) ^ (3 : ℕ) := by norm_num
    have hr := Real.rpow_lt_rpow (by positivity) hpow (by positivity : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3.1824)] at hr
    push_cast at hr
    have h1 : (3 : ℝ) * (1 / 3) = 1 := by norm_num
    rw [h1, Real.rpow_one] at hr
    exact hr
  have h3 : (0.024 : ℝ) < log2 (1 + Real.sqrt 5) - (1 / 3 : ℝ) * log2 (2385 / 74) := by
    have hr5 : (3.236 : ℝ) < 1 + Real.sqrt 5 := by
      have : (2.236 : ℝ) ^ 2 < 5 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
    set R : ℝ := (3.236 : ℝ) ^ (3 : ℕ) / ((2385 : ℝ) / 74)
    have hRpos : 0 < R := by dsimp [R]; norm_num
    have hstep0 : (10514 / 10000 : ℝ) < R := by dsimp [R]; norm_num
    have hstep1 : (12848 / 10000 : ℝ) < (10514 / 10000 : ℝ) ^ (5 : ℕ) := by norm_num
    have hstep2 : (35 / 10 : ℝ) < (12848 / 10000 : ℝ) ^ (5 : ℕ) := by norm_num
    have hstep3 : (2 : ℝ) ^ (9 : ℕ) < (35 / 10 : ℝ) ^ (5 : ℕ) := by norm_num
    have hlog0 : Real.log (10514 / 10000 : ℝ) < Real.log R := Real.log_lt_log (by norm_num) hstep0
    have hlog1 : Real.log (12848 / 10000 : ℝ) < 5 * Real.log (10514 / 10000 : ℝ) := by
      have h := Real.log_lt_log (by norm_num) hstep1; rw [Real.log_pow] at h; push_cast at h; exact h
    have hlog2' : Real.log (35 / 10 : ℝ) < 5 * Real.log (12848 / 10000 : ℝ) := by
      have h := Real.log_lt_log (by norm_num) hstep2; rw [Real.log_pow] at h; push_cast at h; exact h
    have hlog3 : 9 * Real.log 2 < 5 * Real.log (35 / 10 : ℝ) := by
      have h := Real.log_lt_log (by norm_num) hstep3
      rw [Real.log_pow, Real.log_pow] at h; push_cast at h; exact h
    have hlogR : Real.log R = 3 * Real.log (3.236 : ℝ) - Real.log ((2385 : ℝ) / 74) := by
      dsimp [R]; rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have hlog : 9 * Real.log 2 < 125 * (3 * Real.log (3.236 : ℝ) - Real.log ((2385 : ℝ) / 74)) := by
      linarith
    have hlog5 : Real.log (3.236 : ℝ) < Real.log (1 + Real.sqrt 5) :=
      Real.log_lt_log (by norm_num) hr5
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    unfold log2
    rw [show (0.024 : ℝ) = 9 / 375 by norm_num]
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hlog2, add_mul, mul_assoc, div_mul_cancel₀ _ hlog2.ne']
    linarith
  exact ⟨h1, h2, h3⟩

end InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus
