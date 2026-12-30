import InfoTheory.PaperProofs.BsscSumRateWindow

/-!
# Cited External Literature Inputs for `binary-skew-symmetric-bc-sumrate`

Per Manuscript Standards §1.6, published theorems cited from external literature are exempt
from local formalization and are packaged here as explicit hypothesis structures (never
custom `axiom`s).

## Packaged external theorems
1. `GengJogNairWang13`: Geng–Jog–Nair–Wang (IEEE T-IT 2013, Thm. 1) — for binary-input DMBCs,
   the Marton sum rate is achieved by randomized time division (RTD) and the one-letter dual
   functional `B_T(α, b)` is attained on the constant-auxiliary branches (`U = X` or `V = X`).
2. `AnantharamGohariNair19`: Geng–Gohari–Nair–Yu (IEEE T-IT 2014) & Anantharam–Gohari–Nair
   (IEEE T-IT 2019, eq. (5), Thm. 3) — minimax identity `R_{M,sum}(T) = min_α Φ_T(α)`,
   concave-envelope representation of `Φ_T(α)`, and deterministic cardinality reduction
   `|U| + |V| ≤ |X| + 1` for `B_T(α, b)`.
3. `GohariNair22Thm8`: Gohari–Nair (IEEE T-IT 2022, Thm. 8, eqs. (31f)–(31g)) — coupled
   auxiliary-genie outer bound for two-receiver DMBCs.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-! ### Common Marton and dual functional definitions -/

/-- Sum-rate capacity `C_sum(W) = sup { R₁ + R₂ | (R₁, R₂) ∈ C(W) }` for a general DMBC. -/
noncomputable def bcSumCapacity {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : BroadcastChannel X Y Z) : ℝ :=
  sSup { s : ℝ | ∃ p ∈ bcCapacityRegion W, s = p.1 + p.2 }

/-- Marton sum rate `R_{M,sum}(W) = sup { R₁ + R₂ | (R₁, R₂) ∈ R_M(W) }` for a general DMBC. -/
noncomputable def martonSumRate {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : BroadcastChannel X Y Z) : ℝ :=
  sSup { s : ℝ | ∃ p ∈ martonInnerBound W, s = p.1 + p.2 }

/-- Joint distribution of `(W₀, U, V, X, Y, Z)` induced by `P_{W₀UVX}` and broadcast channel `W`. -/
def bcMartonJoint {X Y Z W₀ U V : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype W₀] [Fintype U] [Fintype V]
    (W : BroadcastChannel X Y Z) (P : ProbDist (W₀ × U × V × X)) :
    ProbDist ((W₀ × U × V × X) × (Y × Z)) where
  pmf z := P.pmf z.1 * W.trans z.1.2.2.2 z.2
  nonneg z := mul_nonneg (P.nonneg z.1) (W.nonneg z.1.2.2.2 z.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one]

/-- Weighted Marton sum-rate functional
`L_W^α(P) = α I(W₀; Y) + (1 - α) I(W₀; Z) + I(U; Y | W₀) + I(V; Z | W₀) - I(U; V | W₀)`. -/
noncomputable def martonWeightedFunc {X Y Z W₀ U V : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype W₀] [Fintype U] [Fintype V]
    (W : BroadcastChannel X Y Z) (α : ℝ) (P : ProbDist (W₀ × U × V × X)) : ℝ :=
  let J := bcMartonJoint W P
  let IW_Y := mutualInfo (J.map (fun z => (z.1.1, z.2.1)))
  let IW_Z := mutualInfo (J.map (fun z => (z.1.1, z.2.2)))
  let IU_Y_W := condMutualInfo (J.map (fun z => (z.1.2.1, z.2.1, z.1.1)))
  let IV_Z_W := condMutualInfo (J.map (fun z => (z.1.2.2.1, z.2.2, z.1.1)))
  let IUV_W := condMutualInfo (P.map (fun t => (t.2.1, t.2.2.1, t.1)))
  α * IW_Y + (1 - α) * IW_Z + IU_Y_W + IV_Z_W - IUV_W

/-- Optimal weighted Marton functional `Φ_W(α) = sup_{P_{W₀UVX}} L_W^α(P)`. -/
noncomputable def martonPhi {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : BroadcastChannel X Y Z) (α : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × X)),
    v = martonWeightedFunc W α P }

/-- Joint distribution of `(U, V, X, Y, Z)` induced by `P_{UVX}` and broadcast channel `W`. -/
def bcDualJoint {X Y Z U V : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V]
    (W : BroadcastChannel X Y Z) (P : ProbDist (U × V × X)) :
    ProbDist ((U × V × X) × (Y × Z)) where
  pmf z := P.pmf z.1 * W.trans z.1.2.2 z.2
  nonneg z := mul_nonneg (P.nonneg z.1) (W.nonneg z.1.2.2 z.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one]

/-- Dual functional of Anantharam–Gohari–Nair (2019) and Huang–Liu–Liu (2026):
`G_W(α, b; P_{UVX}) = -α H(Y) - (1-α) H(Z) + I(U; Y) + I(V; Z) - I(U; V) + E[b(X)]`. -/
noncomputable def dualFuncG {X Y Z U V : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V]
    (W : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (P : ProbDist (U × V × X)) : ℝ :=
  let J := bcDualJoint W P
  let HY := shannonEntropy (J.map (fun z => z.2.1))
  let HZ := shannonEntropy (J.map (fun z => z.2.2))
  let IUY := mutualInfo (J.map (fun z => (z.1.1, z.2.1)))
  let IVZ := mutualInfo (J.map (fun z => (z.1.2.1, z.2.2)))
  let IUV := mutualInfo (P.map (fun t => (t.1, t.2.1)))
  let Eb := ∑ t : U × V × X, P.pmf t * b t.2.2;
  (-α) * HY - (1 - α) * HZ + IUY + IVZ - IUV + Eb

/-- Maximum of the dual functional `B_W(α, b) = sup_{P_{UVX}} G_W(α, b; P_{UVX})`. -/
noncomputable def dualFuncB {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ (kU kV : ℕ) (P : ProbDist (Fin kU × Fin kV × X)),
    v = dualFuncG W α b P }

/-- Product of two broadcast channels `W₁ ⊗ W₂`. -/
def bcProd {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Fintype Z₁] [Fintype Z₂]
    (W₁ : BroadcastChannel X₁ Y₁ Z₁) (W₂ : BroadcastChannel X₂ Y₂ Z₂) :
    BroadcastChannel (X₁ × X₂) (Y₁ × Y₂) (Z₁ × Z₂) where
  trans x yz := W₁.trans x.1 (yz.1.1, yz.2.1) * W₂.trans x.2 (yz.1.2, yz.2.2)
  nonneg x yz := mul_nonneg (W₁.nonneg _ _) (W₂.nonneg _ _)
  sum_one x := by
    let e : (Y₁ × Y₂) × (Z₁ × Z₂) ≃ (Y₁ × Z₁) × (Y₂ × Z₂) :=
      { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        invFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.sum_equiv e (fun y => W₁.trans x.1 (y.1.1, y.2.1) * W₂.trans x.2 (y.1.2, y.2.2))
      (fun p => W₁.trans x.1 p.1 * W₂.trans x.2 p.2) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W₂.sum_one, mul_one, W₁.sum_one]

/-- `n`-fold memoryless product broadcast channel `W^{⊗ n}`. -/
def bcPower {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : BroadcastChannel X Y Z) (n : ℕ) :
    BroadcastChannel (Fin n → X) (Fin n → Y) (Fin n → Z) where
  trans x yz := ∏ i : Fin n, W.trans (x i) (yz.1 i, yz.2 i)
  nonneg x yz := Finset.prod_nonneg (fun i _ => W.nonneg _ _)
  sum_one x := by
    let e : ((Fin n → Y) × (Fin n → Z)) ≃ (Fin n → Y × Z) :=
      { toFun := fun yz i => (yz.1 i, yz.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e (fun y => ∏ i, W.trans (x i) (y.1 i, y.2 i))
      (fun f => ∏ i, W.trans (x i) (f i)) (fun _ => rfl)]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun i _ => W.sum_one (x i))

/-! ### Cited Theorem Hypothesis Structures -/

/-- **Cited input: Geng–Jog–Nair–Wang (IEEE T-IT 2013, Thm. 1).**
For any binary-input DMBC `W`, `martonSumRate W` equals the supremum over finite `W₀` and
`P_{W₀X}` of the randomized-time-division (RTD) objective
`min(I(W₀; Y), I(W₀; Z)) + ∑_w P(w) max(I(X; Y | W₀ = w), I(X; Z | W₀ = w))`,
and `dualFuncB W α b` is attained on the constant-auxiliary branches `U = X` (`V` constant)
or `V = X` (`U` constant). -/
structure GengJogNairWang13 {Y Z : Type*} [Fintype Y] [Fintype Z]
    (W : BroadcastChannel Bool Y Z) : Prop where
  rtd_eq_martonSumRate :
    martonSumRate W =
      sSup { v : ℝ | ∃ (kW : ℕ) (P : ProbDist (Fin kW × Bool)),
        let J := (W.joint P.snd)
        let P_W := P.fst
        let IW_Y := mutualInfo ((bcMartonJoint W (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2)))).map
          (fun z => (z.1.1, z.2.1)))
        let IW_Z := mutualInfo ((bcMartonJoint W (P.map (fun t => (t.1, (0 : Fin 1), (0 : Fin 1), t.2)))).map
          (fun z => (z.1.1, z.2.2)))
        v = min IW_Y IW_Z + ∑ w : Fin kW,
          if hw : P_W.pmf w = 0 then 0 else
            let pw : ProbDist Bool :=
              { pmf := fun x => P.pmf (w, x) / P_W.pmf w
                nonneg := fun x => div_nonneg (P.nonneg (w, x)) (P_W.nonneg w)
                sum_one := by
                  rw [← Finset.sum_div]
                  exact div_self hw }
            P_W.pmf w * max ((Known.Operational.marginalFst W).mutualInfo pw)
              ((Known.Operational.marginalSnd W).mutualInfo pw) }
  dual_binary_branches : ∀ (α : ℝ) (b : Bool → ℝ),
    dualFuncB W α b =
      max
        (sSup { v : ℝ | ∃ P : ProbDist Bool,
          v = dualFuncG W α b (P.map (fun x => (x, (), x))) })
        (sSup { v : ℝ | ∃ P : ProbDist Bool,
          v = dualFuncG W α b (P.map (fun x => ((), x, x))) })

/-- **Cited input: Minimax identity (Geng–Gohari–Nair–Yu 2014; Anantharam–Gohari–Nair 2019).**
For any finite DMBC `W`, `R_{M,sum}(W) = inf_{α ∈ [0, 1]} Φ_W(α)`, attained on `[0, 1]`. -/
structure MinimaxIdentity {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : BroadcastChannel X Y Z) : Prop where
  minimax_eq : martonSumRate W = sInf (martonPhi W '' Set.Icc (0 : ℝ) 1)
  attained : ∃ α ∈ Set.Icc (0 : ℝ) 1, martonPhi W α = martonSumRate W

/-- **Cited input: Anantharam–Gohari–Nair (IEEE T-IT 2019, Thm. 3).**
For any finite DMBC `W` and `α ∈ [0, 1]`, `dualFuncB W α b` is attained by deterministic
encoders `X = f(U, V)` with `|U| + |V| ≤ |X| + 1`. In the published theorem take
`δ₀ = δ₁ = 0`, `γ₂ = 1`, and `λ = α`. The free tilt absorbs the conditional output
entropies when replacing the two input-output mutual informations with output entropies. -/
structure AnantharamGohariNair19Thm3 {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : BroadcastChannel X Y Z) : Prop where
  det_reduction : ∀ (α : ℝ), α ∈ Set.Icc 0 1 → ∀ (b : X → ℝ),
    ∃ (kU kV : ℕ) (f : Fin kU → Fin kV → X) (Puv : ProbDist (Fin kU × Fin kV)),
      kU + kV ≤ Fintype.card X + 1 ∧
      dualFuncB W α b = dualFuncG W α b (Puv.map (fun uv => (uv.1, uv.2, f uv.1 uv.2)))

/-- **Cited input: Gohari–Nair (IEEE T-IT 2022, Thm. 8, eqs. (31f)–(31g)).**
For any DMBC `W` and coupled auxiliary genie channel `X → (Y × Z × J × Ĵ)` matching the
marginals of `W`, every achievable rate pair `(R₁, R₂) ∈ bcCapacityRegion W` satisfies the
coupled-genie inequalities (31f) and (31g) for some finite auxiliaries `(W_a, U_a, V_a)` and
`(W_b, U_b, V_b)` forming Markov chains `(W_a, U_a, V_a) - X - (Y, Z, J, Ĵ)` and
`(W_b, U_b, V_b) - X - (Y, Z, J, Ĵ)` with common input distribution `P_X`. -/
structure GohariNair22Thm8 {X Y Z J Jhat : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype J] [Fintype Jhat]
    (W : BroadcastChannel X Y Z)
    (W_genie : DMC X (Y × Z × J × Jhat)) : Prop where
  sum_rate_bound : ∀ p ∈ bcCapacityRegion W,
    ∃ (kWa kUa kVa kWb kUb kVb : ℕ)
      (P_a : ProbDist (Fin kWa × Fin kUa × Fin kVa × X))
      (P_b : ProbDist (Fin kWb × Fin kUb × Fin kVb × X)),
      P_a.map (fun t => t.2.2.2) = P_b.map (fun t => t.2.2.2) ∧
      let Ja : ProbDist ((Fin kWa × Fin kUa × Fin kVa × X) × (Y × Z × J × Jhat)) :=
        { pmf := fun z => P_a.pmf z.1 * W_genie.trans z.1.2.2.2 z.2
          nonneg := fun z => mul_nonneg (P_a.nonneg z.1) (W_genie.nonneg z.1.2.2.2 z.2)
          sum_one := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, W_genie.sum_one, mul_one, P_a.sum_one] }
      let Jb : ProbDist ((Fin kWb × Fin kUb × Fin kVb × X) × (Y × Z × J × Jhat)) :=
        { pmf := fun z => P_b.pmf z.1 * W_genie.trans z.1.2.2.2 z.2
          nonneg := fun z => mul_nonneg (P_b.nonneg z.1) (W_genie.nonneg z.1.2.2.2 z.2)
          sum_one := by
            rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, W_genie.sum_one, mul_one, P_b.sum_one] }
      let A1 := condMutualInfo (Ja.map (fun z => (z.1.2.1, z.2.1, (z.1.1, z.2.2.2.1)))) +
                condMutualInfo (Ja.map (fun z => (z.1.2.2.2, z.2.2.2.2, (z.1.2.1, z.1.1, z.2.2.2.1))))
      let A2 := condMutualInfo (Ja.map (fun z => (z.1.2.2.1, z.2.2.2.2, (z.1.1, z.2.2.2.1)))) +
                condMutualInfo (Ja.map (fun z => (z.1.2.2.2, z.2.1, (z.1.2.2.1, z.1.1, z.2.2.2.1))))
      let B1 := condMutualInfo (Jb.map (fun z => (z.1.2.1, z.2.2.2.1, (z.1.1, z.2.2.2.2)))) +
                condMutualInfo (Jb.map (fun z => (z.1.2.2.2, z.2.2.1, (z.1.2.1, z.1.1, z.2.2.2.2))))
      let B2 := condMutualInfo (Jb.map (fun z => (z.1.2.2.1, z.2.2.1, (z.1.1, z.2.2.2.2)))) +
                condMutualInfo (Jb.map (fun z => (z.1.2.2.2, z.2.2.2.1, (z.1.2.2.1, z.1.1, z.2.2.2.2))))
      let m0 := min
        (mutualInfo (Jb.map (fun z => ((z.1.1, z.2.2.2.2), z.2.2.2.1))) +
         condMutualInfo (Ja.map (fun z => (z.1.1, z.2.1, z.2.2.2.1))))
        (condMutualInfo (Jb.map (fun z => (z.1.1, z.2.2.1, z.2.2.2.2))) +
         mutualInfo (Ja.map (fun z => ((z.1.1, z.2.2.2.1), z.2.2.2.2))))
      p.1 + p.2 ≤ m0 + A1 + min B1 B2 ∧
      p.1 + p.2 ≤ m0 + B2 + min A1 A2

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate
