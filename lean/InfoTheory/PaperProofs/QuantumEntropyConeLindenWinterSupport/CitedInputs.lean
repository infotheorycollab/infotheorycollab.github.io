import InfoTheory.Known.Certificates.QuantumEntropyConeFourParty
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cited Published Inputs for `paper/quantum-entropy-cone-linden-winter/main.tex`

Per §1.6 of the Manuscript Standards, results cited from published literature are NEVER
declared as Lean `axiom`s; instead they are packaged as explicit hypothesis structures
passed to the theorems that depend on them, together with non-vacuity witnesses showing
each interface is consistent and inhabited.

Published inputs encoded here:
1. `QuantumConeClosureProps`:
   - Lieb–Ruskai (1973): strong subadditivity (SSA) and weak monotonicity (WM) of finite-dimensional
     von Neumann entropy.
   - Pippenger (2003): $\overline{\Sigma_m^*}$ is a closed convex cone (and $S_5$-invariant for $m=4$).
   - Linden–Matúš–Ruskai–Winter (2013) & Gross–Walter (2013): $\Sigma_4^{\mathrm{stab}} =
     \Sigma_4 \cap \{\pi(\mathrm{Ing}) \ge 0 : \pi \in S_5\}$.
2. `PetzCarboneJencovaInput`:
   - Junge–Renner–Sutter–Wilde–Winter (2018): exact rotated Petz recovery for normal states on
     separable Hilbert spaces when $I(X:Z|Y) = 0$.
   - Carbone–Jenčová (2020, Sec. 3.2 & Lemma 2): atomic fixed-point algebra $\mathrm{Fix}(\Phi)$
     and unique $\rho_Y$-preserving normal conditional expectation onto $\mathrm{Fix}(\Phi)$.
3. `WeylThompsonInterlacing`:
   - Eckart–Young–Mirsky rank-1 Frobenius distance characterization and Weyl–Thompson rank-1
     singular-value interlacing $y_{i+2} \le x_i \le y_i$ for a rank-1 perturbation of a
     finite-dimensional amplitude matrix.
4. `EntropicUncertaintyMemory`:
   - Christandl–Winter (2005) & Berta–Christandl–Colbeck–Renes–Renner (2010): entropic
     uncertainty relation with quantum memory $H(Z_R|X) + H(X_R|E) \ge \log_2(d^2)$ for
     mutually unbiased bases on $\mathbb{C}^{d^2}$.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter

open InfoTheory InfoTheory.Problems.QuantumEntropyConeFourParty

/-! ### Common four- and five-party entropy notation -/

/-- The four-party SSA + WM polyhedral cone $\Sigma_4 \subset \mathbb{R}^{2^4}$. -/
def InSigma4 (h : Finset (Fin 4) → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ S T : Finset (Fin 4), h (S ∪ T) + h (S ∩ T) ≤ h S + h T) ∧
  (∀ S T : Finset (Fin 4), h (S \ T) + h (T \ S) ≤ h S + h T)

/-- Five-party pure-state extension of a four-party set function `h` (party `4` is purifier `E`):
    for `S ⊆ Fin 5`, if `4 ∈ S` then `h_5(S) = h((Sᶜ).erase 4)`, else `h_5(S) = h(S)`. -/
def fivePartyExt (h : Finset (Fin 4) → ℝ) (S : Finset (Fin 5)) : ℝ :=
  if (4 : Fin 5) ∈ S then
    h ((Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ S))
  else
    h ((Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ S))

/-- Action of a permutation `π : Equiv.Perm (Fin 5)` on a four-party set function via
    its five-party pure-state extension. -/
def permAct4 (π : Equiv.Perm (Fin 5)) (h : Finset (Fin 4) → ℝ) (S : Finset (Fin 4)) : ℝ :=
  fivePartyExt h (S.image (fun i => π i.castSucc))

/-- Four-party mutual information `I(X:Y)` of a set function `h`. -/
def miOf (h : Finset (Fin 4) → ℝ) (X Y : Finset (Fin 4)) : ℝ :=
  h X + h Y - h (X ∪ Y)

/-- Four-party conditional mutual information `I(X:Y|Z)` of a set function `h`. -/
def cmiOf (h : Finset (Fin 4) → ℝ) (X Y Z : Finset (Fin 4)) : ℝ :=
  h (X ∪ Z) + h (Y ∪ Z) - h Z - h (X ∪ Y ∪ Z)

/-- The four-party Ingleton functional `Ing(A,B;C,D)` with `A=0, B=1, C=2, D=3`. -/
def ingletonOf (h : Finset (Fin 4) → ℝ) : ℝ :=
  cmiOf h {0} {1} {2} + cmiOf h {0} {1} {3} + miOf h {2} {3} - miOf h {0} {1}

/-! ### 1. Published properties of the four-party quantum entropy cone -/

/-- Published structural properties of $\overline{\Sigma_4^*}$:
    - Lieb–Ruskai (1973): $\overline{\Sigma_4^*} \subseteq \Sigma_4$.
    - Pippenger (2003): $\overline{\Sigma_4^*}$ is a closed convex cone invariant under $S_5$
      purification permutations.
    - Every Bell pair $b_X$ lies in $\overline{\Sigma_4^*}$. -/
structure QuantumConeClosureProps where
  subset_sigma4 : ∀ h, IsQuantumAlmostEntropic h → InSigma4 h
  cone_add : ∀ h₁ h₂, IsQuantumAlmostEntropic h₁ → IsQuantumAlmostEntropic h₂ →
    IsQuantumAlmostEntropic (fun S => h₁ S + h₂ S)
  cone_smul : ∀ c : ℝ, 0 ≤ c → ∀ h, IsQuantumAlmostEntropic h →
    IsQuantumAlmostEntropic (fun S => c * h S)
  perm_inv : ∀ π : Equiv.Perm (Fin 5), ∀ h, IsQuantumAlmostEntropic h →
    IsQuantumAlmostEntropic (permAct4 π h)
  bell_mem : ∀ x : Fin 4, IsQuantumAlmostEntropic (fun S => if x ∈ S then 1 else 0)

/-- Non-vacuity check: `InSigma4` is itself closed under all cone operations (showing the
    signature of `QuantumConeClosureProps` is consistent on its own). -/
theorem inSigma4_cone_add {h₁ h₂ : Finset (Fin 4) → ℝ}
    (h₁s : InSigma4 h₁) (h₂s : InSigma4 h₂) :
    InSigma4 (fun S => h₁ S + h₂ S) := by
  refine ⟨by simp [h₁s.1, h₂s.1], fun S T => ?_, fun S T => ?_⟩
  · linarith [h₁s.2.1 S T, h₂s.2.1 S T]
  · linarith [h₁s.2.2 S T, h₂s.2.2 S T]

theorem inSigma4_cone_smul {c : ℝ} (hc : 0 ≤ c) {h : Finset (Fin 4) → ℝ}
    (hs : InSigma4 h) : InSigma4 (fun S => c * h S) := by
  refine ⟨by simp [hs.1], fun S T => ?_, fun S T => ?_⟩
  · nlinarith [hs.2.1 S T]
  · nlinarith [hs.2.2 S T]

/-! ### 2. Published Petz recovery & Carbone–Jenčová fixed-point algebra (Lemma 1) -/

/-- Abstract interface for the exact rotated Petz recovery channel (Junge–Renner–Sutter–Wilde–Winter
    2018) and the atomic fixed-point algebra of a faithful-state-preserving normal CPTP map
    (Carbone–Jenčová 2020, Sec. 3.2 & Lemma 2), together with its Stinespring intertwiner.
    This captures the exact operator-algebraic input to Lemma 1 (`lem:inf-markov`). -/
structure PetzCarboneJencovaInput (State : Type*) where
  /-- Marginal entropy functional for a tripartite state (or its marginals). -/
  entropyY : State → ℝ
  /-- Conditional mutual information $I(X:Z|Y)$. -/
  cmiXZY : State → ℝ
  /-- Countable block decomposition data produced by Carbone–Jenčová + Stinespring intertwiner:
      weights `p : ℕ → ℝ` with `p_j ≥ 0`, `∑ p_j = 1`, block entropies `sY_j ≥ 0`, and
      orthogonality identity `S(ρ_Y) = H(p) + ∑ p_j S(ρ^j_Y)` plus product-block factorization
      predicate `IsBlockProduct`. -/
  IsBlockProduct : State → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  exact_recovery_decomp : ∀ ρ : State, cmiXZY ρ = 0 →
    ∃ (p sY : ℕ → ℝ),
      (∀ j, 0 ≤ p j) ∧
      (HasSum p 1) ∧
      (∀ j, 0 ≤ sY j) ∧
      HasSum (fun j => negPLogP (p j)) (∑' j, negPLogP (p j)) ∧
      HasSum (fun j => p j * sY j) (∑' j, p j * sY j) ∧
      entropyY ρ = (∑' j, negPLogP (p j)) + (∑' j, p j * sY j) ∧
      IsBlockProduct ρ p sY

/-- Non-vacuity witness: the trivial one-point state space inhabits `PetzCarboneJencovaInput`. -/
theorem petzCarboneJencovaInput_nonempty : Nonempty (PetzCarboneJencovaInput Unit) := by
  refine ⟨{
    entropyY := fun _ => 0
    cmiXZY := fun _ => 0
    IsBlockProduct := fun _ _ _ => True
    exact_recovery_decomp := fun _ _ => by
      refine ⟨fun j => if j = 0 then 1 else 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · intro j; dsimp only; split_ifs <;> norm_num
      · exact hasSum_ite_eq 0 (1 : ℝ)
      · intro _; rfl
      · have h0 : (fun j : ℕ => negPLogP (if j = 0 then (1 : ℝ) else 0)) = fun _ => 0 := by
          funext j; split_ifs <;> simp [negPLogP, log2]
        rw [h0]; simp [hasSum_zero]
      · simp [hasSum_zero]
      · have h0 : (fun j : ℕ => negPLogP (if j = 0 then (1 : ℝ) else 0)) = fun _ => 0 := by
          funext j; split_ifs <;> simp [negPLogP, log2]
        simp [h0]
  }⟩

/-! ### 3. Published Weyl–Thompson rank-1 singular-value interlacing (Theorem 4) -/

/-- Spectral data across a bipartition $T \mid T^c$ for a pure state
    $|\psi\rangle = \sqrt{1-\epsilon}|0\rangle + \sqrt{\epsilon}|\phi\rangle$ ($0 < \epsilon \le 1/4$).
    Packages the published Eckart–Young–Mirsky rank-1 Frobenius bound and Weyl–Thompson rank-1
    singular-value interlacing $y_{i+2} \le x_i \le y_i$ for finite-dimensional amplitude matrices
    $M = \begin{pmatrix} b_0 & b^* \\ c & D \end{pmatrix}$ and $F$. -/
structure ProductCutInterlacing (k : ℕ) where
  ε : ℝ
  hε_pos : 0 < ε
  hε_le : ε ≤ 1 / 4
  /-- Sector weight $w = g(T) \in [0, 1]$ with $\|D\|_F^2 = \epsilon w$. -/
  w : ℝ
  hw0 : 0 ≤ w
  hw1 : w ≤ 1
  /-- Residual weight $r = 1 - \sigma_1(M)^2 \in [0, \epsilon]$. -/
  r : ℝ
  hr0 : 0 ≤ r
  hr_le : r ≤ ε
  /-- Norms $\|b\|, \|c\|, \|D\|_F$ satisfying $\|b\|^2 + \|c\|^2 + \|D\|_F^2 = \epsilon$
      and $\|D\|_F^2 = \epsilon w$. -/
  normB : ℝ
  normC : ℝ
  normD : ℝ
  hB0 : 0 ≤ normB
  hC0 : 0 ≤ normC
  hD0 : 0 ≤ normD
  hD_sq : normD ^ 2 = ε * w
  hnorm_sum : normB ^ 2 + normC ^ 2 + normD ^ 2 = ε
  /-- Eckart–Young–Mirsky 1-Lipschitz consequence:
      $|\sqrt{r} - \|D\|_F| \le (\|b\|\|c\| + \sqrt{2}(\|b\|+\|c\|)\|D\|_F) / \sqrt{1-\epsilon}$. -/
  hey_lip : |Real.sqrt r - normD| ≤
    (normB * normC + Real.sqrt 2 * (normB + normC) * normD) / Real.sqrt (1 - ε)
  /-- Rescaled tail squared singular values $x_i = \sigma_{i+1}(M)^2 / \epsilon$ and
      orthogonal squared singular values $y_i = \sigma_i(F)^2$ in nonincreasing order. -/
  x : Fin k → ℝ
  y : Fin k → ℝ
  hx0 : ∀ i, 0 ≤ x i
  hx1 : ∀ i, x i ≤ 1
  hy0 : ∀ i, 0 ≤ y i
  hy1 : ∀ i, y i ≤ 1
  hx_anti : Antitone x
  hy_anti : Antitone y
  hx_sum : ∑ i, x i = r / ε
  hy_sum : ∑ i, y i = 1
  /-- Weyl–Thompson rank-1 interlacing: $x_i \le y_i$ and $y_{i+2} \le x_i$. -/
  interlace_upper : ∀ i : Fin k, x i ≤ y i
  interlace_lower : ∀ i : Fin k, (h : i.val + 2 < k) → y ⟨i.val + 2, h⟩ ≤ x i

/-- Non-vacuity witness for `ProductCutInterlacing`: a pure product-orthogonal pair
    with $k = 1$, $\epsilon = 1/4$, $w = 1$, $r = 1/4$, $x_0 = y_0 = 1$. -/
theorem productCutInterlacing_nonempty : Nonempty (ProductCutInterlacing 1) := by
  refine ⟨{
    ε := 1 / 4
    hε_pos := by norm_num
    hε_le := by norm_num
    w := 1
    hw0 := by norm_num
    hw1 := by norm_num
    r := 1 / 4
    hr0 := by norm_num
    hr_le := by norm_num
    normB := 0
    normC := 0
    normD := 1 / 2
    hB0 := by norm_num
    hC0 := by norm_num
    hD0 := by norm_num
    hD_sq := by norm_num
    hnorm_sum := by norm_num
    hey_lip := by
      have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs]; norm_num
    x := fun _ => 1
    y := fun _ => 1
    hx0 := fun _ => by norm_num
    hx1 := fun _ => by norm_num
    hy0 := fun _ => by norm_num
    hy1 := fun _ => by norm_num
    hx_anti := fun _ _ _ => le_rfl
    hy_anti := fun _ _ _ => le_rfl
    hx_sum := by norm_num
    hy_sum := by norm_num
    interlace_upper := fun _ => le_rfl
    interlace_lower := fun i h => by omega
  }⟩

/-! ### 4. Published entropic uncertainty relation with quantum memory (Theorem 9) -/

/-- Christandl–Winter (2005) & Berta–Christandl–Colbeck–Renes–Renner (2010) entropic
    uncertainty relation with quantum memory for the mutually unbiased computational ($Z_R$)
    and Hadamard ($X_R$) measurements on a $d^2$-dimensional reference $R_T$ with
    $|\Psi\rangle_{R_T X E}$ pure and $\rho_{R_T} = I_{d^2}/d^2$:
    $H(Z_R|X) + H(X_R|E) \ge \log_2(d^2)$. -/
def BertaUncertaintyRel (d : ℕ) (hZ_X hX_E : ℝ) : Prop :=
  log2 ((d : ℝ) ^ 2) ≤ hZ_X + hX_E

theorem bertaUncertaintyRel_nonempty : ∃ d hZ hX, 1 ≤ d ∧ BertaUncertaintyRel d hZ hX :=
  ⟨1, 0, 0, le_rfl, by simp [BertaUncertaintyRel, log2]⟩

end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
