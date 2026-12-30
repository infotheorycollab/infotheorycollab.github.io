import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.ZetaFromRoots
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.JetZetaEstimate
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.TowerDegree
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.DivisorRate

open Filter Finset Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- Cited algebraic-geometry data of an optimal Drinfeld–Vlăduţ tower over
$\mathbb{F}_{49}$ (such as the Garcia–Stichtenoth tower) together with its
Riemann–Roch spaces, principal-divisor quotient, and order-two jet evaluations. -/
structure OrderTwoTower where
  K : Type
  [fieldK : Field K]
  [fintypeK : Fintype K]
  [decEqK : DecidableEq K]
  alphabet : K ≃ Fin 49
  g : ℕ → ℕ
  N : ℕ → ℕ → ℕ
  P : ℕ → ℝ → ℝ
  Z : ℕ → ℝ → ℝ
  J : ℕ → ℝ
  hgenus_atTop : Tendsto (fun k => (g k : ℝ)) atTop atTop
  hgenus : Tendsto (fun k => (g k : ℝ) / (N k 0 : ℝ)) atTop (𝓝 (1 / 6))
  hpoints : ∀ k j, N k 0 ≤ N k j
  u : ∀ k, Fin (2 * g k) → ℂ
  hu : ∀ k i, Complex.normSq (u k i) = 1
  hTrace : ∀ k j, (N k j : ℝ) - 1 - (49 : ℝ) ^ (j + 1) =
    -(Real.sqrt 49 ^ (j + 1)) * ∑ i, (u k i ^ (j + 1)).re
  hPolynomial : ∀ k z, (P k z : ℂ) = ∏ i, (1 - (z : ℂ) * (Real.sqrt 49 * u k i))
  hZFactor : ∀ k z, z ∈ Ioo 0 (1 / 49 : ℝ) → Z k z = P k z / ((1 - z) * (1 - 49 * z))
  hClass : ∀ k, J k = P k 1
  hFunctional : ∀ k, P k 1 = (49 : ℝ) ^ (g k) * P k (1 / 49)
  Place : ℕ → Type
  place : ∀ k, Fin (N k 0) ↪ Place k
  degree : ∀ k, (Place k →₀ ℕ) →+ ℕ
  hplace : ∀ k i a, degree k (Finsupp.single (place k i) a) = a
  [finiteDegree : ∀ k j, Finite {D : Place k →₀ ℕ // degree k D = j}]
  hZetaSum : ∀ k z, z ∈ Ioo 0 (1 / 49 : ℝ) →
    HasSum (fun D : Place k →₀ ℕ => z ^ degree k D) (Z k z)
  G : ℕ → Type
  [groupG : ∀ k, Group (G k)]
  D : ℕ → Type
  [commGroupD : ∀ k, CommGroup (D k)]
  principal : ∀ k, G k →* D k
  constants : ∀ k, (principal k).ker ≃ Kˣ
  signed : ∀ k, (Place k →₀ ℕ) ↪ D k
  Class : ∀ k (m : ℕ), 2 * g k ≤ m → Type
  [fintypeClass : ∀ k m hm, Fintype (Class k m hm)]
  [nonemptyClass : ∀ k m hm, Nonempty (Class k m hm)]
  hClassCard : ∀ k m hm, (Fintype.card (Class k m hm) : ℝ) = J k
  F : ∀ k m hm, Class k m hm → Type
  [fintypeF : ∀ k m hm c, Fintype (F k m hm c)]
  [addCommGroupF : ∀ k m hm c, AddCommGroup (F k m hm c)]
  hDimension : ∀ k m hm c, Fintype.card (F k m hm c) = 49 ^ (m - g k + 1)
  ev : ∀ k m hm c, F k m hm c →+ (Fin (N k 0) → K × K)
  embed : ∀ k m hm c, {f : F k m hm c // f ≠ 0} ↪ G k
  representative : ∀ k m hm, Class k m hm → D k
  classOf : ∀ k m hm, {A : Place k →₀ ℕ // degree k A = m} → Class k m hm
  classEmbedding : ∀ k m hm, Class k m hm ↪ D k ⧸ (principal k).range
  hClassEq : ∀ k m hm A,
    classEmbedding k m hm (classOf k m hm A) = (signed k A.1 : D k ⧸ (principal k).range)
  hRepresentative : ∀ k m hm c,
    classEmbedding k m hm c = (representative k m hm c : D k ⧸ (principal k).range)
  hEffective : ∀ k m hm c u,
    (∃ f : {f : F k m hm c // f ≠ 0}, embed k m hm c f = u) ↔
    ∃ A : {A : Place k →₀ ℕ // degree k A = m},
      principal k u * representative k m hm c = signed k A.1
  hLocal : ∀ k m hm c (f : {f : F k m hm c // f ≠ 0}) (A : {A : Place k →₀ ℕ // degree k A = m}),
    principal k (embed k m hm c f) * representative k m hm c = signed k A.1 →
    ∀ i, prefixLengthTwo (ev k m hm c f.1 i) 0 = min 2 (A.1 (place k i))

attribute [instance] OrderTwoTower.fieldK OrderTwoTower.fintypeK OrderTwoTower.decEqK
  OrderTwoTower.finiteDegree OrderTwoTower.groupG OrderTwoTower.commGroupD
  OrderTwoTower.fintypeClass OrderTwoTower.nonemptyClass
  OrderTwoTower.fintypeF OrderTwoTower.addCommGroupF

namespace OrderTwoTower

theorem cardK (T : OrderTwoTower) : Fintype.card T.K = 49 :=
  (Fintype.card_congr T.alphabet).trans (Fintype.card_fin 49)

/-- Proposition 1 specialized to an optimal Drinfeld–Vlăduţ tower over $\mathbb{F}_{49}$. -/
theorem zetaLimits (T : OrderTwoTower) :
    (∀ j, Tendsto (fun k => (T.N k j : ℝ) / (T.N k 0 : ℝ)) atTop (𝓝 1)) ∧
    (∀ z ∈ Ioo 0 (1 / 49 : ℝ), Tendsto (fun k => Real.log (T.Z k z) / (T.N k 0 : ℝ)) atTop
      (𝓝 (-Real.log (1 - z)))) ∧
    Tendsto (fun k => Real.log (T.J k) / (T.N k 0 : ℝ)) atTop
      (𝓝 ((1 / 6 : ℝ) * Real.log 49 - Real.log (1 - 1 / 49))) := by
  have hsqrt49 : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ : 1 / (Real.sqrt 49 - 1) = (1 / 6 : ℝ) := by rw [hsqrt49]; norm_num
  have h := zetaAsymptoticsFromPointCounts (Q := 49) (by norm_num) T.g T.N T.P T.Z T.J
    T.hgenus_atTop (by rw [hγ]; exact T.hgenus) T.hpoints T.u T.hu T.hTrace
    T.hPolynomial T.hZFactor T.hClass T.hFunctional
  simpa only [hγ] using h

/-- The number of rational places diverges along the tower. -/
theorem rationalPlaces_tendsto_atTop (T : OrderTwoTower) :
    Tendsto (fun k => T.N k 0) atTop atTop := by
  have hratioPos : ∀ᶠ k in atTop, 0 < (T.g k : ℝ) / (T.N k 0 : ℝ) :=
    T.hgenus.eventually_const_lt (by norm_num : (0 : ℝ) < 1 / 6)
  have hn : ∀ᶠ k in atTop, (0 : ℝ) < T.N k 0 := by
    filter_upwards [hratioPos] with k hk
    by_contra! h
    have heq : (T.N k 0 : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    simpa [heq] using hk
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hn
  have hshift := rationalPlaceCount_tendsto_atTop
    (fun k => (T.N (k + k₀) 0 : ℝ)) (fun k => T.g (k + k₀))
    (by norm_num : (0 : ℝ) < 1 / 6) (fun k => hk₀ _ (by omega))
    (T.hgenus_atTop.comp (tendsto_add_atTop_nat k₀))
    (T.hgenus.comp (tendsto_add_atTop_nat k₀))
  have hReal : Tendsto (fun k => (T.N k 0 : ℝ)) atTop atTop :=
    (tendsto_add_atTop_iff_nat k₀).mp hshift
  exact tendsto_natCast_atTop_iff.mp hReal

/-- Order-two jet evaluation is injective whenever the degree is below $2n$. -/
theorem ev_injective (T : OrderTwoTower) (k m : ℕ) (hm : 2 * T.g k ≤ m)
    (hm2 : m < 2 * T.N k 0) (c : T.Class k m hm) :
    Function.Injective (T.ev k m hm c) := by
  apply orderTwoJetEval_injective_of_degree (T.ev k m hm c) hm2
  apply jetDegreeBound_of_effectiveDivisor (T.place k) (T.degree k) (T.hplace k) (T.ev k m hm c)
  intro f hf
  obtain ⟨A, hA⟩ := (T.hEffective k m hm c (T.embed k m hm c ⟨f, hf⟩)).mp ⟨⟨f, hf⟩, rfl⟩
  exact ⟨A.1, A.2, T.hLocal k m hm c ⟨f, hf⟩ A hA⟩

/-- Lemma 1(a), (b), and the finite-step coefficient bound of (c) at each
level of the tower where $0 < n_k$ and $2g_k \le m < 2n_k$. -/
theorem finitePairRatio (T : OrderTwoTower) (k m : ℕ) (hn : 0 < T.N k 0)
    (hm : 2 * T.g k ≤ m) (hm2 : m < 2 * T.N k 0) {θ : ℝ} (hθ : 0 < θ) :
    let Q : ℝ := 49
    let J : ℝ := Fintype.card (T.Class k m hm)
    let M : ℕ := 49 ^ (m - T.g k + 1)
    let A (v : Fin (T.N k 0) → ℕ) (j : ℕ) : ℝ :=
      residualDivisorCount (T.place k) (T.degree k) v j
    let C (c : T.Class k m hm) := (univ : Finset (T.F k m hm c)).image (T.ev k m hm c)
    let single (x : Fin (T.N k 0) → T.K × T.K) :=
      uniformEvent (fun w : T.Class k m hm × (Fin (T.N k 0) → JetShuffle T.K) =>
        x ∈ (C w.1).image (shuffleWord w.2))
    let pair (x y : Fin (T.N k 0) → T.K × T.K) :=
      uniformEvent (fun w : T.Class k m hm × (Fin (T.N k 0) → JetShuffle T.K) =>
        x ∈ (C w.1).image (shuffleWord w.2) ∧ y ∈ (C w.1).image (shuffleWord w.2))
    (∀ v : Fin (T.N k 0) → ℕ, (∀ i, v i ≤ 2) →
      (∑ c, (Fintype.card {f : T.F k m hm c // f ≠ 0 ∧
        ∀ i, prefixLengthTwo (T.ev k m hm c f i) 0 = v i} : ℝ)) / J =
      (Q - 1) / J * (if (∑ i, v i) ≤ m then A v (m - ∑ i, v i) else 0)) ∧
    (∀ x, single x = (M : ℝ) * ((Q ^ 2) ^ (T.N k 0))⁻¹) ∧
    (∀ x y, x ≠ y →
      let v (i : Fin (T.N k 0)) := prefixLengthTwo (x i) (y i)
      let s := ∑ i, v i
      let r := (univ.filter (fun i => v i = 2)).card
      pair x y / single x =
        ((Q - 1) / J * (if s ≤ m then A v (m - s) else 0)) *
          ((Q ^ s / Q ^ (2 * T.N k 0)) / (1 - 1 / Q) ^ (T.N k 0 - r))) ∧
    (∀ x y, x ≠ y →
      pair x y / single x ≤
        pairRatioPrefactor Q θ (T.Z k (Real.exp (-θ) / 49)) J (T.N k 0) m *
          ∏ i, pairTilt Q θ 2 (prefixLengthTwo (x i) (y i))) := by
  dsimp only
  have hK : Fintype.card T.K = 49 := T.cardK
  have hKR : (Fintype.card T.K : ℝ) = 49 := by exact_mod_cast hK
  have hQ : 1 < Fintype.card T.K := by omega
  have hCounts : ∀ v : Fin (T.N k 0) → ℕ, (∀ i, v i ≤ 2) →
      (∑ c, (Fintype.card {f : T.F k m hm c // f ≠ 0 ∧
        ∀ i, prefixLengthTwo (T.ev k m hm c f i) 0 = v i} : ℝ)) /
        (Fintype.card (T.Class k m hm) : ℝ) =
      ((Fintype.card T.K - 1 : ℕ) : ℝ) / (Fintype.card (T.Class k m hm) : ℝ) *
        (if (∑ i, v i) ≤ m then
          (residualDivisorCount (T.place k) (T.degree k) v (m - ∑ i, v i) : ℝ) else 0) :=
    fun v hv => exactDifferenceCount_of_principalData (T.place k) (T.degree k) (T.hplace k)
      (T.F k m hm) (fun c f => T.ev k m hm c f) (T.embed k m hm) (T.principal k) (T.constants k)
      (T.representative k m hm) (T.classOf k m hm) (T.signed k) (T.classEmbedding k m hm)
      (T.hClassEq k m hm) (T.hRepresentative k m hm) (T.hEffective k m hm) (T.hLocal k m hm) v hv
  have hzmem : Real.exp (-θ) / 49 ∈ Ioo 0 (1 / 49 : ℝ) := by
    refine ⟨by positivity, ?_⟩
    exact div_lt_div_of_pos_right (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hθ)) (by norm_num)
  have hZ : HasSum (fun D : T.Place k →₀ ℕ =>
      (Real.exp (-θ) / (Fintype.card T.K : ℝ)) ^ T.degree k D) (T.Z k (Real.exp (-θ) / 49)) := by
    rw [hKR]
    exact T.hZetaSum k _ hzmem
  have hAvg := averagedJetCode_from_effectiveDivisors hn hQ (T.F k m hm) (T.ev k m hm)
    (T.ev_injective k m hm hm2) (49 ^ (m - T.g k + 1)) (T.hDimension k m hm)
    (T.place k) (T.degree k) (T.hplace k) hθ hZ hCounts
  dsimp only at hAvg
  have h48 : ((Fintype.card T.K - 1 : ℕ) : ℝ) = (49 : ℝ) - 1 := by
    rw [hK]; norm_num
  refine ⟨fun v hv => by simpa only [h48] using hCounts v hv, ?_, ?_, ?_⟩
  · simpa only [hKR] using hAvg.1
  · simpa only [hKR] using hAvg.2.1
  · simpa only [hKR] using hAvg.2.2

/-- Lemma 1(c): uniform asymptotic pair-ratio bound along the tail of the tower
for any degree ratio $a \in (1/3, 2)$ and tilt $\theta > 0$. -/
theorem asymptoticPairRatio (T : OrderTwoTower) {a θ : ℝ}
    (ha₀ : 1 / 3 < a) (ha₁ : a < 2) (hθ : 0 < θ) :
    ∃ k₀ : ℕ, ∃ hm : ∀ k, 2 * T.g (k + k₀) ≤ ⌊a * (T.N (k + k₀) 0 : ℝ)⌋₊,
      ∃ errSingle errPair : ℕ → ℝ,
        Tendsto errSingle atTop (𝓝 0) ∧ Tendsto errPair atTop (𝓝 0) ∧
        (∀ k, 0 < T.N (k + k₀) 0) ∧
        let n (k : ℕ) := T.N (k + k₀) 0
        let m (k : ℕ) := ⌊a * (n k : ℝ)⌋₊
        let Ω (k : ℕ) := T.Class (k + k₀) (m k) (hm k) × (Fin (n k) → JetShuffle T.K)
        let code (k : ℕ) (ω : Ω k) :=
          (((univ : Finset (T.F (k + k₀) (m k) (hm k) ω.1)).image
            (T.ev (k + k₀) (m k) (hm k) ω.1)).image (shuffleWord ω.2)).map
            (jetWordRelabel T.alphabet).toEmbedding
        let μ (k : ℕ) (_ : Ω k) : ℝ := 1 / Fintype.card (Ω k)
        (∀ k ω, 0 ≤ μ k ω) ∧ (∀ k, (∑ ω, μ k ω) = 1) ∧
        (∀ k x, (∑ ω, if x ∈ code k ω then μ k ω else 0) =
          Real.exp ((n k : ℝ) * ((a - 13/6) * Real.log 49 + errSingle k))) ∧
        (∀ k x y, x ≠ y →
          (∑ ω, if x ∈ code k ω ∧ y ∈ code k ω then μ k ω else 0) ≤
            Real.exp ((n k : ℝ) * ((a - 13/6) * Real.log 49 + errSingle k)) *
            Real.exp ((n k : ℝ) * ((a - 13/6) * Real.log 49 + a * θ + errPair k)) *
              ∏ i, pairTilt 49 θ 2 (prefixLengthTwo (x i) (y i))) := by
  have hnAtTop := T.rationalPlaces_tendsto_atTop
  obtain ⟨hmTendsto, hTail⟩ := orderTwoDegree_asymptotics (fun k => T.N k 0) T.g ha₀ ha₁
    hnAtTop T.hgenus
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hTail
  let n (k : ℕ) := T.N (k + k₀) 0
  let m (k : ℕ) := ⌊a * (n k : ℝ)⌋₊
  let g (k : ℕ) := T.g (k + k₀)
  have hshift := tendsto_add_atTop_nat k₀
  have hn₀ (k : ℕ) : 0 < n k := (hk₀ (k + k₀) (by omega)).1
  have h2gm (k : ℕ) : 2 * g k ≤ m k := (hk₀ (k + k₀) (by omega)).2.1
  have hm2n (k : ℕ) : m k < 2 * n k := (hk₀ (k + k₀) (by omega)).2.2
  have hmg (k : ℕ) : g k ≤ m k := by have := h2gm k; omega
  have hzmem : Real.exp (-θ) / 49 ∈ Ioo 0 (1 / 49 : ℝ) :=
    ⟨by positivity, div_lt_div_of_pos_right (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hθ)) (by norm_num)⟩
  have hZpos (k : ℕ) : 0 < T.Z (k + k₀) (Real.exp (-θ) / 49) :=
    zero_lt_one.trans_le (effectiveDivisorZeta_one_le (T.degree (k + k₀)) hzmem.1.le
      (T.hZetaSum (k + k₀) _ hzmem))
  have ⟨_, hZlim, hJlim⟩ := T.zetaLimits
  have hZtendsto : Tendsto (fun k => Real.log (T.Z (k + k₀) (Real.exp (-θ) / 49)) / (n k : ℝ))
      atTop (𝓝 (-Real.log (1 - Real.exp (-θ) / 49))) :=
    (hZlim _ hzmem).comp hshift
  have hJtendsto : Tendsto (fun k => Real.log (Fintype.card (T.Class (k + k₀) (m k) (h2gm k)) : ℝ) /
      (n k : ℝ)) atTop (𝓝 ((1 / 6 : ℝ) * Real.log 49 - Real.log (1 - 1 / 49))) := by
    refine (hJlim.comp hshift).congr fun k => ?_
    rw [T.hClassCard (k + k₀) (m k) (h2gm k)]
    rfl
  have hCounts (k : ℕ) (v : Fin (n k) → ℕ) (hv : ∀ i, v i ≤ 2) :
      (∑ c, (Fintype.card {f : T.F (k + k₀) (m k) (h2gm k) c // f ≠ 0 ∧
        ∀ i, prefixLengthTwo (T.ev (k + k₀) (m k) (h2gm k) c f i) 0 = v i} : ℝ)) /
        (Fintype.card (T.Class (k + k₀) (m k) (h2gm k)) : ℝ) =
      (49 - 1) / (Fintype.card (T.Class (k + k₀) (m k) (h2gm k)) : ℝ) *
        (if (∑ i, v i) ≤ m k then
          (residualDivisorCount (T.place (k + k₀)) (T.degree (k + k₀)) v (m k - ∑ i, v i) : ℝ)
        else 0) :=
    (T.finitePairRatio (k + k₀) (m k) (hn₀ k) (h2gm k) (hm2n k) hθ).1 v hv
  have hSeries (k : ℕ) (v : Fin (n k) → ℕ) (hv : ∀ i, v i ≤ 2) :
      Summable (fun j => (residualDivisorCount (T.place (k + k₀)) (T.degree (k + k₀)) v j : ℝ) *
        (Real.exp (-θ) / 49) ^ j) ∧
      (∑' j, (residualDivisorCount (T.place (k + k₀)) (T.degree (k + k₀)) v j : ℝ) *
        (Real.exp (-θ) / 49) ^ j) =
        T.Z (k + k₀) (Real.exp (-θ) / 49) *
          (1 - Real.exp (-θ) / 49) ^ (n k - (univ.filter (fun i => v i = 2)).card) := by
    have hz₁ : Real.exp (-θ) / 49 < 1 := hzmem.2.trans (by norm_num)
    have h := hasSum_residualDivisorCount (T.place (k + k₀)) (T.degree (k + k₀))
      (T.hplace (k + k₀)) v hv hzmem.1.le hz₁ (T.hZetaSum (k + k₀) _ hzmem)
    exact ⟨h.summable, h.tsum_eq⟩
  obtain ⟨errSingle, errPair, hs₀, hp₀, hμ, hprob, hsingle, hpair⟩ :=
    divisorEnsemble_membershipExponents T.alphabet hθ n m g
      (tendsto_natCast_atTop_atTop.comp (hnAtTop.comp hshift)) hn₀ hmg
      (hmTendsto.comp hshift) (T.hgenus.comp hshift)
      (fun k => T.Class (k + k₀) (m k) (h2gm k))
      (fun k c => T.F (k + k₀) (m k) (h2gm k) c)
      (fun k c => T.ev (k + k₀) (m k) (h2gm k) c)
      (fun k c => T.ev_injective (k + k₀) (m k) (h2gm k) (hm2n k) c)
      (fun k c => T.hDimension (k + k₀) (m k) (h2gm k) c)
      (fun k => T.Z (k + k₀) (Real.exp (-θ) / 49)) hZpos
      (fun k v j => (residualDivisorCount (T.place (k + k₀)) (T.degree (k + k₀)) v j : ℝ))
      (fun _ _ _ => Nat.cast_nonneg _) hZtendsto hJtendsto hCounts hSeries
  exact ⟨k₀, h2gm, errSingle, errPair, hs₀, hp₀, hn₀, hμ, hprob, hsingle, hpair⟩

end OrderTwoTower

open Lean in
run_cmd do
  for result in #[``OrderTwoTower.zetaLimits, ``OrderTwoTower.rationalPlaces_tendsto_atTop,
      ``OrderTwoTower.ev_injective, ``OrderTwoTower.finitePairRatio,
      ``OrderTwoTower.asymptoticPairRatio] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
