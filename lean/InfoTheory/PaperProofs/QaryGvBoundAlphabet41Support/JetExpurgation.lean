import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Expurgation
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.Laplace
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.PairRatio
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.TypeCounting

open Filter Finset
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

open InfoTheory InfoTheory.Bridge

private theorem typeCount_at_coordinate_pos {α : Type*} {n : ℕ}
    (x : Fin n → α) (i : Fin n) : 0 < typeCount x (x i) := by
  classical
  unfold typeCount
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩

/-- The finite expectation of the order-two profile tilt is the exact
Laplace transform with first-prefix mass `b` and full-match mass `c`. -/
theorem pairTilt_sum_eq_orderTwoLaplace {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hmass : ∑ i, p i = 1) (v : ι → ℕ) (hv : ∀ i, v i ≤ 2) (θ : ℝ) :
    (∑ i, p i * pairTilt 49 θ 2 (v i)) =
      orderTwoLaplace (∑ i, if 1 ≤ v i then p i else 0)
        (∑ i, if v i = 2 then p i else 0) θ := by
  let e := Real.exp (-θ)
  let w := Real.exp (-2 * θ) * (48 / (49 - e))
  have htail : (1 - 1 / (49 : ℝ)) / (1 - Real.exp (-θ) / 49) = 48 / (49 - e) := by
    change (1 - 1 / (49 : ℝ)) / (1 - e / 49) = _
    rw [one_sub_div (by norm_num : (49 : ℝ) ≠ 0), one_sub_div (by norm_num : (49 : ℝ) ≠ 0),
      div_div_div_cancel_right₀ (by norm_num : (49 : ℝ) ≠ 0)]
    <;> norm_num
  have hpoint (i : ι) :
      p i * pairTilt 49 θ 2 (v i) = p i +
        (if 1 ≤ v i then p i else 0) * (e - 1) + (if v i = 2 then p i else 0) * (w - e) := by
    have hi := hv i
    obtain h | h | h : v i = 0 ∨ v i = 1 ∨ v i = 2 := by omega
    · simp [h, pairTilt]
    · simp [h, pairTilt, e] <;> ring
    · have harg : (2 : ℝ) * (-θ) = -2 * θ := by ring
      simp only [h, pairTilt, Nat.cast_ofNat, if_true, if_pos (show (1 : ℕ) ≤ 2 by decide),
        pow_one, harg, htail, w]
      ring
  simp_rw [hpoint, sum_add_distrib, ← sum_mul, hmass]
  unfold orderTwoLaplace
  dsimp [e, w]
  ring

/-- At finite blocklength the pair estimate, the type-restricted auxiliary
mass bound, and tensorization give the expected bad-pair bound in Lemma 2. -/
theorem typeRestricted_laplaceBound {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
    {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) {δ θ : ℝ}
    (hδ : 0 < δ) (hδq : δ < 1 - 1 / (q : ℝ)) (hθ : 0 ≤ θ)
    (φ : X → Fin q) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x)
    (P : ProbDist X) (hP : P ∈ typesSet X hn) (hsupp : ∀ x, P.pmf x ≠ 0 → 0 < u x)
    (v : X → X → ℕ) (μ : Ω → ℝ) (C : Ω → Finset (Fin n → X)) {π F : ℝ}
    (hπ : 0 < π) (hF : 0 ≤ F)
    (hsingle : ∀ x, (∑ ω, if x ∈ C ω then μ ω else 0) = π)
    (hpair : ∀ x y, x ≠ y → (∑ ω, if x ∈ C ω ∧ y ∈ C ω then μ ω else 0) ≤
      π * F * ∏ i, pairTilt 49 θ 2 (v (x i) (y i))) :
    let T := typeClass hn P
    let d := Nat.ceil (δ * (n : ℝ))
    let R (ω : Ω) := T.filter (fun x => x ∈ C ω)
    let ESize := ∑ ω, μ ω * ((R ω).card : ℝ)
    let EBad := ∑ ω, μ ω * ((badPairs (R ω) (φ ∘ ·) d).card : ℝ)
    let W := ∑ p : X × X, auxiliaryJetPairMass δ φ u p.1 p.2 * pairTilt 49 θ 2 (v p.1 p.2)
    let c := ∑ x, P.pmf x * Real.log (u x)
    let B := Real.exp (-(n : ℝ) * Real.log q +
      Real.log ((1 - δ) ^ (n - d) * (δ / ((q : ℝ) - 1)) ^ d) + 2 * ((n : ℝ) * c))
    ESize = (T.card : ℝ) * π ∧
      EBad / ESize ≤ (F / (T.card : ℝ)) * (W ^ n / B) := by
  dsimp only
  let T := typeClass hn P
  let d := Nat.ceil (δ * (n : ℝ))
  let R (ω : Ω) := T.filter (fun x => x ∈ C ω)
  let H := badPairs T (φ ∘ ·) d
  let w (p : (Fin n → X) × (Fin n → X)) := ∏ i, pairTilt 49 θ 2 (v (p.1 i) (p.2 i))
  let aux (p : (Fin n → X) × (Fin n → X)) :=
    ∏ i, auxiliaryJetPairMass δ φ u (p.1 i) (p.2 i)
  let W := ∑ p : X × X, auxiliaryJetPairMass δ φ u p.1 p.2 * pairTilt 49 θ 2 (v p.1 p.2)
  let c := ∑ x, P.pmf x * Real.log (u x)
  let B := Real.exp (-(n : ℝ) * Real.log q +
    Real.log ((1 - δ) ^ (n - d) * (δ / ((q : ℝ) - 1)) ^ d) + 2 * ((n : ℝ) * c))
  have hT : T.Nonempty := by
    classical
    unfold typesSet at hP
    obtain ⟨x, _, hx⟩ := mem_image.mp hP
    exact ⟨x, by simpa [T, typeClass] using hx⟩
  have hxType (x : Fin n → X) (hx : x ∈ T) : empiricalType hn x = P := by
    simpa [T, typeClass] using hx
  have huType (x : Fin n → X) (hx : x ∈ T) (i : Fin n) : 0 < u (x i) := by
    apply hsupp
    rw [← hxType x hx]
    change (typeCount x (x i) : ℝ) / n ≠ 0
    exact (div_pos (Nat.cast_pos.mpr (typeCount_at_coordinate_pos x i)) (Nat.cast_pos.mpr hn)).ne'
  have hmin (p : (Fin n → X) × (Fin n → X)) (hp : p ∈ H) : B ≤ aux p := by
    have hp' := mem_filter.mp hp
    have hx := (mem_product.mp hp'.1).1
    have hy := (mem_product.mp hp'.1).2
    exact auxiliaryJetPairMass_lower hq hn hδ hδq φ u p.1 p.2 P
      (hxType p.1 hx) (hxType p.2 hy) (huType p.1 hx) (huType p.2 hy) hp'.2.2.le
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hb : 0 ≤ δ / ((q : ℝ) - 1) := div_nonneg hδ.le (sub_nonneg.mpr hq'.le)
  have hm : 0 ≤ 1 - δ := by linarith [one_div_pos.mpr (zero_lt_one.trans hq')]
  have htilt (t : ℕ) : 0 ≤ pairTilt 49 θ 2 t := by
    have hex : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)
    have hd : 0 < 1 - Real.exp (-θ) / 49 := by linarith
    unfold pairTilt
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (div_nonneg (by norm_num) hd.le) _)
  have hweights (p : (Fin n → X) × (Fin n → X)) : 0 ≤ w p :=
    prod_nonneg fun i _ => htilt (v (p.1 i) (p.2 i))
  have haux (p : (Fin n → X) × (Fin n → X)) : 0 ≤ aux p := by
    unfold aux
    apply prod_nonneg
    intro i _
    unfold auxiliaryJetPairMass
    have hbase : 0 ≤ if φ (p.1 i) ≠ φ (p.2 i) then δ / ((q : ℝ) - 1) else 1 - δ := by
      split_ifs <;> assumption
    exact mul_nonneg (mul_nonneg (mul_nonneg hbase (inv_nonneg.mpr (Nat.cast_nonneg q)))
      (hu _)) (hu _)
  have hsumAux : ∑ p, aux p * w p = W ^ n := by
    dsimp only [aux, w, W]
    simp_rw [← prod_mul_distrib]
    exact pairWeight_tensor (fun p : X × X =>
      auxiliaryJetPairMass δ φ u p.1 p.2 * pairTilt 49 θ 2 (v p.1 p.2))
  have hbound := weightedBadPairs_le H w aux hweights haux (Real.exp_pos _) hmin
  rw [hsumAux] at hbound
  have ⟨hsize, hbad⟩ := typeRestricted_pairRatio T hT μ C (φ ∘ ·) d w hπ
    (fun x _ => hsingle x) (fun p hp => hpair p.1 p.2 (mem_filter.mp hp).2.1)
  exact ⟨hsize, hbad.trans (mul_le_mul_of_nonneg_left hbound (div_nonneg hF (Nat.cast_nonneg _)))⟩

/-- The exact Laplace criterion of Lemma 2, given the finite expected
counts and the corresponding type-class and auxiliary-law exponents. -/
theorem floorRateFromLaplaceCriterion {q : ℕ} (hq : 2 ≤ q) {δ h L Δ θ W : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hW : 0 < W)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hn₀ : ∀ k, 0 < n k)
    (Ω X : ℕ → Type*) [∀ k, Fintype (Ω k)] [∀ k, Nonempty (Ω k)]
    [∀ k, DecidableEq (X k)]
    (codes : (k : ℕ) → Ω k → Finset (X k))
    (imageWord : (k : ℕ) → X k → Fin (n k) → Fin q)
    (p : (k : ℕ) → Ω k → ℝ) (hp : ∀ k ω, 0 ≤ p k ω) (hprob : ∀ k, ∑ ω, p k ω = 1)
    (T B errS errP : ℕ → ℝ) (hT : ∀ k, 0 < T k) (hB : ∀ k, 0 < B k)
    (heS : Tendsto errS atTop (𝓝 0)) (heP : Tendsto errP atTop (𝓝 0))
    (hTLim : Tendsto (fun k => Real.log (T k) / (n k : ℝ)) atTop (𝓝 (Real.log q + h)))
    (hBLim : Tendsto (fun k => Real.log (B k) / (n k : ℝ)) atTop
      (𝓝 (-Real.log q - Real.qaryEntropy q δ - 2 * h))) :
    let H := Real.qaryEntropy q δ
    let a₀ := (13/6 : ℝ) - (H + h) / L
    let a := a₀ + Δ * (Real.log q / L)
    let size (k : ℕ) := ∑ ω, p k ω * ((codes k ω).card : ℝ)
    let bad (k : ℕ) := ∑ ω, p k ω * ((badPairs (codes k ω) (imageWord k)
      (Nat.ceil (δ * (n k : ℝ)))).card : ℝ)
    Δ * Real.log q * (1 + θ / L) + (a₀ * θ + Real.log W) < 0 →
    (∀ k, size k = T k * Real.exp ((n k : ℝ) * ((a - 13/6) * L + errS k))) →
    (∀ k, bad k / size k ≤
      (Real.exp ((n k : ℝ) * ((a - 13/6) * L + a * θ + errP k)) / T k) * (W ^ n k / B k)) →
    qaryGvRate q δ + Δ ≤ floorCodeRate q δ := by
  dsimp only
  intro hcert hsize hbad
  let H := Real.qaryEntropy q δ
  let a₀ := (13/6 : ℝ) - (H + h) / L
  let a := a₀ + Δ * (Real.log q / L)
  let base := (a - 13/6) * L
  let size (k : ℕ) := ∑ ω, p k ω * ((codes k ω).card : ℝ)
  let bad (k : ℕ) := ∑ ω, p k ω * ((badPairs (codes k ω) (imageWord k)
    (Nat.ceil (δ * (n k : ℝ)))).card : ℝ)
  change ∀ k, size k = T k * Real.exp ((n k : ℝ) * (base + errS k)) at hsize
  change ∀ k, bad k / size k ≤
    (Real.exp ((n k : ℝ) * (base + a * θ + errP k)) / T k) * (W ^ n k / B k) at hbad
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqlog : 0 < Real.log q := Real.log_pos hq'
  have hident := laplaceExponent_identities (H := H) (h := h) (Δ := Δ) (θ := θ) (W := W) hq' hL
  let tlim := Real.log q + h
  let blim := -Real.log q - H - 2 * h
  let drift := H + h + base + a * θ + Real.log W
  have hdrift : drift < 0 := by
    change Δ * Real.log q * (1 + θ / L) + (a₀ * θ + Real.log W) < 0 at hcert
    have hphase : drift = Δ * Real.log q * (1 + θ / L) + (a₀ * θ + Real.log W) := hident.2
    exact hphase.trans_lt hcert
  have hpositive (k : ℕ) : 0 < size k := by
    rw [hsize k]
    exact mul_pos (hT k) (Real.exp_pos _)
  have hsizeRate : Tendsto (fun k => Real.log (size k) / ((n k : ℝ) * Real.log q))
      atTop (𝓝 (qaryGvRate q δ + Δ)) := by
    have ht : Tendsto (fun k => Real.log (T k) / (n k : ℝ) + (base + errS k))
        atTop (𝓝 (tlim + base)) := by
      simpa only [add_zero] using hTLim.add ((tendsto_const_nhds (x := base)).add heS)
    have hlim : (tlim + base) / Real.log q = qaryGvRate q δ + Δ := hident.1
    rw [← hlim]
    apply (ht.div_const (Real.log q)).congr
    intro k
    have hk : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn₀ k)).ne'
    rw [hsize k, Real.log_mul (hT k).ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hk, hqlog.ne']
    <;> ring
  let err (k : ℕ) := errP k - (Real.log (T k) / (n k : ℝ) - tlim) -
    (Real.log (B k) / (n k : ℝ) - blim)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, tlim, blim, H, sub_self, sub_zero] using
      (heP.sub (hTLim.sub (tendsto_const_nhds (x := tlim)))).sub
        (hBLim.sub (tendsto_const_nhds (x := blim)))
  have hratio : ∀ᶠ k in atTop, bad k / size k ≤ Real.exp ((n k : ℝ) * (drift + err k)) := by
    refine Eventually.of_forall fun k => (hbad k).trans_eq ?_
    have hk : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn₀ k)).ne'
    have hexponent : (n k : ℝ) * (drift + err k) =
        (n k : ℝ) * (base + a * θ + errP k) - Real.log (T k) +
          (n k : ℝ) * Real.log W - Real.log (B k) := by
      dsimp only [drift, err, tlim, blim]
      field_simp [hk]
      <;> ring
    have hwPow : Real.exp ((n k : ℝ) * Real.log W) = W ^ n k := by
      rw [Real.exp_nat_mul, Real.exp_log hW]
    rw [hexponent, Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log (hT k),
      hwPow, Real.exp_log (hB k)]
    ring
  exact floorRateFromNegativeExponent hq hδ n hn Ω X codes imageWord p hp hprob err herr hdrift
    (Eventually.of_forall hpositive) hratio hsizeRate

/-- Connect the uniform single-word and pair estimates from the jet
ensemble to the manuscript's asymptotic rate conclusion. -/
theorem orderTwoRateFromUniformPairEstimate {X : Type*} [Fintype X] [DecidableEq X]
    {q : ℕ} (hq : 2 ≤ q) {δ Δ θ : ℝ} (hδ : 0 < δ) (hδq : δ < 1 - 1 / (q : ℝ)) (hθ : 0 ≤ θ)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) (hn₀ : ∀ k, 0 < n k)
    (Ω : ℕ → Type*) [∀ k, Fintype (Ω k)] [∀ k, Nonempty (Ω k)]
    (C : (k : ℕ) → Ω k → Finset (Fin (n k) → X))
    (μ : (k : ℕ) → Ω k → ℝ) (hμ : ∀ k ω, 0 ≤ μ k ω) (hprob : ∀ k, ∑ ω, μ k ω = 1)
    (v : X → X → ℕ) (φ : X → Fin q) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x)
    (P : ProbDist X) (hP : ∀ x, P.pmf x = u x / (q : ℝ))
    (errS errP : ℕ → ℝ) (heS : Tendsto errS atTop (𝓝 0)) (heP : Tendsto errP atTop (𝓝 0)) :
    let L := Real.log 49
    let H := Real.qaryEntropy q δ
    let h := -∑ x, P.pmf x * Real.log (u x)
    let a₀ := (13/6 : ℝ) - (H + h) / L
    let a := a₀ + Δ * (Real.log q / L)
    let W := ∑ p : X × X, auxiliaryJetPairMass δ φ u p.1 p.2 * pairTilt 49 θ 2 (v p.1 p.2)
    let π (k : ℕ) := Real.exp ((n k : ℝ) * ((a - 13/6) * L + errS k))
    let F (k : ℕ) := Real.exp ((n k : ℝ) * ((a - 13/6) * L + a * θ + errP k))
    0 < W →
    Δ * Real.log q * (1 + θ / L) + (a₀ * θ + Real.log W) < 0 →
    (∀ k x, (∑ ω, if x ∈ C k ω then μ k ω else 0) = π k) →
    (∀ k x y, x ≠ y → (∑ ω, if x ∈ C k ω ∧ y ∈ C k ω then μ k ω else 0) ≤
      π k * F k * ∏ i, pairTilt 49 θ 2 (v (x i) (y i))) →
    qaryGvRate q δ + Δ ≤ floorCodeRate q δ := by
  dsimp only
  intro hW hphase hsingle hpair
  obtain ⟨types, htype, hzero, hlim⟩ := exists_roundedTypeSequence P n hn hn₀
  let L := Real.log 49
  let H := Real.qaryEntropy q δ
  let h := -∑ x, P.pmf x * Real.log (u x)
  let a₀ := (13/6 : ℝ) - (H + h) / L
  let a := a₀ + Δ * (Real.log q / L)
  let W := ∑ p : X × X, auxiliaryJetPairMass δ φ u p.1 p.2 * pairTilt 49 θ 2 (v p.1 p.2)
  let π (k : ℕ) := Real.exp ((n k : ℝ) * ((a - 13/6) * L + errS k))
  let F (k : ℕ) := Real.exp ((n k : ℝ) * ((a - 13/6) * L + a * θ + errP k))
  let T (k : ℕ) := typeClass (hn₀ k) (types k)
  let R (k : ℕ) (ω : Ω k) := (T k).filter (fun x => x ∈ C k ω)
  let d (k : ℕ) := Nat.ceil (δ * (n k : ℝ))
  let c (k : ℕ) := ∑ x, (types k).pmf x * Real.log (u x)
  let B (k : ℕ) := Real.exp (-(n k : ℝ) * Real.log q +
    Real.log ((1 - δ) ^ (n k - d k) * (δ / ((q : ℝ) - 1)) ^ (d k)) + 2 * ((n k : ℝ) * c k))
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hδ₁ : δ < 1 := by linarith [one_div_pos.mpr hq₀]
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hTs (k : ℕ) : (T k).Nonempty := by
    classical
    obtain ⟨x, _, hx⟩ := (mem_image.mp (htype k))
    exact ⟨x, by simpa [T, typeClass] using hx⟩
  have hTLim : Tendsto (fun k => Real.log ((T k).card : ℝ) / (n k : ℝ)) atTop
      (𝓝 (Real.log q + h)) := by
    have ht := logTypeClass_tendsto n hn hn₀ types P htype hlim
    rw [entropy_uniformLetter P hq₀ u hP] at ht
    simpa only [T, h, sub_eq_add_neg] using ht
  have hBLim : Tendsto (fun k => Real.log (B k) / (n k : ℝ)) atTop
      (𝓝 (-Real.log q - H - 2 * h)) :=
    auxiliaryMassExponent_tendsto hq hδ hδ₁ n hn hn₀ types P u hlim
  have hsupp (k : ℕ) (x : X) (hx : (types k).pmf x ≠ 0) : 0 < u x := by
    by_contra! hno
    have hz := le_antisymm hno (hu x)
    apply hx
    exact hzero k x (by rw [hP x, hz, zero_div])
  have hfinite (k : ℕ) := typeRestricted_laplaceBound hq (hn₀ k) hδ hδq hθ φ u hu (types k)
    (htype k) (hsupp k) v (μ k) (C k) (Real.exp_pos _) (Real.exp_pos _).le (hsingle k) (hpair k)
  exact floorRateFromLaplaceCriterion hq hδ hL hW n hn hn₀ Ω (fun k => Fin (n k) → X)
    R (fun _ => (φ ∘ ·)) μ hμ hprob (fun k => (T k).card) B errS errP
    (fun k => Nat.cast_pos.mpr (hTs k).card_pos) (fun k => Real.exp_pos _)
    heS heP hTLim hBLim hphase (fun k => (hfinite k).1) (fun k => (hfinite k).2)

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
