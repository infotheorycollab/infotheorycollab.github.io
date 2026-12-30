import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.JetShells
import InfoTheory.PaperProofs.QaryGvBoundAlphabet41Support.PairRatio

open Filter Finset
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.QaryGvBoundAlphabet41

/-- The degree bound on nonzero functions implies injectivity of jet
evaluation when the total all-zero vanishing order exceeds the degree. -/
theorem jetEval_injective_of_degree {F K : Type*} [AddCommGroup F] [AddCommGroup K]
    [DecidableEq K] {m n : ℕ} (hm : m < 2 * n) (ev : F →+ (Fin n → K × K))
    (hdegree : ∀ f, f ≠ 0 → ∑ i, prefixLengthTwo (ev f i) 0 ≤ m) :
    Function.Injective ev := by
  intro f g hfg
  by_contra! hne
  have hzero : ev (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  have ht := hdegree (f - g) (sub_ne_zero.mpr hne)
  rw [hzero] at ht
  have hsum : (∑ _i : Fin n, prefixLengthTwo (0 : K × K) 0) = 2 * n := by
    simp [prefixLengthTwo, mul_comm]
  simp only [Pi.zero_apply, hsum] at ht
  omega

/-- In a fixed divisor class, the number of ordered evaluation pairs
with a specified distinct-word profile is the Riemann–Roch space size
times the number of compatible nonzero differences. -/
theorem jetCode_profileCard {F K : Type*} [Fintype F] [AddCommGroup F]
    [AddCommGroup K] [DecidableEq K] {n : ℕ} (ev : F →+ (Fin n → K × K))
    (hev : Function.Injective ev) (x y : Fin n → K × K) (hxy : x ≠ y) :
    let C := (univ : Finset F).image ev
    let profile (i : Fin n) := prefixLengthTwo (x i) (y i)
    ((C ×ˢ C).filter (fun p => ∀ i, profile i = prefixLengthTwo (p.1 i) (p.2 i))).card =
      Fintype.card F * Fintype.card {f : F // f ≠ 0 ∧
        ∀ i, prefixLengthTwo (ev f i) 0 = profile i} := by
  classical
  let C := (univ : Finset F).image ev
  let profile (i : Fin n) := prefixLengthTwo (x i) (y i)
  let e : F × F ↪ (Fin n → K × K) × (Fin n → K × K) :=
    ⟨fun p => (ev p.1, ev p.2), fun _ _ h => Prod.ext
      (hev (congrArg Prod.fst h)) (hev (congrArg Prod.snd h))⟩
  let compat (p : F × F) :=
    p.1 ≠ p.2 ∧ ∀ i, prefixLengthTwo (ev p.1 i) (ev p.2 i) = profile i
  have hpNe (f g : F) (h : ∀ i, prefixLengthTwo (ev f i) (ev g i) = profile i) :
      f ≠ g := by
    rintro rfl
    apply hxy
    funext i
    have hi := h i
    have heq : prefixLengthTwo (ev f i) (ev f i) = 2 :=
      (prefixLengthTwo_eq_two _ _).mpr rfl
    rw [heq] at hi
    exact (prefixLengthTwo_eq_two (x i) (y i)).mp hi.symm
  have hfilter :
      ((C ×ˢ C).filter (fun p => ∀ i, profile i = prefixLengthTwo (p.1 i) (p.2 i))) =
        ((univ : Finset (F × F)).filter compat).map e := by
    ext p
    constructor
    · intro hp
      obtain ⟨hprod, hp⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hprod
      obtain ⟨f, _, hf⟩ := mem_image.mp hx
      obtain ⟨g, _, hg⟩ := mem_image.mp hy
      have hprof (i : Fin n) : prefixLengthTwo (ev f i) (ev g i) = profile i := by
        rw [hf, hg]
        exact (hp i).symm
      exact mem_map.mpr ⟨(f, g), mem_filter.mpr ⟨mem_univ _, hpNe f g hprof, hprof⟩,
        Prod.ext hf hg⟩
    · intro hp
      obtain ⟨fg, hfg, rfl⟩ := mem_map.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mem_image.mpr ⟨fg.1, mem_univ _, rfl⟩
      · exact mem_image.mpr ⟨fg.2, mem_univ _, rfl⟩
      · exact fun i => ((mem_filter.mp hfg).2.2 i).symm
  change ((C ×ˢ C).filter (fun p => ∀ i, profile i = prefixLengthTwo (p.1 i) (p.2 i))).card = _
  rw [hfilter, card_map, ← Fintype.card_subtype compat]
  exact (Fintype.card_congr (profileTranslations ev profile)).trans (Fintype.card_prod _ _)

/-- The exact pair-to-single ratio for a fixed class, before averaging
the compatible difference count over the divisor classes. -/
theorem jetCode_pairSingleRatio {F K : Type*} [Fintype F] [Fintype K]
    [AddCommGroup F] [AddCommGroup K] [DecidableEq K] {n : ℕ}
    (hQ : 1 < Fintype.card K) (ev : F →+ (Fin n → K × K))
    (hev : Function.Injective ev) (x y : Fin n → K × K) (hxy : x ≠ y) :
    let Q := Fintype.card K
    let C := (univ : Finset F).image ev
    let v (i : Fin n) := prefixLengthTwo (x i) (y i)
    let N := Fintype.card {f : F // f ≠ 0 ∧ ∀ i, prefixLengthTwo (ev f i) 0 = v i}
    let s := ∑ i, v i
    let r := (univ.filter (fun i => v i = 2)).card
    (uniformEvent (fun g : Fin n → JetShuffle K => x ∈ C.image (shuffleWord g) ∧
      y ∈ C.image (shuffleWord g))) /
      uniformEvent (fun g : Fin n → JetShuffle K => x ∈ C.image (shuffleWord g)) =
      (N : ℝ) * (((Q : ℝ) ^ s / (Q : ℝ) ^ (2 * n)) / (1 - 1 / (Q : ℝ)) ^ (n - r)) := by
  classical
  dsimp only
  let Q := Fintype.card K
  let C := (univ : Finset F).image ev
  let v (i : Fin n) := prefixLengthTwo (x i) (y i)
  let N := Fintype.card {f : F // f ≠ 0 ∧ ∀ i, prefixLengthTwo (ev f i) 0 = v i}
  let J := ((Q : ℝ) ^ 2) ^ n
  let shell (i : Fin n) := if v i = 0 then (Q - 1) * Q else if v i = 1 then Q - 1 else 1
  have hv (i : Fin n) : v i ≤ 2 := by
    dsimp only [v, prefixLengthTwo]
    split_ifs <;> norm_num
  have hshell (i : Fin n) :
      Fintype.card {p : (K × K) × (K × K) // prefixLengthTwo p.1 p.2 = v i} =
        Q ^ 2 * shell i := jetPairShell_card (v i) (hv i)
  have hcardC : C.card = Fintype.card F := by
    dsimp only [C]
    rw [card_image_of_injective univ hev, card_univ]
  have hF : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr (zero_lt_one.trans hQ)
  have hJ : J ≠ 0 := (pow_pos (pow_pos hQ' 2) n).ne'
  have hp : (∏ i, 1 / (Fintype.card {p : (K × K) × (K × K) //
      prefixLengthTwo p.1 p.2 = v i} : ℝ)) =
      J⁻¹ * ∏ i, ((shell i : ℕ) : ℝ)⁻¹ := by
    simp_rw [hshell, Nat.cast_mul, Nat.cast_pow, one_div, mul_inv, prod_mul_distrib,
      prod_const, card_univ, Fintype.card_fin, inv_pow, J]
  calc
    _ = (N : ℝ) * ∏ i, ((shell i : ℕ) : ℝ)⁻¹ := by
      rw [randomizedCode_pairMembership, randomizedCode_singleMembership,
        jetCode_profileCard ev hev x y hxy, Nat.cast_mul, hcardC, hp]
      change ((Fintype.card F : ℝ) * N * (J⁻¹ * _)) / ((Fintype.card F : ℝ) * J⁻¹) = _
      field_simp [hF, hJ]
    _ = _ := by rw [inverseJetShellProduct hQ v hv]

/-- Average the fixed-class ratio over divisor classes with the common
Riemann–Roch dimension. The shell factor is the same in every class. -/
theorem averagedJetCode_pairSingleRatio {Class K : Type*} [Fintype Class] [Nonempty Class]
    [Fintype K] [AddCommGroup K] [DecidableEq K] {n : ℕ}
    (hQ : 1 < Fintype.card K) (F : Class → Type*) [∀ c, Fintype (F c)]
    [∀ c, AddCommGroup (F c)] (ev : ∀ c, F c →+ (Fin n → K × K))
    (hev : ∀ c, Function.Injective (ev c)) (M : ℕ) (hM : ∀ c, Fintype.card (F c) = M)
    (x y : Fin n → K × K) (hxy : x ≠ y) :
    let Q := Fintype.card K
    let C (c : Class) := (univ : Finset (F c)).image (ev c)
    let v (i : Fin n) := prefixLengthTwo (x i) (y i)
    let N (c : Class) := Fintype.card {f : F c // f ≠ 0 ∧ ∀ i, prefixLengthTwo (ev c f i) 0 = v i}
    let s := ∑ i, v i
    let r := (univ.filter (fun i => v i = 2)).card
    (uniformEvent (fun g : Class × (Fin n → JetShuffle K) =>
      x ∈ (C g.1).image (shuffleWord g.2) ∧ y ∈ (C g.1).image (shuffleWord g.2))) /
      uniformEvent (fun g : Class × (Fin n → JetShuffle K) => x ∈ (C g.1).image (shuffleWord g.2)) =
      ((∑ c, (N c : ℝ)) / (Fintype.card Class : ℝ)) *
        (((Q : ℝ) ^ s / (Q : ℝ) ^ (2 * n)) / (1 - 1 / (Q : ℝ)) ^ (n - r)) := by
  classical
  dsimp only
  let Q := Fintype.card K
  let C (c : Class) := (univ : Finset (F c)).image (ev c)
  let v (i : Fin n) := prefixLengthTwo (x i) (y i)
  let N (c : Class) := Fintype.card {f : F c // f ≠ 0 ∧ ∀ i, prefixLengthTwo (ev c f i) 0 = v i}
  let s := ∑ i, v i
  let r := (univ.filter (fun i => v i = 2)).card
  let B := ((Q : ℝ) ^ s / (Q : ℝ) ^ (2 * n)) / (1 - 1 / (Q : ℝ)) ^ (n - r)
  let π := (M : ℝ) * (((Q : ℝ) ^ 2)^n)⁻¹
  have hM₀ : (0 : ℝ) < M := by
    obtain ⟨c⟩ := (inferInstance : Nonempty Class)
    rw [← hM c]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hQ₀ : (0 : ℝ) < Q := Nat.cast_pos.mpr (zero_lt_one.trans hQ)
  have hπ : 0 < π := mul_pos hM₀ (inv_pos.mpr (pow_pos (pow_pos hQ₀ 2) n))
  have hJ : (Fintype.card Class : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsingle (c : Class) : uniformEvent (fun g : Fin n → JetShuffle K =>
      x ∈ (C c).image (shuffleWord g)) = π := by
    rw [randomizedCode_singleMembership]
    have hC : (C c).card = M := by
      dsimp only [C]
      rw [card_image_of_injective univ (hev c), card_univ, hM c]
    rw [hC]
  have hpair (c : Class) : uniformEvent (fun g : Fin n → JetShuffle K =>
      x ∈ (C c).image (shuffleWord g) ∧ y ∈ (C c).image (shuffleWord g)) = (N c : ℝ) * B * π := by
    have h := jetCode_pairSingleRatio hQ (ev c) (hev c) x y hxy
    dsimp only at h
    change uniformEvent (fun g : Fin n → JetShuffle K =>
      x ∈ (C c).image (shuffleWord g) ∧ y ∈ (C c).image (shuffleWord g)) /
      uniformEvent (fun g : Fin n → JetShuffle K => x ∈ (C c).image (shuffleWord g)) =
        (N c : ℝ) * B at h
    rw [hsingle c] at h
    exact (div_eq_iff hπ.ne').mp h
  rw [uniformProductEvent_average (fun (c : Class) (g : Fin n → JetShuffle K) =>
    x ∈ (C c).image (shuffleWord g) ∧ y ∈ (C c).image (shuffleWord g)),
    uniformProductEvent_average (fun (c : Class) (g : Fin n → JetShuffle K) =>
      x ∈ (C c).image (shuffleWord g))]
  simp_rw [hsingle, hpair, sum_const, nsmul_eq_mul, card_univ, ← sum_mul]
  change (((∑ c, (N c : ℝ)) * B * π) / (Fintype.card Class : ℝ)) /
    (((Fintype.card Class : ℝ) * π) / (Fintype.card Class : ℝ)) =
      ((∑ c, (N c : ℝ)) / (Fintype.card Class : ℝ)) * B
  field_simp [hJ, hπ.ne']
  <;> ring

/-- The coefficient prefactor has the order-two ensemble exponent.
The zeta values enter only through the limits in Proposition 1. -/
theorem orderTwoPrefactor_tendsto {a θ : ℝ} (hθ : 0 < θ) (n m : ℕ → ℕ)
    (hn : Tendsto (fun k => (n k : ℝ)) atTop atTop) (hn₀ : ∀ k, 0 < n k)
    (hm : Tendsto (fun k => (m k : ℝ) / n k) atTop (𝓝 a))
    (Z J : ℕ → ℝ) (hZ : ∀ k, 0 < Z k) (hJ : ∀ k, 0 < J k) :
    let z := Real.exp (-θ) / 49
    (Tendsto (fun k => Real.log (Z k) / n k) atTop (𝓝 (-Real.log (1 - z)))) →
    (Tendsto (fun k => Real.log (J k) / n k) atTop
      (𝓝 ((1/6) * Real.log 49 - Real.log (1 - 1 / 49)))) →
    Tendsto (fun k => Real.log (pairRatioPrefactor 49 θ (Z k) (J k) (n k) (m k)) / n k)
      atTop (𝓝 ((a - 13/6) * Real.log 49 + a * θ)) := by
  dsimp only
  intro hz hj
  have h := pairRatio_prefactor_tendsto
    (Q := 49) (θ := θ) (γ := 1/6) (fun k => (n k : ℝ)) (fun k => (m k : ℝ))
    Z J hn hm hz hj
  have he : (a - 2 - 1 / 6) * Real.log 49 + a * θ = (a - 13 / 6) * Real.log 49 + a * θ := by
    ring
  rw [← he]
  exact h.congr fun k => (pairRatioPrefactor_log (by norm_num) hθ (hZ k) (hJ k) (hn₀ k)).2.symm

/-- A normalized logarithmic limit gives one common vanishing error
in the exponent. The error has no dependence on the prefix profile. -/
theorem exponentialError_of_logLimit (n f : ℕ → ℝ) {a : ℝ}
    (hn : ∀ k, 0 < n k) (hf : ∀ k, 0 < f k)
    (h : Tendsto (fun k => Real.log (f k) / n k) atTop (𝓝 a)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ k, f k = Real.exp (n k * (a + err k)) := by
  let err (k : ℕ) := Real.log (f k) / n k - a
  refine ⟨err, ?_, fun k => ?_⟩
  · simpa only [err, sub_self] using h.sub (tendsto_const_nhds (x := a))
  · have he : n k * (a + err k) = Real.log (f k) := by
      dsimp only [err]
      rw [add_comm a, sub_add_cancel, mul_div_cancel₀ _ (hn k).ne']
    rw [he, Real.exp_log (hf k)]

open Lean in
run_cmd do
  for result in #[``jetEval_injective_of_degree, ``jetCode_profileCard, ``jetCode_pairSingleRatio,
      ``averagedJetCode_pairSingleRatio, ``orderTwoPrefactor_tendsto, ``exponentialError_of_logLimit] do
    for ax in ← collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on disallowed axiom {ax}"

end InfoTheory.PaperProofs.QaryGvBoundAlphabet41
