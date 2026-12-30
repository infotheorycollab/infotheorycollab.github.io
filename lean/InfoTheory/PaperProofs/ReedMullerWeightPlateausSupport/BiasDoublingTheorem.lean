import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.FixedDegreeCumulative
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.AffineBiasReduction
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.KasamiTokuraBias

/-! All-degree level-`(d - 1)` exact-weight bias-doubling formula and
Kasami–Tokura matching criterion (Theorem 5). -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (reedMullerCode_mono)
open CssStabilizerGvBarriers ReedMullerGeneralDmc
open Asymptotics Filter Finset Set
open scoped BigOperators Classical

/-- No cost-`d` degree-`d` template with positive effective codimension can have
relative weight strictly less than `1/2` (its relative weight is exactly `1/2`). -/
theorem cost_d_template_relWeight_eq_half {d : ℕ} (hd : 1 ≤ d) (H : WeightedTemplate d d)
    (hpos : 0 < H.effectiveCodim) : H.relWeight = 1 / 2 := by
  obtain ⟨r, T₀, hT₀, hr₀⟩ := exists_active_z_of_pos_codim H hpos
  let zr : Fin (H.ny + H.nz) := Fin.natAdd H.ny r
  -- Any monomial T ∈ H.monomials containing zr must equal {zr}
  have huniq : ∀ T ∈ H.monomials, zr ∈ T → T = {zr} := by
    intro T hT hzr
    ext a
    simp only [Finset.mem_singleton]
    constructor
    · intro ha
      by_contra hne
      have hcost := H.deg_le T hT
      unfold monomialCost at hcost
      have hsub : ({a, zr} : Finset (Fin (H.ny + H.nz))) ⊆ T := by
        intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact ha
        · rw [Finset.mem_singleton.1 hu]; exact hzr
      have hsum := Finset.sum_le_sum_of_subset (f := templateCost H.ny H.nz d) hsub
      rw [Finset.sum_pair hne] at hsum
      have hczr : templateCost H.ny H.nz d zr = d := by simp [templateCost, zr]
      have hca : 1 ≤ templateCost H.ny H.nz d a := by
        refine Fin.addCases (fun _ => by simp [templateCost]) (fun _ => by simpa [templateCost] using hd) a
      omega
    · rintro rfl; exact hzr
  -- Therefore flipping zr toggles xorMonomialSum H.monomials by +1
  let e_zr : BitVector (H.ny + H.nz) := Pi.single zr (1 : ZMod 2)
  have hflip (x : BitVector (H.ny + H.nz)) :
      xorMonomialSum H.monomials (x + e_zr) = xorMonomialSum H.monomials x + 1 := by
    have hd_eq := congrFun (xorMonomialSum_coord_deriv H.monomials zr) x
    have hfilt : (H.monomials.filter (zr ∈ ·)).image (·.erase zr) = {∅} := by
      ext U
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨T, ⟨hT, hzr⟩, rfl⟩
        rw [huniq T hT hzr]; simp
      · rintro rfl
        exact ⟨T₀, ⟨hT₀, hr₀⟩, by rw [huniq T₀ hT₀ hr₀]; simp⟩
    rw [hfilt] at hd_eq
    have hone : xorMonomialSum ({∅} : Finset (Finset (Fin (H.ny + H.nz)))) x = 1 := by
      simp [xorMonomialSum]
    rw [hone] at hd_eq
    have h2 (a b : ZMod 2) (h : a + b = 1) : a = b + 1 :=
      (by decide : ∀ a b : ZMod 2, a + b = 1 → a = b + 1) a b h
    exact h2 _ _ hd_eq
  -- Hence booleanBias (xorMonomialSum H.monomials) = 0
  have hbias0 : booleanBias (xorMonomialSum H.monomials) = 0 := by
    unfold booleanBias
    have hsum : ∑ x : BitVector (H.ny + H.nz), signChar (xorMonomialSum H.monomials x) = 0 := by
      have hshift : ∑ x : BitVector (H.ny + H.nz), signChar (xorMonomialSum H.monomials (x + e_zr)) =
          ∑ x : BitVector (H.ny + H.nz), signChar (xorMonomialSum H.monomials x) := by
        refine Finset.sum_bij (fun x _ => x + e_zr) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun y _ => ⟨y - e_zr, Finset.mem_univ _, sub_add_cancel _ _⟩)
          (fun _ _ => rfl)
      have hneg : ∑ x : BitVector (H.ny + H.nz), signChar (xorMonomialSum H.monomials (x + e_zr)) =
          -(∑ x : BitVector (H.ny + H.nz), signChar (xorMonomialSum H.monomials x)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hflip x, signChar_add]
        have h1 : signChar (1 : ZMod 2) = -1 := by unfold signChar; exact if_neg (by decide)
        rw [h1]; ring
      linarith
    rw [hsum, zero_div]
  rw [templateRelWeight_eq_word]
  have hb := bias_eq_one_sub_twice_weight (xorMonomialSum H.monomials)
  rw [hbias0] at hb
  linarith

/-- Every degree-`≤ 1` Reed–Muller polynomial `p ∈ RM(1, n)` is affine: `p(y) = L(y) + p(0)`
for a `ZMod 2`-linear map `L`. -/
theorem reedMuller_deg_one_affine {n : ℕ} {p : BitVector n → ZMod 2}
    (hp : p ∈ reedMullerCode n 1) :
    ∃ L : BitVector n →ₗ[ZMod 2] ZMod 2, ∀ y, p y = L y + p 0 := by
  obtain ⟨F, hFdeg, hFeq⟩ := reedMuller_has_monomial_expansion hp
  let L : BitVector n →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y => ∑ T ∈ F.filter (fun T => T.card = 1), ∏ a ∈ T, y a
      map_add' := fun u v => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T hT => ?_
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hT).2
        simp
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hT).2
        simp }
  refine ⟨L, fun y => ?_⟩
  rw [hFeq]
  unfold xorMonomialSum
  have hpart : F = F.filter (fun T => T.card = 1) ∪ F.filter (fun T => T.card = 0) := by
    ext T
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hT
      have hc := hFdeg T hT
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h0 | h1
      · exact Or.inr ⟨hT, h0⟩
      · exact Or.inl ⟨hT, h1⟩
    · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
  have hdisj : Disjoint (F.filter (fun T => T.card = 1)) (F.filter (fun T => T.card = 0)) := by
    rw [Finset.disjoint_left]
    intro T h1 h0
    have := (Finset.mem_filter.1 h1).2
    have := (Finset.mem_filter.1 h0).2
    omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  have hzero : ∑ T ∈ F.filter (fun T => T.card = 1), ∏ a ∈ T, (0 : BitVector n) a = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hT).2
    simp
  rw [Finset.sum_union hdisj, hzero, zero_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hT0 : T = ∅ := Finset.card_eq_zero.1 (Finset.mem_filter.1 hT).2
  subst hT0; simp

/-- Every cost-`(d - 1)` degree-`d` template (`d ≥ 3`) with weight `< 1/2` satisfies
`2^{E(H)} * (1 - 2 * wt_rel(H)) ∈ reedMullerBiasSet d`. -/
theorem cost_d_sub_one_bias_doubling {d : ℕ} (hd : 3 ≤ d) (H : WeightedTemplate d (d - 1))
    (hw : H.relWeight < 1 / 2) :
    (2 : ℝ) ^ H.effectiveCodim * (1 - 2 * H.relWeight) ∈ reedMullerBiasSet d := by
  have hlin : ∀ T ∈ H.monomials, ∀ a b : Fin H.nz,
      Fin.natAdd H.ny a ∈ T → Fin.natAdd H.ny b ∈ T → a = b := by
    intro T hT a b ha hb
    by_contra hne
    have hcost := H.deg_le T hT
    unfold monomialCost at hcost
    have hzab : Fin.natAdd H.ny a ≠ Fin.natAdd H.ny b := fun h => hne (Fin.natAdd_injective _ _ h)
    have hsub : ({Fin.natAdd H.ny a, Fin.natAdd H.ny b} : Finset (Fin (H.ny + H.nz))) ⊆ T := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ha
      · rw [Finset.mem_singleton.1 hu]; exact hb
    have hsum := Finset.sum_le_sum_of_subset (f := templateCost H.ny H.nz (d - 1)) hsub
    rw [Finset.sum_pair hzab] at hsum
    have hca : templateCost H.ny H.nz (d - 1) (Fin.natAdd H.ny a) = d - 1 := by simp [templateCost]
    have hcb : templateCost H.ny H.nz (d - 1) (Fin.natAdd H.ny b) = d - 1 := by simp [templateCost]
    rw [hca, hcb] at hsum
    omega
  obtain ⟨G, P, hGmem, hPmem, heval⟩ := template_eq_affineZ_of_linear_in_z H hlin
  have hP1 (i : Fin H.nz) : (fun y => P y i) ∈ reedMullerCode H.ny 1 := by
    have : d - (d - 1) = 1 := by omega
    simpa [this] using hPmem i
  choose Lcoord hLcoord using fun i : Fin H.nz => reedMuller_deg_one_affine (hP1 i)
  let L : BitVector H.ny →ₗ[ZMod 2] BitVector H.nz :=
    { toFun := fun y i => Lcoord i y
      map_add' := fun u v => by ext i; exact (Lcoord i).map_add u v
      map_smul' := fun c u => by ext i; exact (Lcoord i).map_smul c u }
  let b : BitVector H.nz := fun i => P 0 i
  have hPeq : P = fun y => L y + b := by
    funext y i
    exact hLcoord i y
  have heval' : H.eval = affineZTemplate G (fun y => L y + b) := by
    rw [heval, hPeq]
  have hβpos : 0 < 1 - 2 * H.relWeight := by linarith
  have hBiasEq : booleanBias (fun p : BitVector H.ny × BitVector H.nz =>
      affineZTemplate G (fun y => L y + b) p.1 p.2) = 1 - 2 * H.relWeight := by
    rw [← heval']
    unfold WeightedTemplate.relWeight WeightedTemplate.bias
    ring
  have hcodimEq : H.effectiveCodim =
      H.nz - Module.finrank (ZMod 2) (templateStabilizer (affineZTemplate G (fun y => L y + b))) := by
    unfold WeightedTemplate.effectiveCodim; rw [heval']
  rw [hcodimEq]
  exact affine_template_bias_doubling hGmem L b hβpos hBiasEq

/-- Constructing a cost-`(d - 1)` template `G(y) + ∑_{j < i} y'_j z_j` with effective
codimension `i` and bias `β` from a degree-`d` witness of bias `2^i * β`. -/
theorem exists_bias_doubling_template {d i : ℕ} (hd : 3 ≤ d) {β : ℝ}
    (hAt : (2 : ℝ) ^ i * β ∈ reedMullerBiasSet d) :
    ∃ H : WeightedTemplate d (d - 1),
      H.effectiveCodim = i ∧ H.bias = β := by
  obtain ⟨n, G, hGmem, hGbias⟩ := hAt
  obtain ⟨FG, hFGdeg, hFGeq⟩ := reedMuller_has_monomial_expansion hGmem
  let ny := n + i
  let nz := i
  let embY : Fin n ↪ Fin (ny + nz) := (Fin.castAddEmb i).trans (Fin.castAddEmb nz)
  let FG_lift : Finset (Finset (Fin (ny + nz))) := FG.image (Finset.map embY)
  let pairMon (j : Fin i) : Finset (Fin (ny + nz)) :=
    {Fin.castAdd nz (Fin.natAdd n j), Fin.natAdd ny j}
  let Fpairs : Finset (Finset (Fin (ny + nz))) := (Finset.univ : Finset (Fin i)).image pairMon
  let F : Finset (Finset (Fin (ny + nz))) := FG_lift ∪ Fpairs
  have hdisj : Disjoint FG_lift Fpairs := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.1 hT1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hT2
    have hmem : Fin.natAdd ny j ∈ U.map embY := by
      rw [← hj]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [Finset.mem_map] at hmem
    obtain ⟨a, _, ha⟩ := hmem
    have hval := congrArg Fin.val ha
    have ha_lt := a.isLt
    simp [embY, ny] at hval; omega
  have hdeg : weightedDegreeAtMost (templateCost ny nz (d - 1)) F d := by
    intro T hT
    rcases Finset.mem_union.1 hT with hT | hT
    · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hT
      unfold monomialCost
      rw [Finset.sum_map]
      have h1 : ∀ a : Fin n, templateCost ny nz (d - 1) (embY a) = 1 :=
        fun a => by simp [templateCost, embY]
      simp_rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
      exact hFGdeg U hU
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hT
      unfold monomialCost pairMon
      have hne : Fin.castAdd nz (Fin.natAdd n j) ≠ Fin.natAdd ny j := by
        intro h; have hval := congrArg Fin.val h; have hj := j.isLt; simp [ny] at hval; omega
      rw [Finset.sum_pair hne]
      simp only [templateCost, Fin.addCases_left, Fin.addCases_right]
      omega
  let H : WeightedTemplate d (d - 1) := ⟨ny, nz, F, hdeg⟩
  let Gpad : BitVector ny → ZMod 2 := fun y => G (fun a => y (Fin.castAdd i a))
  let Ppad : BitVector ny → BitVector nz := fun y j => y (Fin.natAdd n j)
  have heval : H.eval = affineZTemplate Gpad Ppad := by
    funext y z
    unfold WeightedTemplate.eval templateEval affineZTemplate xorMonomialSum dotProduct Gpad Ppad
    dsimp only [H, F]
    rw [Finset.sum_union hdisj]
    congr 1
    · rw [hFGeq]; unfold xorMonomialSum
      rw [Finset.sum_image (fun _ _ _ _ h => Finset.map_injective embY h)]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun a _ => by simp [embY, Fin.append_left]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j _ => ?_
        unfold pairMon
        have hne : Fin.castAdd nz (Fin.natAdd n j) ≠ Fin.natAdd ny j := by
          intro h; have hval := congrArg Fin.val h; have hj := j.isLt; simp [ny] at hval; omega
        rw [Finset.prod_pair hne]
        simp [mul_comm]
      · intro j₁ _ j₂ _ heq
        have hm : Fin.natAdd ny j₁ ∈ pairMon j₂ := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rcases Finset.mem_insert.1 hm with h1 | h2
        · exfalso; have hval := congrArg Fin.val h1; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt; simp [ny] at hval; omega
        · exact Fin.natAdd_injective _ _ (Finset.mem_singleton.1 h2)
  have hstab : templateStabilizer H.eval = ⊥ := by
    rw [heval, affineZTemplate_stabilizer, LinearMap.ker_eq_bot']
    intro v hv
    funext j
    let yj : BitVector ny := Fin.addCases (fun _ => (0 : ZMod 2)) (fun j' => if j' = j then 1 else 0)
    have h := congrFun hv yj
    change v ⬝ᵥ Ppad yj = 0 at h
    have hPy : Ppad yj = Pi.single j 1 := by
      funext j'; unfold Ppad yj; simp only [Fin.addCases_right]
      by_cases hj : j' = j <;> simp [hj]
    rw [hPy, dotProduct_single, mul_one] at h
    exact h
  refine ⟨H, ?_, ?_⟩
  · unfold WeightedTemplate.effectiveCodim; rw [hstab, finrank_bot, Nat.sub_zero]
  · unfold WeightedTemplate.bias
    rw [heval, affineZTemplate_bias]
    have hcard : (Fintype.card (BitVector ny) : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ i := by
      simp [ny, BitVector, Fintype.card_fun, ZMod.card, pow_add]
    rw [hcard]
    have hsum : (∑ y : BitVector ny, if Ppad y = 0 then signChar (Gpad y) else 0) =
        ∑ u : BitVector n, signChar (G u) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun y _ => fun a => y (Fin.castAdd i a)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : Ppad y₁ = 0 := (Finset.mem_filter.1 hy₁).2
        have h2 : Ppad y₂ = 0 := (Finset.mem_filter.1 hy₂).2
        funext a
        refine Fin.addCases (fun b => congrFun heq b) (fun j => ?_) a
        have hj1 := congrFun h1 j; have hj2 := congrFun h2 j
        exact hj1.trans hj2.symm
      · intro u _
        refine ⟨Fin.append u 0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · funext j; simp [Ppad]
        · funext a; simp
      · intro _ _; rfl
    rw [hsum]
    have hGsum : ∑ u : BitVector n, signChar (G u) = (2 : ℝ) ^ n * ((2 : ℝ) ^ i * β) := by
      unfold booleanBias at hGbias
      rw [show Fintype.card (BitVector n) = 2 ^ n by simp [BitVector, Fintype.card_fun, ZMod.card]] at hGbias
      push_cast at hGbias
      have := (div_eq_iff (by positivity : (2 : ℝ) ^ n ≠ 0)).1 hGbias
      linarith
    rw [hGsum]
    field_simp

/-- Theorem 5, Part 1 (All-degree level-`(d - 1)` exact-weight bias-doubling formula):
for `d ≥ 3` and every `d`-attainable `x ∈ (0, 1/2)` with `β = 1 - 2x`,
`log₂ A_{xN}(d, m) = t_d(x) * choose(m, d - 1) + O_{d, x}(m^{d - 2})`,
where `t_d(x) = max {i ≥ 0 : 2^i β ∈ B_d}`. -/
theorem all_degree_bias_doubling_formula (hReg : NonclassicalRegularity)
    {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2))
    (hAt : reedMullerAttainable d x) :
    let β := 1 - 2 * x
    ∃ t_d : ℕ, IsGreatest {i : ℕ | (2 : ℝ) ^ i * β ∈ reedMullerBiasSet d} t_d ∧
      (fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x : ℝ) -
        (t_d : ℝ) * (m.choose (d - 1) : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (d - 2)) := by
  intro β
  have hβ : β ∈ Ioc (0 : ℝ) 1 := ⟨by dsimp [β]; linarith [hx.2], by dsimp [β]; linarith [hx.1]⟩
  have hβAt : β ∈ reedMullerBiasSet d := (reedMullerAttainable_iff d x).1 hAt
  obtain ⟨t_d, ht_d, _, _⟩ := reedMuller_bias_doubling_greatest hβ hβAt
  obtain ⟨C₀, sStar, eStar, hsLo, hsHi, hePos, hMax, ⟨Hstar, _, hHstarW, hHstarE⟩, hAsymp⟩ :=
    weighted_template_characterization hReg hd ⟨hx.1, hx.2.le⟩ .exact hAt
  dsimp only [TemplateTarget.count] at hAsymp
  have hHstar_x : Hstar.relWeight = x := hHstarW
  -- sStar ≤ d - 1 since no cost-d template has weight x < 1/2
  have hsLe : sStar ≤ d - 1 := by
    by_contra! hgt
    have hsEq : sStar = d := by omega
    subst hsEq
    have hhalf := cost_d_template_relWeight_eq_half (by omega) Hstar (hHstarE ▸ hePos)
    linarith [hx.2]
  refine ⟨t_d, ht_d, ?_⟩
  by_cases ht0 : t_d = 0
  · -- Case t_d = 0: no cost-(d-1) template has E > 0, so sStar ≤ d - 2
    have hsLe2 : sStar ≤ d - 2 := by
      by_contra! hgt
      have hsEq : sStar = d - 1 := by omega
      subst hsEq
      have hdoub := cost_d_sub_one_bias_doubling hd Hstar (hHstar_x.symm ▸ hx.2)
      rw [hHstar_x, hHstarE] at hdoub
      have hle := ht_d.2 hdoub
      omega
    simp only [ht0, Nat.cast_zero, zero_mul, sub_zero]
    -- From log₂ A - eStar * choose(m, sStar) = O(m^(sStar - 1)) and sStar ≤ d - 2, deduce log₂ A = O(m^(d - 2))
    obtain ⟨C, hC⟩ := isBigO_iff.1 hAsymp
    refine isBigO_iff.2 ⟨C + (eStar : ℝ), ?_⟩
    filter_upwards [hC, eventually_ge_atTop 1] with m hm hm1
    have hpow1 : (m : ℝ) ^ (sStar - 1) ≤ (m : ℝ) ^ (d - 2) :=
      pow_le_pow_right₀ (by exact_mod_cast hm1) (by omega)
    have hch : (m.choose sStar : ℝ) ≤ (m : ℝ) ^ (d - 2) := by
      have hnat : m.choose sStar ≤ m ^ (d - 2) :=
        (Nat.choose_le_pow m sStar).trans (Nat.pow_le_pow_right hm1 hsLe2)
      exact_mod_cast hnat
    have hCnn : 0 ≤ C := by
      have hnorm : 0 ≤ ‖Real.logb 2 (rmExactRelWeightCount m d x : ℝ) - (eStar : ℝ) * (m.choose sStar : ℝ)‖ :=
        norm_nonneg _
      have hmp : (0 : ℝ) < (m : ℝ) ^ (sStar - 1) := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hmp] at hm
      rw [Real.norm_eq_abs] at hnorm
      nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (sStar - 1))] at hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 2))]
    have h1 : |Real.logb 2 (rmExactRelWeightCount m d x : ℝ)| ≤
        |Real.logb 2 (rmExactRelWeightCount m d x : ℝ) - (eStar : ℝ) * (m.choose sStar : ℝ)| +
        (eStar : ℝ) * (m.choose sStar : ℝ) := by
      have := abs_add_le (Real.logb 2 (rmExactRelWeightCount m d x : ℝ) - (eStar : ℝ) * (m.choose sStar : ℝ))
        ((eStar : ℝ) * (m.choose sStar : ℝ))
      have habs : |(eStar : ℝ) * (m.choose sStar : ℝ)| = (eStar : ℝ) * (m.choose sStar : ℝ) :=
        abs_of_nonneg (by positivity)
      rw [sub_add_cancel, habs] at this
      exact this
    nlinarith
  · -- Case t_d ≥ 1: sStar = d - 1 and eStar = t_d
    have htPos : 1 ≤ t_d := Nat.pos_of_ne_zero ht0
    obtain ⟨Htd, hHtdE, hHtdB⟩ := exists_bias_doubling_template hd ht_d.1
    have hHtdW : Htd.relWeight = x := by
      unfold WeightedTemplate.relWeight; rw [hHtdB]; dsimp [β]; ring
    have hsGe : d - 1 ≤ sStar := by
      rcases hMax (d - 1) (by omega) (by omega) Htd hHtdW (hHtdE ▸ htPos) with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    have hsEq : sStar = d - 1 := le_antisymm hsLe hsGe
    subst hsEq
    have heGe : t_d ≤ eStar := by
      rcases hMax (d - 1) (by omega) (by omega) Htd hHtdW (hHtdE ▸ htPos) with hlt | ⟨_, hle⟩
      · exact absurd hlt (lt_irrefl _)
      · rwa [hHtdE] at hle
    have heLe : eStar ≤ t_d := by
      have hdoub := cost_d_sub_one_bias_doubling hd Hstar (hHstar_x.symm ▸ hx.2)
      rw [hHstar_x, hHstarE] at hdoub
      exact ht_d.2 hdoub
    have heEq : eStar = t_d := le_antisymm heLe heGe
    subst heEq
    simpa only [TemplateTarget.count, show d - 1 - 1 = d - 2 by omega] using hAsymp

/-- Theorem 5, Part 2 (Kasami–Tokura matching criterion and cubic iff criterion):
for `x ∈ (1/4, 1/2)` `d`-attainable (`d ≥ 3`), `t_d(x) ≤ e(x)` with equality iff
`2^{e(x)} β ∈ B_d`; whenever `2^{e(x)} β > 1 - 2^{2-d}`, exact-vs.-cumulative
level-`(d - 1)` matching is equivalent to `t_d(x) = e(x)` and to the Kasami–Tokura
bias progression. For cubics (`d = 3`), this holds for every `3`-attainable `x ∈ (1/4, 1/2)`. -/
theorem kasamiTokura_matching_criterion (hReg : NonclassicalRegularity)
    (hKT : KasamiTokuraLowWeightBias)
    {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : x ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hAt : reedMullerAttainable d x) :
    let β := 1 - 2 * x
    let e := biasDoublingBound β
    ∃ t_d : ℕ, IsGreatest {i : ℕ | (2 : ℝ) ^ i * β ∈ reedMullerBiasSet d} t_d ∧
      t_d ≤ e ∧
      (t_d = e ↔ (2 : ℝ) ^ e * β ∈ reedMullerBiasSet d) ∧
      (((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x : ℝ) -
          Real.logb 2 (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ)) =O[atTop]
            (fun m : ℕ => (m : ℝ) ^ (d - 2))) ↔ t_d = e) ∧
      (1 - 2 / (2 : ℝ) ^ (d - 1) < (2 : ℝ) ^ e * β →
        (t_d = e ↔ (2 : ℝ) ^ e * β = 1 ∨
          ∃ μ ≥ 1, (2 : ℝ) ^ e * β = 1 - 2 / (2 : ℝ) ^ (d - 1) + 2 / ((2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ μ))) := by
  intro β e
  have hβ : β ∈ Ioc (0 : ℝ) 1 := ⟨by dsimp [β]; linarith [hx.2], by dsimp [β]; linarith [hx.1]⟩
  have hβAt : β ∈ reedMullerBiasSet d := (reedMullerAttainable_iff d x).1 hAt
  obtain ⟨t_d, ht_d, hExAsymp⟩ := all_degree_bias_doubling_formula hReg hd ⟨by linarith [hx.1], hx.2⟩ hAt
  have hte : t_d ≤ e := (dyadic_bias_le_one_iff hβ t_d).1 (reedMullerBiasSet_le_one d ht_d.1)
  have hte_iff : t_d = e ↔ (2 : ℝ) ^ e * β ∈ reedMullerBiasSet d :=
    ⟨fun h => h ▸ ht_d.1, fun h => le_antisymm hte (ht_d.2 h)⟩
  -- Cumulative count at x ∈ (1/4, 1/2) has ℓ = 1, s = d - 1, and e = biasDoublingBound β
  have hcum := (fixed_degree_cumulative_medium hReg hd (ℓ := 1) (x := x) le_rfl (by omega)
    (by norm_num; exact hx.1.le) (by norm_num; exact hx.2)).2.2
  have he_eq : ⌊Real.logb 2 (1 / (1 - (2 : ℝ) ^ 1 * x))⌋₊ = e := by
    unfold e biasDoublingBound binaryLog
    congr 1
    rw [Real.logb, pow_one]
  rw [he_eq, show d - 1 - 1 = d - 2 by omega] at hcum
  refine ⟨t_d, ht_d, hte, hte_iff, ?_, ?_⟩
  · constructor
    · intro hdiff
      -- Subtracting hExAsymp and hcum from hdiff shows (t_d - e) * choose(m, d-1) = O(m^(d-2)), forcing t_d = e
      have hcomb : (fun m : ℕ => ((e : ℝ) - (t_d : ℝ)) * (m.choose (d - 1) : ℝ)) =O[atTop]
          (fun m : ℕ => (m : ℝ) ^ (d - 2)) := by
        have hsub := (hExAsymp.sub hcum).sub hdiff
        refine hsub.congr' (Eventually.of_forall fun m => by ring) (Eventually.of_forall fun _ => rfl)
      obtain ⟨C, hC⟩ := isBigO_iff.1 hcomb
      have he_le_td : (e : ℝ) ≤ (t_d : ℝ) := by
        have hl : ∀ᶠ m : ℕ in atTop, (e : ℝ) * (m.choose (d - 1) : ℝ) - C * (m : ℝ) ^ (d - 2) ≤
            (t_d : ℝ) * (m.choose (d - 1) : ℝ) := by
          filter_upwards [hC] with m hm
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (d - 2))] at hm
          linarith [(abs_le.1 hm).2]
        have hu : ∀ᶠ m : ℕ in atTop, (t_d : ℝ) * (m.choose (d - 1) : ℝ) ≤
            (t_d : ℝ) * (m.choose (d - 1) : ℝ) + 0 * (m : ℝ) ^ (d - 2) :=
          Eventually.of_forall fun m => by linarith
        have hdm : d - 2 + 1 = d - 1 := by omega
        rw [← hdm] at hl hu
        exact leading_coefficient_le_of_bounds (k := d - 2) hl hu
      exact le_antisymm hte (by exact_mod_cast he_le_td)
    · intro hEq
      subst hEq
      have hsub := hExAsymp.sub hcum
      refine hsub.congr' (Eventually.of_forall fun m => by ring) (Eventually.of_forall fun _ => rfl)
  · intro hWin
    exact biasDoubling_kasamiTokura_matching hKT (by omega) hβ ht_d hWin

/-- Cubic (`d = 3`) specialization of Theorem 5, Part 2 (Eq. 26). -/
theorem cubic_matching_criterion (hReg : NonclassicalRegularity)
    (hKT : KasamiTokuraLowWeightBias)
    {x : ℝ} (hx : x ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hAt : reedMullerAttainable 3 x) :
    let β := 1 - 2 * x
    let e := biasDoublingBound β
    ∃ t_3 : ℕ, IsGreatest {i : ℕ | (2 : ℝ) ^ i * β ∈ reedMullerBiasSet 3} t_3 ∧
      (((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m 3 x : ℝ) -
          Real.logb 2 (rmLowWeightCount m 3 ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ)) =O[atTop]
            (fun m : ℕ => (m : ℝ))) ↔ t_3 = e) ∧
      (t_3 = e ↔ (2 : ℝ) ^ e * β = 1 ∨
        ∃ μ ≥ 1, (2 : ℝ) ^ e * β = 1 / 2 + 1 / (2 : ℝ) ^ (μ + 1)) := by
  intro β e
  have hβ : β ∈ Ioc (0 : ℝ) 1 := ⟨by dsimp [β]; linarith [hx.2], by dsimp [β]; linarith [hx.1]⟩
  obtain ⟨t_3, ht_3, _, _, hDiffIff, _⟩ := kasamiTokura_matching_criterion hReg hKT (d := 3) le_rfl hx hAt
  refine ⟨t_3, ht_3, by simpa using hDiffIff, cubic_biasDoubling_matching hKT hβ ht_3⟩

open Lean in
run_cmd do
  for name in #[``cost_d_template_relWeight_eq_half, ``reedMuller_deg_one_affine,
      ``cost_d_sub_one_bias_doubling, ``exists_bias_doubling_template,
      ``all_degree_bias_doubling_formula, ``kasamiTokura_matching_criterion,
      ``cubic_matching_criterion] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
