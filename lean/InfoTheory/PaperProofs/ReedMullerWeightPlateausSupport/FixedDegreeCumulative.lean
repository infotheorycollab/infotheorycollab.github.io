import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.TemplateRegularity
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.AffineTemplateBias
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.EnumerativeFactors
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.HalfWeight

/-! Complete fixed-degree cumulative leading constants across `[2^{-d}, 1/2]` (Theorem 4):
medium-weight template evaluation, plateau uniformity, step endpoints, and low-weight
Kasami–Tokura / Sloane–Berlekamp enumeration. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (reedMullerCode_mono)
open CssStabilizerGvBarriers ReedMullerGeneralDmc
open Asymptotics Filter Finset Set
open scoped BigOperators Classical Topology

private theorem fin_castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Minimum relative Hamming weight `2^{-h}` for any nonzero codeword in `RM(h, n)`. -/
theorem reedMuller_min_relWeight {n h : ℕ} {f : BitVector n → ZMod 2}
    (hf : f ∈ reedMullerCode n h) (hne : f ≠ 0) :
    (1 : ℝ) / (2 : ℝ) ^ h ≤ (rmWordWeight f : ℝ) / (2 : ℝ) ^ n := by
  by_cases hle : h ≤ n
  · have hmin := reedMuller_minimum_weight hle hf hne
    have h1 : (2 : ℝ) ^ (n - h) ≤ (rmWordWeight f : ℝ) := by exact_mod_cast hmin
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (n - h) * (2 : ℝ) ^ h := by
          rw [one_mul, ← pow_add, Nat.sub_add_cancel hle]
      _ ≤ (rmWordWeight f : ℝ) * (2 : ℝ) ^ h :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  · have hpos : 1 ≤ rmWordWeight f := rmWordWeight_pos_of_ne_zero hne
    have h1 : (1 : ℝ) ≤ (rmWordWeight f : ℝ) := by exact_mod_cast hpos
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ n := one_mul _
      _ ≤ (2 : ℝ) ^ h := hpow
      _ = 1 * (2 : ℝ) ^ h := (one_mul _).symm
      _ ≤ (rmWordWeight f : ℝ) * (2 : ℝ) ^ h := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Directional derivative weight is at most twice the original Hamming weight. -/
theorem directional_deriv_weight_le {n : ℕ} (f : BitVector n → ZMod 2) (v : BitVector n) :
    rmWordWeight (fun x => f (x + v) + f x) ≤ 2 * rmWordWeight f := by
  unfold rmWordWeight
  have hsub : (Finset.univ.filter fun x : BitVector n => f (x + v) + f x = 1) ⊆
      (Finset.univ.filter fun x : BitVector n => f (x + v) = 1) ∪
      (Finset.univ.filter fun x : BitVector n => f x = 1) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra h
    push_neg at h
    have h1 : f (x + v) = 0 := ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (f (x + v))).resolve_right (h.1 (Finset.mem_univ _))
    have h2 : f x = 0 := ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (f x)).resolve_right (h.2 (Finset.mem_univ _))
    rw [h1, h2] at hx
    exact zero_ne_one hx.2
  have htrans : (Finset.univ.filter fun x : BitVector n => f (x + v) = 1).card =
      (Finset.univ.filter fun x : BitVector n => f x = 1).card := by
    refine Finset.card_bij (fun x _ => x + v) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2⟩
    · intro a _ b _ h; exact add_right_cancel h
    · intro y hy; rw [Finset.mem_filter] at hy
      exact ⟨y - v, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hy.2⟩, sub_add_cancel y v⟩
  calc (Finset.univ.filter fun x : BitVector n => f (x + v) + f x = 1).card
      ≤ ((Finset.univ.filter fun x : BitVector n => f (x + v) = 1) ∪
         (Finset.univ.filter fun x : BitVector n => f x = 1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun x : BitVector n => f (x + v) = 1).card +
        (Finset.univ.filter fun x : BitVector n => f x = 1).card := Finset.card_union_le _ _
    _ = 2 * (Finset.univ.filter fun x : BitVector n => f x = 1).card := by rw [htrans]; omega

/-- Partial derivative of `xorMonomialSum F` along coordinate `i` equals the monomial sum
of `F` filtered to sets containing `i`, with `i` erased. -/
theorem xorMonomialSum_coord_deriv {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) :
    (fun x : BitVector n => xorMonomialSum F (x + Pi.single i 1) + xorMonomialSum F x) =
      xorMonomialSum ((F.filter (i ∈ ·)).image (·.erase i)) := by
  funext x
  unfold xorMonomialSum
  rw [← Finset.sum_add_distrib]
  let x' : BitVector n := x + Pi.single i (1 : ZMod 2)
  have hterm (T : Finset (Fin n)) :
      (∏ a ∈ T, x' a) + (∏ a ∈ T, x a) =
        if i ∈ T then ∏ a ∈ T.erase i, x a else 0 := by
    by_cases hi : i ∈ T
    · rw [if_pos hi, ← Finset.mul_prod_erase T _ hi, ← Finset.mul_prod_erase T _ hi]
      have hrest : ∏ a ∈ T.erase i, x' a = ∏ a ∈ T.erase i, x a := by
        refine Finset.prod_congr rfl fun a ha => ?_
        have hne : a ≠ i := (Finset.mem_erase.1 ha).1
        simp [x', Pi.single_eq_of_ne hne]
      rw [hrest, ← add_mul]
      have hbit : x' i + x i = 1 := by
        simp only [x', Pi.add_apply, Pi.single_eq_same]
        exact (by decide : ∀ b : ZMod 2, b + 1 + b = 1) (x i)
      rw [hbit, one_mul]
    · rw [if_neg hi]
      have hsame : ∏ a ∈ T, x' a = ∏ a ∈ T, x a := by
        refine Finset.prod_congr rfl fun a ha => ?_
        have hne : a ≠ i := fun h => hi (h ▸ ha)
        simp [x', Pi.single_eq_of_ne hne]
      rw [hsame]
      have h2 (u : ZMod 2) : u + u = 0 := (by decide : ∀ u : ZMod 2, u + u = 0) u
      exact h2 _
  change (∑ T ∈ F, ((∏ a ∈ T, x' a) + (∏ a ∈ T, x a))) = _
  simp_rw [hterm, ← Finset.sum_filter]
  rw [Finset.sum_image]
  intro A hA B hB hab
  have hAi : i ∈ A := (Finset.mem_filter.1 hA).2
  have hBi : i ∈ B := (Finset.mem_filter.1 hB).2
  dsimp only at hab
  rw [← Finset.insert_erase hAi, ← Finset.insert_erase hBi, hab]

/-- If `E(H) > 0`, some `z`-variable appears in a monomial of `H`. -/
theorem exists_active_z_of_pos_codim {d j : ℕ} (H : WeightedTemplate d j)
    (hpos : 0 < H.effectiveCodim) :
    ∃ r : Fin H.nz, ∃ T ∈ H.monomials, Fin.natAdd H.ny r ∈ T := by
  by_contra! hno
  have htop : templateStabilizer H.eval = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v y z
    unfold WeightedTemplate.eval templateEval xorMonomialSum
    refine Finset.sum_congr rfl fun T hT => ?_
    refine Finset.prod_congr rfl fun a ha => ?_
    revert ha
    refine Fin.addCases (fun i _ => by simp) (fun r ha => ?_) a
    exfalso; exact hno r T hT ha
  unfold WeightedTemplate.effectiveCodim at hpos
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hpos
  omega

/-- No cost-`j` template with `j > d - ℓ` and `E(H) > 0` can have relative weight `< 2^{-ℓ}`. -/
theorem template_cost_le_of_relWeight_lt {d j ℓ : ℕ} (H : WeightedTemplate d j)
    (hj : 1 ≤ j) (hpos : 0 < H.effectiveCodim) (hw : H.relWeight < (1 : ℝ) / (2 : ℝ) ^ ℓ) :
    j ≤ d - ℓ := by
  obtain ⟨r, T₀, hT₀, hr₀⟩ := exists_active_z_of_pos_codim H hpos
  let zr : Fin (H.ny + H.nz) := Fin.natAdd H.ny r
  let F' := (H.monomials.filter (zr ∈ ·)).image (·.erase zr)
  have hF'ne : F'.Nonempty := ⟨T₀.erase zr, Finset.mem_image.2 ⟨T₀, Finset.mem_filter.2 ⟨hT₀, hr₀⟩, rfl⟩⟩
  have hF'nonzero : xorMonomialSum F' ≠ 0 := by
    intro h0
    have h0' : xorMonomialSum F' = xorMonomialSum ∅ := h0.trans (by funext x; simp [xorMonomialSum])
    have heq := xorMonomialSum_injective (H.ny + H.nz) h0'
    rw [heq] at hF'ne
    exact Finset.not_nonempty_empty hF'ne
  have hF'deg : ∀ U ∈ F', U.card ≤ d - j := by
    intro U hU
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hU
    have hTm := (Finset.mem_filter.1 hT).1
    have hTzr := (Finset.mem_filter.1 hT).2
    have hcost := H.deg_le T hTm
    unfold monomialCost at hcost
    rw [← Finset.add_sum_erase _ _ hTzr] at hcost
    have hzr_cost : templateCost H.ny H.nz j zr = j := by simp [templateCost, zr]
    rw [hzr_cost] at hcost
    have hle : (T.erase zr).card ≤ ∑ a ∈ T.erase zr, templateCost H.ny H.nz j a := by
      calc (T.erase zr).card = ∑ _a ∈ T.erase zr, 1 := by simp
        _ ≤ ∑ a ∈ T.erase zr, templateCost H.ny H.nz j a := Finset.sum_le_sum fun a _ => by
            refine Fin.addCases (fun _ => ?_) (fun _ => ?_) a
            · simp [templateCost]
            · simp [templateCost, hj]
    omega
  have hF'mem : xorMonomialSum F' ∈ reedMullerCode (H.ny + H.nz) (d - j) :=
    xorMonomialSum_mem_reedMuller hF'deg
  have hmin := reedMuller_min_relWeight hF'mem hF'nonzero
  have hderiv : rmWordWeight (xorMonomialSum F') ≤ 2 * rmWordWeight (xorMonomialSum H.monomials) := by
    rw [← xorMonomialSum_coord_deriv H.monomials zr]
    exact directional_deriv_weight_le _ _
  have hderiv' : (rmWordWeight (xorMonomialSum F') : ℝ) / (2 : ℝ) ^ (H.ny + H.nz) ≤ 2 * H.relWeight := by
    rw [templateRelWeight_eq_word]
    have h1 : (rmWordWeight (xorMonomialSum F') : ℝ) ≤ 2 * (rmWordWeight (xorMonomialSum H.monomials) : ℝ) := by
      exact_mod_cast hderiv
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hpow_lt : (1 : ℝ) / (2 : ℝ) ^ (d - j) < 2 * ((1 : ℝ) / (2 : ℝ) ^ ℓ) :=
    lt_of_le_of_lt (hmin.trans hderiv') (by linarith)
  have hlt_exp : ℓ ≤ d - j := by
    by_contra! hgt
    have hle1 : d - j + 1 ≤ ℓ := by omega
    have h1 : (2 : ℝ) ^ (d - j + 1) ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hle1
    rw [pow_succ] at h1
    have h2 : 2 * ((1 : ℝ) / (2 : ℝ) ^ ℓ) ≤ (1 : ℝ) / (2 : ℝ) ^ (d - j) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      linarith
    linarith
  have hjd : j ≤ d := by
    have hcost := H.deg_le T₀ hT₀
    unfold monomialCost at hcost
    have hle := Finset.single_le_sum (f := templateCost H.ny H.nz j) (fun _ _ => Nat.zero_le _) hr₀
    have hzr_cost : templateCost H.ny H.nz j zr = j := by simp [templateCost, zr]
    rw [hzr_cost] at hle
    omega
  omega

/-- Every cost-`s` template (`s = d - ℓ ≥ 2`) with relative weight `< 2^{-ℓ}` has no monomial
containing two distinct `z`-variables. -/
theorem template_linear_in_z_of_relWeight_lt {d ℓ : ℕ} (hℓ : ℓ + 2 ≤ d)
    (H : WeightedTemplate d (d - ℓ)) (hw : H.relWeight < (1 : ℝ) / (2 : ℝ) ^ ℓ) :
    ∀ T ∈ H.monomials, ∀ a b : Fin H.nz,
      Fin.natAdd H.ny a ∈ T → Fin.natAdd H.ny b ∈ T → a = b := by
  intro T₀ hT₀ a b ha hb
  by_contra hne
  let s := d - ℓ
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  let za : Fin (H.ny + H.nz) := Fin.natAdd H.ny a
  let zb : Fin (H.ny + H.nz) := Fin.natAdd H.ny b
  have hzab : za ≠ zb := fun h => hne (Fin.natAdd_injective _ _ h)
  -- Take mixed derivative along za then zb
  let F1 := (H.monomials.filter (za ∈ ·)).image (·.erase za)
  let F2 := (F1.filter (zb ∈ ·)).image (·.erase zb)
  have hT1 : T₀.erase za ∈ F1 := Finset.mem_image.2 ⟨T₀, Finset.mem_filter.2 ⟨hT₀, ha⟩, rfl⟩
  have hzb1 : zb ∈ T₀.erase za := Finset.mem_erase.2 ⟨hzab.symm, hb⟩
  have hF2ne : F2.Nonempty := ⟨(T₀.erase za).erase zb, Finset.mem_image.2 ⟨T₀.erase za, Finset.mem_filter.2 ⟨hT1, hzb1⟩, rfl⟩⟩
  have hF2nonzero : xorMonomialSum F2 ≠ 0 := by
    intro h0
    have h0' : xorMonomialSum F2 = xorMonomialSum ∅ := h0.trans (by funext x; simp [xorMonomialSum])
    have heq := xorMonomialSum_injective (H.ny + H.nz) h0'
    rw [heq] at hF2ne
    exact Finset.not_nonempty_empty hF2ne
  have h2s_le : 2 * s ≤ d := by
    have hcost := H.deg_le T₀ hT₀
    unfold monomialCost at hcost
    have hsub : ({za, zb} : Finset (Fin (H.ny + H.nz))) ⊆ T₀ := by
      intro u hu; rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ha
      · rw [Finset.mem_singleton.1 hu]; exact hb
    have hsum := Finset.sum_le_sum_of_subset (f := templateCost H.ny H.nz s) hsub
    rw [Finset.sum_pair hzab] at hsum
    have hca : templateCost H.ny H.nz s za = s := by simp [templateCost, za]
    have hcb : templateCost H.ny H.nz s zb = s := by simp [templateCost, zb]
    rw [hca, hcb] at hsum
    dsimp only [s] at hsum ⊢
    omega
  have hF2deg : ∀ U ∈ F2, U.card ≤ d - 2 * s := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hU
    have hV1 := (Finset.mem_filter.1 hV).1
    have hVzb := (Finset.mem_filter.1 hV).2
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hV1
    have hTm := (Finset.mem_filter.1 hT).1
    have hTza := (Finset.mem_filter.1 hT).2
    have hcost := H.deg_le T hTm
    unfold monomialCost at hcost
    rw [← Finset.add_sum_erase _ _ hTza, ← Finset.add_sum_erase _ _ hVzb] at hcost
    have hca : templateCost H.ny H.nz s za = s := by simp [templateCost, za]
    have hcb : templateCost H.ny H.nz s zb = s := by simp [templateCost, zb]
    rw [hca, hcb] at hcost
    have hle : ((T.erase za).erase zb).card ≤ ∑ u ∈ (T.erase za).erase zb, templateCost H.ny H.nz s u := by
      calc ((T.erase za).erase zb).card = ∑ _u ∈ (T.erase za).erase zb, 1 := by simp
        _ ≤ ∑ u ∈ (T.erase za).erase zb, templateCost H.ny H.nz s u := Finset.sum_le_sum fun u _ => by
            refine Fin.addCases (fun _ => ?_) (fun _ => ?_) u
            · simp [templateCost]
            · simp [templateCost]; omega
    dsimp only [s] at hcost hle ⊢
    omega
  have hF2mem : xorMonomialSum F2 ∈ reedMullerCode (H.ny + H.nz) (d - 2 * s) :=
    xorMonomialSum_mem_reedMuller hF2deg
  have hmin := reedMuller_min_relWeight hF2mem hF2nonzero
  have hderiv1 : rmWordWeight (xorMonomialSum F1) ≤ 2 * rmWordWeight (xorMonomialSum H.monomials) := by
    rw [← xorMonomialSum_coord_deriv H.monomials za]
    exact directional_deriv_weight_le _ _
  have hderiv2 : rmWordWeight (xorMonomialSum F2) ≤ 2 * rmWordWeight (xorMonomialSum F1) := by
    rw [← xorMonomialSum_coord_deriv F1 zb]
    exact directional_deriv_weight_le _ _
  have hderiv4 : (rmWordWeight (xorMonomialSum F2) : ℝ) / (2 : ℝ) ^ (H.ny + H.nz) ≤ 4 * H.relWeight := by
    rw [templateRelWeight_eq_word]
    have h1 : (rmWordWeight (xorMonomialSum F2) : ℝ) ≤ 4 * (rmWordWeight (xorMonomialSum H.monomials) : ℝ) := by
      exact_mod_cast (hderiv2.trans (by omega))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hpow_lt : (1 : ℝ) / (2 : ℝ) ^ (d - 2 * s) < 4 * ((1 : ℝ) / (2 : ℝ) ^ ℓ) :=
    lt_of_le_of_lt (hmin.trans hderiv4) (by linarith)
  -- Since s = d - ℓ ≥ 2, d - 2*s + 2 = ℓ - s + 2 ≤ ℓ, so 2^(d-2s+2) ≤ 2^ℓ, contradiction!
  have hle_exp : d - 2 * s + 2 ≤ ℓ := by dsimp [s] at h2s_le ⊢; omega
  have hpow_le : (2 : ℝ) ^ (d - 2 * s + 2) ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hle_exp
  have h4eq : (2 : ℝ) ^ (d - 2 * s + 2) = 4 * (2 : ℝ) ^ (d - 2 * s) := by
    rw [pow_add]; norm_num; ring
  rw [h4eq] at hpow_le
  have hcontra : 4 * ((1 : ℝ) / (2 : ℝ) ^ ℓ) ≤ (1 : ℝ) / (2 : ℝ) ^ (d - 2 * s) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    linarith
  linarith

/-- Decomposition of a template that is linear in `z` into `affineZTemplate G P`
with `G ∈ RM(d, ny)` and `P_i ∈ RM(d - j, ny)`. -/
theorem template_eq_affineZ_of_linear_in_z {d j : ℕ} (H : WeightedTemplate d j)
    (hlin : ∀ T ∈ H.monomials, ∀ a b : Fin H.nz,
      Fin.natAdd H.ny a ∈ T → Fin.natAdd H.ny b ∈ T → a = b) :
    ∃ (G : BitVector H.ny → ZMod 2) (P : BitVector H.ny → BitVector H.nz),
      G ∈ reedMullerCode H.ny d ∧
      (∀ i : Fin H.nz, (fun y => P y i) ∈ reedMullerCode H.ny (d - j)) ∧
      H.eval = affineZTemplate G P := by
  let Fy : Finset (Finset (Fin H.ny)) :=
    (H.monomials.filter fun T => ∀ r : Fin H.nz, Fin.natAdd H.ny r ∉ T).image
      (fun T => Finset.univ.filter fun i : Fin H.ny => Fin.castAdd H.nz i ∈ T)
  let Fp (r : Fin H.nz) : Finset (Finset (Fin H.ny)) :=
    (H.monomials.filter fun T => Fin.natAdd H.ny r ∈ T).image
      (fun T => Finset.univ.filter fun i : Fin H.ny => Fin.castAdd H.nz i ∈ T)
  let G : BitVector H.ny → ZMod 2 := xorMonomialSum Fy
  let P : BitVector H.ny → BitVector H.nz := fun y r => xorMonomialSum (Fp r) y
  have hGmem : G ∈ reedMullerCode H.ny d := by
    refine xorMonomialSum_mem_reedMuller fun U hU => ?_
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hU
    have hTm := (Finset.mem_filter.1 hT).1
    have hcost := H.deg_le T hTm
    unfold monomialCost at hcost
    calc (Finset.univ.filter fun i : Fin H.ny => Fin.castAdd H.nz i ∈ T).card
        ≤ T.card := by
          refine Finset.card_le_card_of_injOn (Fin.castAdd H.nz)
            (fun i hi => (Finset.mem_filter.1 hi).2)
            (fun _ _ _ _ h => Fin.castAdd_injective _ _ h)
      _ ≤ ∑ a ∈ T, templateCost H.ny H.nz j a := by
          calc T.card = ∑ _a ∈ T, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun a ha => by
                revert ha
                refine Fin.addCases (fun _ _ => by simp [templateCost]) (fun r ha => ?_) a
                exfalso; exact (Finset.mem_filter.1 hT).2 r ha
      _ ≤ d := hcost
  have hPmem (r : Fin H.nz) : (fun y => P y r) ∈ reedMullerCode H.ny (d - j) := by
    refine xorMonomialSum_mem_reedMuller fun U hU => ?_
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hU
    have hTm := (Finset.mem_filter.1 hT).1
    have hTr := (Finset.mem_filter.1 hT).2
    have hcost := H.deg_le T hTm
    unfold monomialCost at hcost
    rw [← Finset.add_sum_erase _ _ hTr] at hcost
    have hcr : templateCost H.ny H.nz j (Fin.natAdd H.ny r) = j := by simp [templateCost]
    rw [hcr] at hcost
    have hcard : (Finset.univ.filter fun i : Fin H.ny => Fin.castAdd H.nz i ∈ T).card ≤
        (T.erase (Fin.natAdd H.ny r)).card := by
      refine Finset.card_le_card_of_injOn (Fin.castAdd H.nz) ?_
        (fun _ _ _ _ h => Fin.castAdd_injective _ _ h)
      intro i hi
      exact Finset.mem_erase.2 ⟨fin_castAdd_ne_natAdd i r, (Finset.mem_filter.1 hi).2⟩
    have hle : (T.erase (Fin.natAdd H.ny r)).card ≤ ∑ a ∈ T.erase (Fin.natAdd H.ny r), templateCost H.ny H.nz j a := by
      calc (T.erase (Fin.natAdd H.ny r)).card = ∑ _a ∈ T.erase (Fin.natAdd H.ny r), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun a ha => by
            revert ha
            refine Fin.addCases (fun _ _ => by simp [templateCost]) (fun r' ha => ?_) a
            have hr'ne : Fin.natAdd H.ny r' ≠ Fin.natAdd H.ny r := (Finset.mem_erase.1 ha).1
            have hr'in : Fin.natAdd H.ny r' ∈ T := (Finset.mem_erase.1 ha).2
            exfalso; exact hr'ne (congrArg (Fin.natAdd H.ny) (hlin T hTm r' r hr'in hTr))
    omega
  refine ⟨G, P, hGmem, hPmem, ?_⟩
  funext y z
  unfold WeightedTemplate.eval templateEval affineZTemplate G P xorMonomialSum dotProduct
  -- Partition H.monomials into z-free sets and sets containing a unique z-variable r
  let S0 := H.monomials.filter fun T => ∀ r : Fin H.nz, Fin.natAdd H.ny r ∉ T
  let Sr (r : Fin H.nz) := H.monomials.filter fun T => Fin.natAdd H.ny r ∈ T
  have hpart : H.monomials = S0 ∪ Finset.univ.biUnion Sr := by
    ext T
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, S0, Sr]
    by_cases h : ∃ r : Fin H.nz, Fin.natAdd H.ny r ∈ T
    · obtain ⟨r, hr⟩ := h
      exact ⟨fun hT => Or.inr ⟨r, hT, hr⟩, fun h' => h'.elim And.left (fun ⟨_, hT, _⟩ => hT)⟩
    · push Not at h
      exact ⟨fun hT => Or.inl ⟨hT, h⟩, fun h' => h'.elim And.left (fun ⟨_, hT, _⟩ => hT)⟩
  have hdisj0 : Disjoint S0 (Finset.univ.biUnion Sr) := by
    rw [Finset.disjoint_left]
    intro T hT0 hTr
    rw [Finset.mem_biUnion] at hTr
    obtain ⟨r, _, hr⟩ := hTr
    exact (Finset.mem_filter.1 hT0).2 r (Finset.mem_filter.1 hr).2
  have hdisjr : Set.PairwiseDisjoint (Finset.univ : Finset (Fin H.nz)) Sr := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T ha hb
    exact hab (hlin T (Finset.mem_filter.1 ha).1 a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
  rw [hpart, Finset.sum_union hdisj0, Finset.sum_biUnion hdisjr]
  congr 1
  · -- z-free sum equals G y
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hno := (Finset.mem_filter.1 hT).2
      symm
      refine Finset.prod_nbij (Fin.castAdd H.nz) (fun i hi => (Finset.mem_filter.1 hi).2)
        (fun _ _ _ _ h => Fin.castAdd_injective _ _ h) ?_ (fun i _ => by simp)
      intro a ha
      revert ha
      refine Fin.addCases (fun i ha => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩)
        (fun r ha => absurd ha (hno r)) a
    · intro A hA B hB hab
      ext a
      refine Fin.addCases (fun i => ?_) (fun r => by
        simp [(Finset.mem_filter.1 hA).2 r, (Finset.mem_filter.1 hB).2 r]) a
      have := Finset.ext_iff.1 hab i
      simpa using this
  · -- z-linear sum equals ∑ r, z r * P y r
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_image]
    · refine Finset.sum_congr rfl fun T hT => ?_
      have hTm := (Finset.mem_filter.1 hT).1
      have hTr := (Finset.mem_filter.1 hT).2
      rw [← Finset.mul_prod_erase T _ hTr]
      simp only [Fin.append_right]
      congr 1
      symm
      refine Finset.prod_nbij (Fin.castAdd H.nz)
        (fun i hi => Finset.mem_erase.2 ⟨fin_castAdd_ne_natAdd i r, (Finset.mem_filter.1 hi).2⟩)
        (fun _ _ _ _ h => Fin.castAdd_injective _ _ h) ?_ (fun i _ => by simp)
      intro a ha
      revert ha
      refine Fin.addCases (fun i ha => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_erase.1 ha).2⟩, rfl⟩)
        (fun r' ha => absurd (congrArg (Fin.natAdd H.ny) (hlin T hTm r' r (Finset.mem_erase.1 ha).2 hTr))
          (Finset.mem_erase.1 ha).1) a
    · intro A hA B hB hab
      ext a
      refine Fin.addCases (fun i => ?_) (fun r' => ?_) a
      · have := Finset.ext_iff.1 hab i; simpa using this
      · by_cases hrr' : r' = r
        · subst hrr'; simp [(Finset.mem_filter.1 hA).2, (Finset.mem_filter.1 hB).2]
        · have hA' : Fin.natAdd H.ny r' ∉ A := fun h =>
            hrr' (hlin A (Finset.mem_filter.1 hA).1 r' r h (Finset.mem_filter.1 hA).2)
          have hB' : Fin.natAdd H.ny r' ∉ B := fun h =>
            hrr' (hlin B (Finset.mem_filter.1 hB).1 r' r h (Finset.mem_filter.1 hB).2)
          simp [hA', hB']

/-- Averaging bound (Eq. 21): for an affine-in-`z` template `G(y) + z · P(y)` with
`P_i ∈ RM(ℓ, ny)` and `h = E(H)`, `wt_rel(H) ≥ 2^{-ℓ} * (1 - 2^{-h})`. -/
theorem affineZ_relWeight_ge {ny nz ℓ : ℕ} (G : BitVector ny → ZMod 2) (P : BitVector ny → BitVector nz)
    (hP : ∀ i : Fin nz, (fun y => P y i) ∈ reedMullerCode ny ℓ) :
    let h := nz - Module.finrank (ZMod 2) (templateStabilizer (affineZTemplate G P))
    (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ h) ≤
      (1 - booleanBias (fun p : BitVector ny × BitVector nz => affineZTemplate G P p.1 p.2)) / 2 := by
  intro h
  -- First show wt_rel(H) ≥ (1/2) * Prob_y[P y ≠ 0]
  have h1 : (1 / 2 : ℝ) * (((Finset.univ.filter fun y : BitVector ny => P y ≠ 0).card : ℝ) / (2 : ℝ) ^ ny) ≤
      (1 - booleanBias (fun p : BitVector ny × BitVector nz => affineZTemplate G P p.1 p.2)) / 2 := by
    rw [affineZTemplate_bias]
    have hcard : (Fintype.card (BitVector ny) : ℝ) = (2 : ℝ) ^ ny := by
      simp [BitVector, Fintype.card_fun, ZMod.card]
    rw [hcard]
    have hsum_le : (∑ y : BitVector ny, if P y = 0 then signChar (G y) else 0) ≤
        ((Finset.univ.filter fun y : BitVector ny => P y = 0).card : ℝ) := by
      rw [← Finset.sum_filter]
      calc ∑ y ∈ Finset.univ.filter (fun y => P y = 0), signChar (G y)
          ≤ ∑ _y ∈ Finset.univ.filter (fun y => P y = 0), (1 : ℝ) := Finset.sum_le_sum fun y _ => by
            unfold signChar; split_ifs <;> norm_num
        _ = _ := by simp
    have hpart : ((Finset.univ.filter fun y : BitVector ny => P y = 0).card : ℝ) +
        ((Finset.univ.filter fun y : BitVector ny => P y ≠ 0).card : ℝ) = (2 : ℝ) ^ ny := by
      have hn := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitVector ny)))
        (p := fun y => P y = 0)
      rw [Finset.card_univ, show Fintype.card (BitVector ny) = 2 ^ ny by simp [BitVector, Fintype.card_fun, ZMod.card]] at hn
      exact_mod_cast hn
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ny := by positivity
    have hdiv : (∑ y : BitVector ny, if P y = 0 then signChar (G y) else 0) / (2 : ℝ) ^ ny ≤
        1 - ((Finset.univ.filter fun y : BitVector ny => P y ≠ 0).card : ℝ) / (2 : ℝ) ^ ny := by
      rw [← div_self h2pos.ne', ← sub_div, show (2 : ℝ) ^ ny - ((Finset.univ.filter fun y => P y ≠ 0).card : ℝ) =
        ((Finset.univ.filter fun y => P y = 0).card : ℝ) by linarith]
      exact div_le_div_of_nonneg_right hsum_le h2pos.le
    linarith
  -- Now relate Prob_y[P y ≠ 0] to average weight over V = range(templateCoefficientMap P)
  let V := LinearMap.range (templateCoefficientMap P)
  have hVdim : Module.finrank (ZMod 2) V = h := by
    have hrank := (templateCoefficientMap P).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
    have hstab := affineZTemplate_stabilizer G P
    dsimp [h, V]
    rw [hstab]
    omega
  have hVcard : Fintype.card V = 2 ^ h := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hVdim]
  have hVsub : ∀ Q : V, Q.val ∈ reedMullerCode ny ℓ := by
    rintro ⟨Q, v, rfl⟩
    change templateCoefficientMap P v ∈ reedMullerCode ny ℓ
    have heq : templateCoefficientMap P v = ∑ i : Fin nz, v i • (fun y => P y i) := by
      funext y
      simp [templateCoefficientMap, dotProduct, Finset.sum_apply]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hP i)
  -- For fixed y, ∑_{Q ∈ V} (if Q y = 1 then 1 else 0) = if P y ≠ 0 then |V|/2 else 0
  have hdouble : (∑ Q : V, (rmWordWeight Q.val : ℝ)) =
      ((2 : ℝ) ^ h / 2) * ((Finset.univ.filter fun y : BitVector ny => P y ≠ 0).card : ℝ) := by
    have hswap : (∑ Q : V, (rmWordWeight Q.val : ℝ)) =
        ∑ y : BitVector ny, ((Finset.univ.filter fun Q : V => Q.val y = 1).card : ℝ) := by
      have h1 (Q : V) : (rmWordWeight Q.val : ℝ) = ∑ y : BitVector ny, if Q.val y = 1 then (1 : ℝ) else 0 := by
        unfold rmWordWeight; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap]
    have hslice (y : BitVector ny) :
        ((Finset.univ.filter fun Q : V => Q.val y = 1).card : ℝ) =
          if P y ≠ 0 then (2 : ℝ) ^ h / 2 else 0 := by
      by_cases hPy : P y = 0
      · rw [if_neg (not_not_intro hPy)]
        have hemp : (Finset.univ.filter fun Q : V => Q.val y = 1) = ∅ := by
          ext ⟨Q, v, rfl⟩
          simp [templateCoefficientMap, hPy]
        simp [hemp]
      · rw [if_pos hPy]
        -- Pick i with P y i ≠ 0, hence Q₀ = templateCoefficientMap P (Pi.single i 1) has Q₀ y = 1
        have hex : ∃ Q₀ : V, Q₀.val y = 1 := by
          have : ∃ i : Fin nz, P y i ≠ 0 := by
            by_contra! hall; exact hPy (funext hall)
          obtain ⟨i, hi⟩ := this
          have hi1 : P y i = 1 := ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (P y i)).resolve_left hi
          refine ⟨⟨templateCoefficientMap P (Pi.single i 1), ⟨Pi.single i 1, rfl⟩⟩, ?_⟩
          simp [templateCoefficientMap, hi1]
        obtain ⟨Q₀, hQ₀⟩ := hex
        -- Translation by Q₀ swaps {Q | Q y = 1} and {Q | Q y = 0}
        have hbij : (Finset.univ.filter fun Q : V => Q.val y = 1).card =
            (Finset.univ.filter fun Q : V => Q.val y ≠ 1).card := by
          refine Finset.card_bij (fun Q _ => Q + Q₀) ?_ ?_ ?_
          · intro Q hQ
            rw [Finset.mem_filter] at hQ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            change Q.val y + Q₀.val y ≠ 1
            rw [hQ.2, hQ₀]; decide
          · intro a _ b _ hab; exact add_right_cancel hab
          · intro Q hQ
            rw [Finset.mem_filter] at hQ
            have hQ0 : Q.val y = 0 := ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (Q.val y)).resolve_right hQ.2
            refine ⟨Q - Q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel Q Q₀⟩
            change Q.val y - Q₀.val y = 1
            rw [hQ0, hQ₀]; decide
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (p := fun Q : V => Q.val y = 1)
        rw [Finset.card_univ, hVcard, ← hbij] at htot
        have htotR : 2 * ((Finset.univ.filter fun Q : V => Q.val y = 1).card : ℝ) = (2 : ℝ) ^ h := by
          exact_mod_cast (by omega : 2 * (Finset.univ.filter fun Q : V => Q.val y = 1).card = 2 ^ h)
        linarith
    simp_rw [hslice, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Lower bound each nonzero Q ∈ V by 2^{-ℓ}
  have hsum_min : ((2 : ℝ) ^ h - 1) * ((1 : ℝ) / (2 : ℝ) ^ ℓ) ≤
      (∑ Q : V, (rmWordWeight Q.val : ℝ) / (2 : ℝ) ^ ny) := by
    have hnonzero_sum : ∑ Q ∈ Finset.univ.erase (0 : V), ((1 : ℝ) / (2 : ℝ) ^ ℓ) ≤
        ∑ Q ∈ Finset.univ.erase (0 : V), (rmWordWeight Q.val : ℝ) / (2 : ℝ) ^ ny := by
      refine Finset.sum_le_sum fun Q hQ => ?_
      have hQne : Q.val ≠ 0 := fun h => (Finset.mem_erase.1 hQ).1 (Subtype.ext h)
      exact reedMuller_min_relWeight (hVsub Q) hQne
    have hcard_erase : ((Finset.univ.erase (0 : V)).card : ℝ) = (2 : ℝ) ^ h - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hVcard]
      have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub h1]; simp
    rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at hnonzero_sum
    have hle_full : ∑ Q ∈ Finset.univ.erase (0 : V), (rmWordWeight Q.val : ℝ) / (2 : ℝ) ^ ny ≤
        ∑ Q : V, (rmWordWeight Q.val : ℝ) / (2 : ℝ) ^ ny := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V))]
      have h0 : (0 : ℝ) ≤ (rmWordWeight (0 : V).val : ℝ) / (2 : ℝ) ^ ny := by positivity
      linarith
    exact hnonzero_sum.trans hle_full
  have hprob_ge : (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ h) ≤
      (1 / 2 : ℝ) * (((Finset.univ.filter fun y : BitVector ny => P y ≠ 0).card : ℝ) / (2 : ℝ) ^ ny) := by
    rw [← Finset.sum_div, hdouble] at hsum_min
    have h2h : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
    have hdiv := div_le_div_of_nonneg_right hsum_min h2h.le
    have hL : ((2 : ℝ) ^ h - 1) * (1 / (2 : ℝ) ^ ℓ) / (2 : ℝ) ^ h =
        (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ h) := by
      field_simp
    have hR : (2 : ℝ) ^ h / 2 * ((Finset.univ.filter fun y : BitVector ny => P y ≠ 0).card : ℝ) /
        (2 : ℝ) ^ ny / (2 : ℝ) ^ h =
        (1 / 2 : ℝ) * (((Finset.univ.filter fun y : BitVector ny => P y ≠ 0).card : ℝ) / (2 : ℝ) ^ ny) := by
      field_simp
    rw [hL, hR] at hdiv
    exact hdiv
  exact hprob_ge.trans h1

/-- The Kaufman–Lovett–Porat template `H_{ℓ, e}(y, z) = (∏_{i < ℓ-1} y_i) * ∑_{j < e} y_{ℓ-1+j} z_j`
has cost `d - ℓ`, effective codimension `e`, and exact relative weight `2^{-ℓ} * (1 - 2^{-e})`. -/
theorem exists_klp_template {d ℓ e : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ < d) :
    ∃ H : WeightedTemplate d (d - ℓ),
      H.effectiveCodim = e ∧ H.relWeight = (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ e) := by
  let ny := (ℓ - 1) + e
  let nz := e
  let prefixSet : Finset (Fin (ny + nz)) :=
    (Finset.univ : Finset (Fin (ℓ - 1))).image fun i => Fin.castAdd nz (Fin.castAdd e i)
  let monOf (j : Fin e) : Finset (Fin (ny + nz)) :=
    insert (Fin.castAdd nz (Fin.natAdd (ℓ - 1) j)) (insert (Fin.natAdd ny j) prefixSet)
  let F : Finset (Finset (Fin (ny + nz))) := (Finset.univ : Finset (Fin e)).image monOf
  have hmon_inj : Function.Injective monOf := by
    intro j₁ j₂ heq
    have hm : Fin.natAdd ny j₁ ∈ monOf j₂ := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.1 hm with h1 | hm2
    · exact absurd h1.symm (fin_castAdd_ne_natAdd _ _)
    · rcases Finset.mem_insert.1 hm2 with h2 | h3
      · exact Fin.natAdd_injective _ _ h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h3
        exact absurd hi (fin_castAdd_ne_natAdd _ _)
  have hdeg : weightedDegreeAtMost (templateCost ny nz (d - ℓ)) F d := by
    intro T hT
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hT
    unfold monomialCost monOf
    have h1 : Fin.castAdd nz (Fin.natAdd (ℓ - 1) j) ∉ insert (Fin.natAdd ny j) prefixSet := by
      intro hm
      rcases Finset.mem_insert.1 hm with h | h
      · exact fin_castAdd_ne_natAdd _ _ h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
        have := Fin.castAdd_injective _ _ hi
        exact fin_castAdd_ne_natAdd i j this
    have h2 : Fin.natAdd ny j ∉ prefixSet := by
      intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hm
      exact fin_castAdd_ne_natAdd _ _ hi
    rw [Finset.sum_insert h1, Finset.sum_insert h2]
    have hp : ∑ a ∈ prefixSet, templateCost ny nz (d - ℓ) a = ℓ - 1 := by
      unfold prefixSet
      rw [Finset.sum_image]
      · simp [templateCost]
      · intro a _ b _ hab
        exact Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ hab)
    rw [hp]
    simp only [templateCost, Fin.addCases_left, Fin.addCases_right]
    omega
  let H : WeightedTemplate d (d - ℓ) := ⟨ny, nz, F, hdeg⟩
  -- Express H.eval as affineZTemplate 0 P where P y j = (∏_{i < ℓ-1} y_i) * y_{ℓ-1+j}
  let P : BitVector ny → BitVector nz := fun y j =>
    (∏ i : Fin (ℓ - 1), y (Fin.castAdd e i)) * y (Fin.natAdd (ℓ - 1) j)
  have heval : H.eval = affineZTemplate (fun _ => 0) P := by
    funext y z
    unfold WeightedTemplate.eval templateEval affineZTemplate xorMonomialSum dotProduct
    dsimp only [H, F]
    rw [zero_add, Finset.sum_image (fun a _ b _ h => hmon_inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold monOf P
    have h1 : Fin.castAdd nz (Fin.natAdd (ℓ - 1) j) ∉ insert (Fin.natAdd ny j) prefixSet := by
      intro hm
      rcases Finset.mem_insert.1 hm with h | h
      · exact fin_castAdd_ne_natAdd _ _ h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
        exact fin_castAdd_ne_natAdd i j (Fin.castAdd_injective _ _ hi)
    have h2 : Fin.natAdd ny j ∉ prefixSet := by
      intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hm
      exact fin_castAdd_ne_natAdd _ _ hi
    rw [Finset.prod_insert h1, Finset.prod_insert h2]
    have hpref : ∏ a ∈ prefixSet, Fin.append y z a = ∏ i : Fin (ℓ - 1), y (Fin.castAdd e i) := by
      unfold prefixSet
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun i _ => Fin.append_left y z (Fin.castAdd e i)
      · intro a _ b _ hab; exact Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ hab)
    rw [hpref, Fin.append_left, Fin.append_right]
    ring
  -- Stabilizer of H is {0}
  have hstab : templateStabilizer H.eval = ⊥ := by
    rw [heval, affineZTemplate_stabilizer, LinearMap.ker_eq_bot']
    intro v hv
    funext j
    let yj : BitVector ny := Fin.addCases (fun _ => (1 : ZMod 2)) (fun j' => if j' = j then 1 else 0)
    have h := congrFun hv yj
    change v ⬝ᵥ P yj = 0 at h
    have hPy : P yj = Pi.single j 1 := by
      funext j'
      unfold P
      have h1 : ∏ i : Fin (ℓ - 1), yj (Fin.castAdd e i) = 1 := by simp [yj]
      rw [h1, one_mul]
      simp only [yj, Fin.addCases_right]
      by_cases hj : j' = j <;> simp [hj]
    rw [hPy, dotProduct_single, mul_one] at h
    exact h
  refine ⟨H, ?_, ?_⟩
  · unfold WeightedTemplate.effectiveCodim
    rw [hstab, finrank_bot, Nat.sub_zero]
  · unfold WeightedTemplate.relWeight WeightedTemplate.bias
    rw [heval, affineZTemplate_bias]
    have hzero : signChar (0 : ZMod 2) = 1 := rfl
    simp only [hzero]
    -- Count {y : BitVector ny | P y = 0} = 2^ny - 2^e + 1? No: P y ≠ 0 iff all ℓ-1 prefix bits = 1 AND at least one of the e bits = 1
    -- So #{y | P y ≠ 0} = 2^e - 1, hence #{y | P y = 0} = 2^ny - (2^e - 1)
    have hne_card : (Finset.univ.filter fun y : BitVector ny => P y ≠ 0).card = 2 ^ e - 1 := by
      let eSplit := Fin.appendEquiv (α := ZMod 2) (ℓ - 1) e
      have hbij : (Finset.univ.filter fun y : BitVector ny => P y ≠ 0).card =
          (Finset.univ.filter fun q : BitVector e => q ≠ 0).card := by
        refine Finset.card_bij (fun y _ => fun j => y (Fin.natAdd (ℓ - 1) j)) ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨Finset.mem_univ _, fun hq => hy.2 (funext fun j => ?_)⟩
          have hj : y (Fin.natAdd (ℓ - 1) j) = 0 := congrFun hq j
          change P y j = 0; unfold P; rw [hj, mul_zero]
        · intro y₁ hy₁ y₂ hy₂ heq
          have hpref (y : BitVector ny) (hy : P y ≠ 0) (i : Fin (ℓ - 1)) : y (Fin.castAdd e i) = 1 := by
            by_contra hne
            have h0 : y (Fin.castAdd e i) = 0 :=
              ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (y (Fin.castAdd e i))).resolve_right hne
            apply hy; funext j; change P y j = 0; unfold P
            rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
          funext a
          refine Fin.addCases (fun i => ?_) (fun j => congrFun heq j) a
          rw [hpref y₁ (Finset.mem_filter.1 hy₁).2 i, hpref y₂ (Finset.mem_filter.1 hy₂).2 i]
        · intro q hq
          rw [Finset.mem_filter] at hq
          refine ⟨Fin.append (fun _ => 1) q, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro h0; apply hq.2; funext j
            have hj := congrFun h0 j
            simpa [P] using hj
          · funext j; simp
      rw [hbij]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitVector e)))
        (p := fun q : BitVector e => q = 0)
      have h0card : (Finset.univ.filter fun q : BitVector e => q = 0).card = 1 := by
        rw [Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.card_singleton]
      rw [Finset.card_univ, show Fintype.card (BitVector e) = 2 ^ e by simp [BitVector, ZMod.card],
        h0card] at htot
      change (Finset.univ.filter fun q : BitVector e => ¬q = 0).card = 2 ^ e - 1
      omega
    have heq_card : (Finset.univ.filter fun y : BitVector ny => P y = 0).card = 2 ^ ny - (2 ^ e - 1) := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitVector ny)))
        (p := fun y : BitVector ny => P y = 0)
      rw [Finset.card_univ, show Fintype.card (BitVector ny) = 2 ^ ny by simp [BitVector, Fintype.card_fun, ZMod.card],
        hne_card] at htot
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, heq_card,
      show Fintype.card (BitVector ny) = 2 ^ ny by simp [BitVector, Fintype.card_fun, ZMod.card]]
    have hle1 : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
    have hle2 : 2 ^ e - 1 ≤ 2 ^ ny := by
      have : 2 ^ e ≤ 2 ^ ny := Nat.pow_le_pow_right (by decide) (by dsimp [ny]; omega)
      omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
    push_cast
    have hny_pow : (2 : ℝ) ^ ny = (2 : ℝ) ^ (ℓ - 1) * (2 : ℝ) ^ e := by
      dsimp [ny]; rw [pow_add]
    have hℓ_pow : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hny_pow, hℓ_pow]
    field_simp
    ring

/-- Theorem 4, Part 1 (Medium-weight regime `2^{1-d} ≤ x < 1/2`, `d ≥ 3`):
exact cumulative leading constant `e * choose(m, s) + O(m^{s-1})`, exact count at step endpoints,
and uniform error bound on compact subintervals of each plateau. -/
theorem fixed_degree_cumulative_medium (hReg : NonclassicalRegularity)
    {d ℓ : ℕ} (hd : 3 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ + 2 ≤ d)
    {x : ℝ} (hxLo : (1 : ℝ) / (2 : ℝ) ^ (ℓ + 1) ≤ x) (hxHi : x < (1 : ℝ) / (2 : ℝ) ^ ℓ) :
    let s := d - ℓ
    let e := ⌊Real.logb 2 (1 / (1 - (2 : ℝ) ^ ℓ * x))⌋₊
    2 ≤ s ∧ 1 ≤ e ∧
    (fun m : ℕ => Real.logb 2 (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) -
      (e : ℝ) * (m.choose s : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (s - 1)) := by
  intro s e
  have hs2 : 2 ≤ s := by dsimp [s]; omega
  have h1sub_pos : 0 < 1 - (2 : ℝ) ^ ℓ * x := by
    have := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ ℓ)).1 hxHi
    linarith
  have h1sub_le : 1 - (2 : ℝ) ^ ℓ * x ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ ℓ * x ≥ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hxLo (by positivity : 0 ≤ (2 : ℝ) ^ ℓ)
      rw [mul_one_div, pow_succ, div_mul_eq_div_div, div_self (by positivity)] at this
      linarith
    linarith
  have he1 : 1 ≤ e := by
    dsimp [e]
    apply (Nat.le_floor_iff (Real.logb_nonneg (by norm_num) (by
      rw [le_div_iff₀ h1sub_pos]; linarith))).2
    rw [Nat.cast_one, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    rw [le_div_iff₀ h1sub_pos]; linarith
  -- x lies in [2^{-ℓ}(1 - 2^{-e}), 2^{-ℓ}(1 - 2^{-(e+1)}))
  have hlog_ge : (e : ℝ) ≤ Real.logb 2 (1 / (1 - (2 : ℝ) ^ ℓ * x)) :=
    Nat.floor_le (Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ h1sub_pos]; linarith))
  have hlog_lt : Real.logb 2 (1 / (1 - (2 : ℝ) ^ ℓ * x)) < (e + 1 : ℝ) := by
    simpa [e] using Nat.lt_floor_add_one (Real.logb 2 (1 / (1 - (2 : ℝ) ^ ℓ * x)))
  have hx_ge_end : (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ e) ≤ x := by
    have hpow : (2 : ℝ) ^ e ≤ 1 / (1 - (2 : ℝ) ^ ℓ * x) := by
      have := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).1 hlog_ge
      rwa [Real.rpow_natCast] at this
    have hmul := (le_div_iff₀ h1sub_pos).1 hpow
    have h1 : 1 - (2 : ℝ) ^ ℓ * x ≤ 1 / (2 : ℝ) ^ e := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2 : (2 : ℝ) ^ ℓ * x ≥ 1 - 1 / (2 : ℝ) ^ e := by linarith
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hx_lt_next : x < (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ (e + 1)) := by
    have hpow : 1 / (1 - (2 : ℝ) ^ ℓ * x) < (2 : ℝ) ^ (e + 1) := by
      have h1 := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).1 hlog_lt
      rw [show (e + 1 : ℝ) = ((e + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at h1
      exact h1
    have hmul := (div_lt_iff₀ h1sub_pos).1 hpow
    have h1 : 1 / (2 : ℝ) ^ (e + 1) < 1 - (2 : ℝ) ^ ℓ * x := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    linarith
  have hx_mem : x ∈ Ioc (0 : ℝ) (1 / 2) := by
    refine ⟨lt_of_lt_of_le (by positivity) hxLo, ?_⟩
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hℓ1
    have h1 : (1 : ℝ) / (2 : ℝ) ^ ℓ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow
    linarith
  have hvalid : (1 : ℝ) / (2 : ℝ) ^ d ≤ x := by
    have hle : ℓ + 1 ≤ d := by omega
    have hpow : (2 : ℝ) ^ (ℓ + 1) ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hle
    exact (one_div_le_one_div_of_le (by positivity) hpow).trans hxLo
  -- Apply Theorem 3 to cumulative target
  obtain ⟨C₀, sStar, eStar, hsLo, hsHi, hePos, hMax, ⟨Hstar, _, hHstarW, hHstarE⟩, hAsymp⟩ :=
    weighted_template_characterization hReg hd hx_mem .cumulative hvalid
  -- Show sStar = s and eStar = e
  obtain ⟨Hklp, hKlpE, hKlpW⟩ := exists_klp_template (e := e) hℓ1 (by omega : ℓ < d)
  have hKlp_mem : Hklp.relWeight ∈ (TemplateTarget.cumulative (x := x)).interval :=
    ⟨template_relWeight_nonneg Hklp, hKlpW ▸ hx_ge_end⟩
  have hsStar_le : sStar ≤ s :=
    template_cost_le_of_relWeight_lt Hstar hsLo (hHstarE ▸ hePos) (lt_of_le_of_lt hHstarW.2 hxHi)
  have hs_le_sStar : s ≤ sStar := by
    rcases hMax s (by omega) (by omega) Hklp hKlp_mem (hKlpE ▸ he1) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hsEq : sStar = s := le_antisymm hsStar_le hs_le_sStar
  subst hsEq
  have he_le_eStar : e ≤ eStar := by
    rcases hMax s (by omega) (by omega) Hklp hKlp_mem (hKlpE ▸ he1) with hlt | ⟨_, hle⟩
    · exact absurd hlt (lt_irrefl _)
    · rwa [hKlpE] at hle
  have heStar_le_e : eStar ≤ e := by
    have hlin := template_linear_in_z_of_relWeight_lt hℓd Hstar (lt_of_le_of_lt hHstarW.2 hxHi)
    obtain ⟨G, P, _, hP, heval⟩ := template_eq_affineZ_of_linear_in_z Hstar hlin
    have hP' : ∀ i : Fin Hstar.nz, (fun y => P y i) ∈ reedMullerCode Hstar.ny ℓ := by
      have : d - s = ℓ := by dsimp [s]; omega
      simpa [this] using hP
    have havg := affineZ_relWeight_ge G P hP'
    have hrel_eq : (1 - booleanBias (fun p : BitVector Hstar.ny × BitVector Hstar.nz =>
        affineZTemplate G P p.1 p.2)) / 2 = Hstar.relWeight := by
      unfold WeightedTemplate.relWeight WeightedTemplate.bias; rw [heval]
    have hcodim_eq : Hstar.nz - Module.finrank (ZMod 2) (templateStabilizer (affineZTemplate G P)) = eStar := by
      rw [← heval]; exact hHstarE
    rw [hrel_eq, hcodim_eq] at havg
    have hlt : (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ eStar) <
        (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ (e + 1)) :=
      lt_of_le_of_lt (havg.trans hHstarW.2) hx_lt_next
    have h1 : (1 : ℝ) / (2 : ℝ) ^ (e + 1) < (1 : ℝ) / (2 : ℝ) ^ eStar := by
      have hpos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ ℓ := by positivity
      nlinarith
    have h2 : (2 : ℝ) ^ eStar < (2 : ℝ) ^ (e + 1) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)] at h1
      exact h1
    have h3 : eStar < e + 1 := by
      by_contra! hge
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge).not_gt h2
    omega
  have heEq : eStar = e := le_antisymm heStar_le_e he_le_eStar
  subst heEq
  exact ⟨hs2, he1, hAsymp⟩

/-- Theorem 4, Part 1 (Step endpoint exact count and plateau uniformity). -/
theorem fixed_degree_cumulative_plateau_and_endpoint (hReg : NonclassicalRegularity)
    {d ℓ e : ℕ} (hd : 3 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ + 2 ≤ d) (he1 : 1 ≤ e) :
    let s := d - ℓ
    let x₀ := (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ e)
    ((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d x₀ : ℝ) -
      (e : ℝ) * (m.choose s : ℝ)) =O[atTop] (fun m : ℕ => (m : ℝ) ^ (s - 1))) ∧
    (∀ δ : ℝ, 0 < δ → x₀ ≤ (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ (e + 1)) - δ →
      ∃ C : ℝ, ∀ᶠ m in atTop, ∀ x ∈ Icc x₀ ((1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ (e + 1)) - δ),
        |Real.logb 2 (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) - (e : ℝ) * (m.choose s : ℝ)| ≤
          C * (m : ℝ) ^ (s - 1)) := by
  intro s x₀
  have h1 : (1 : ℝ) / (2 : ℝ) ^ (ℓ + 1) ≤ x₀ := by
    dsimp [x₀]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ e := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he1
    have hinv : (1 : ℝ) / (2 : ℝ) ^ e ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpow
    calc (1 : ℝ) / (2 : ℝ) ^ (ℓ + 1)
        = (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 / 2) := by rw [pow_succ]; ring
      _ ≤ (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : x₀ < (1 : ℝ) / (2 : ℝ) ^ ℓ := by
    dsimp [x₀]
    have hpos1 : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ ℓ := by positivity
    have hpos2 : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ e := by positivity
    nlinarith
  have he_eq : ⌊Real.logb 2 (1 / (1 - (2 : ℝ) ^ ℓ * x₀))⌋₊ = e := by
    have hval : 1 / (1 - (2 : ℝ) ^ ℓ * x₀) = (2 : ℝ) ^ e := by
      dsimp [x₀]; field_simp; ring
    rw [hval, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.floor_natCast]
  have hcum0 := (fixed_degree_cumulative_medium hReg hd hℓ1 hℓd h1 h2).2.2
  rw [he_eq] at hcum0
  obtain ⟨Hklp, hKlpE, hKlpW⟩ := exists_klp_template (e := e) hℓ1 (by omega : ℓ < d)
  constructor
  · -- Exact count at step endpoint x₀: lower bound from Hklp, upper bound from cumulative at x₀
    obtain ⟨k, hkEq⟩ : ∃ k, s = k + 1 := ⟨s - 1, by dsimp [s]; omega⟩
    have hLower := template_target_lower_bound (by omega : 1 ≤ s) (.exact (x := x₀)) Hklp
      (by rw [TemplateTarget.interval, Set.mem_singleton_iff]; exact hKlpW)
    obtain ⟨U, hU⟩ := isBigO_iff.1 hcum0
    refine isBigO_iff.2 ⟨max ((e : ℝ) * (Hklp.totalVars + k + 1 : ℕ)) U, ?_⟩
    filter_upwards [hLower, hU, eventually_ge_atTop 1] with m hlo hhi hm1
    have hle_cum : rmExactRelWeightCount m d x₀ ≤ rmLowWeightCount m d ⌊x₀ * (2 : ℝ) ^ m⌋₊ := by
      unfold rmExactRelWeightCount rmLowWeightCount
      let inc : { c : reedMullerCode m d // (rmWordWeight c.val : ℝ) / (2 : ℝ) ^ m = x₀ } →
          { c : reedMullerCode m d // rmWordWeight c.val ≤ ⌊x₀ * (2 : ℝ) ^ m⌋₊ } :=
        fun c => ⟨c.val, Nat.le_floor ((div_eq_iff (by positivity)).1 c.property).le⟩
      exact Nat.card_le_card_of_injective inc fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hpos_ex : (0 : ℝ) < (rmExactRelWeightCount m d x₀ : ℝ) := by
      by_contra! h0
      have hz : rmExactRelWeightCount m d x₀ = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
      simp [TemplateTarget.count, hz] at hlo
      have hpos_lhs : 0 < (Hklp.effectiveCodim : ℝ) * ∑ i ∈ range (s + 1), (((m - Hklp.totalVars).choose i) : ℝ) := by
        rw [hKlpE]
        refine mul_pos (by exact_mod_cast he1) ?_
        have h0in : 0 ∈ range (s + 1) := Finset.mem_range.2 (by omega)
        have hge := Finset.single_le_sum (f := fun i => (((m - Hklp.totalVars).choose i) : ℝ))
          (fun _ _ => Nat.cast_nonneg _) h0in
        simp only [Nat.choose_zero_right, Nat.cast_one] at hge
        linarith
      linarith
    have hlog_le : Real.logb 2 (rmExactRelWeightCount m d x₀ : ℝ) ≤
        Real.logb 2 (rmLowWeightCount m d ⌊x₀ * (2 : ℝ) ^ m⌋₊ : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) hpos_ex (by exact_mod_cast hle_cum)
    have hb := (abs_le.1 (choose_sum_fixed_offset_bound m Hklp.totalVars k hm1)).1
    have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg e : 0 ≤ (e : ℝ))
    rw [hKlpE, TemplateTarget.count] at hlo
    have hrg : range (s + 1) = range (k + 2) := by rw [hkEq]
    rw [hrg] at hlo
    have hp : (0 : ℝ) ≤ (m : ℝ) ^ k := by positivity
    have hdl : d - ℓ = k + 1 := hkEq
    have hch : m.choose s = m.choose (k + 1) := by rw [hkEq]
    have hsub : s - 1 = k := by omega
    rw [hdl, Nat.add_sub_cancel] at hhi
    rw [hch, hsub]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp] at hhi ⊢
    have hhi_ub := (abs_le.1 hhi).2
    rw [abs_le]
    have hL1 := mul_le_mul_of_nonneg_right (le_max_left ((e : ℝ) * (Hklp.totalVars + k + 1 : ℕ)) U) hp
    have hU1 := mul_le_mul_of_nonneg_right (le_max_right ((e : ℝ) * (Hklp.totalVars + k + 1 : ℕ)) U) hp
    exact ⟨by linarith, by linarith⟩
  · -- Plateau uniformity on [x₀, x₁] by monotonicity
    intro δ hδ hx₀₁
    let x₁ := (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ (e + 1)) - δ
    have hx₁Lo : (1 : ℝ) / (2 : ℝ) ^ (ℓ + 1) ≤ x₁ := h1.trans hx₀₁
    have hx₁Hi : x₁ < (1 : ℝ) / (2 : ℝ) ^ ℓ := by
      dsimp [x₁]
      have hpos1 : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ ℓ := by positivity
      have hpos2 : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (e + 1) := by positivity
      nlinarith
    have he₁_eq : ⌊Real.logb 2 (1 / (1 - (2 : ℝ) ^ ℓ * x₁))⌋₊ = e := by
      have h1sub_pos : 0 < 1 - (2 : ℝ) ^ ℓ * x₁ := by
        have := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ ℓ)).1 hx₁Hi
        linarith
      have hlo : (2 : ℝ) ^ e ≤ 1 / (1 - (2 : ℝ) ^ ℓ * x₁) := by
        rw [le_div_iff₀ h1sub_pos]
        have hmul := mul_le_mul_of_nonneg_left hx₀₁ (by positivity : 0 ≤ (2 : ℝ) ^ ℓ)
        have hval : (2 : ℝ) ^ ℓ * x₀ = 1 - 1 / (2 : ℝ) ^ e := by dsimp [x₀]; field_simp
        rw [hval] at hmul
        have : 1 - (2 : ℝ) ^ ℓ * x₁ ≤ 1 / (2 : ℝ) ^ e := by linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (2 : ℝ) ^ e)
        rwa [mul_one_div_cancel (by positivity)] at this
      have hhi : 1 / (1 - (2 : ℝ) ^ ℓ * x₁) < (2 : ℝ) ^ (e + 1) := by
        rw [div_lt_iff₀ h1sub_pos]
        have hlt : x₁ < (1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ (e + 1)) := by dsimp [x₁]; linarith
        have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (2 : ℝ) ^ ℓ)
        have hval : (2 : ℝ) ^ ℓ * ((1 : ℝ) / (2 : ℝ) ^ ℓ * (1 - (1 : ℝ) / (2 : ℝ) ^ (e + 1))) =
            1 - 1 / (2 : ℝ) ^ (e + 1) := by field_simp
        rw [hval] at hmul
        have : 1 / (2 : ℝ) ^ (e + 1) < 1 - (2 : ℝ) ^ ℓ * x₁ := by linarith
        have := mul_lt_mul_of_pos_left this (by positivity : 0 < (2 : ℝ) ^ (e + 1))
        rwa [mul_one_div_cancel (by positivity)] at this
      have hlog_ge : (e : ℝ) ≤ Real.logb 2 (1 / (1 - (2 : ℝ) ^ ℓ * x₁)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
        exact hlo
      have hlog_lt : Real.logb 2 (1 / (1 - (2 : ℝ) ^ ℓ * x₁)) < ((e + 1 : ℕ) : ℝ) := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast]
        exact hhi
      exact (Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])).2
        ⟨hlog_ge, by push_cast at hlog_lt; exact hlog_lt⟩
    have hcum1 := (fixed_degree_cumulative_medium hReg hd hℓ1 hℓd hx₁Lo hx₁Hi).2.2
    rw [he₁_eq] at hcum1
    obtain ⟨C₀, hC₀⟩ := isBigO_iff.1 hcum0
    obtain ⟨C₁, hC₁⟩ := isBigO_iff.1 hcum1
    refine ⟨max C₀ C₁, ?_⟩
    filter_upwards [hC₀, hC₁] with m hm0 hm1 x hx
    have hpos0 : (0 : ℝ) < (rmLowWeightCount m d ⌊x₀ * (2 : ℝ) ^ m⌋₊ : ℝ) := by
      exact_mod_cast rmLowWeightCount_pos m d _
    have hmono_lo : rmLowWeightCount m d ⌊x₀ * (2 : ℝ) ^ m⌋₊ ≤ rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ := by
      unfold rmLowWeightCount
      have hfl : ⌊x₀ * (2 : ℝ) ^ m⌋₊ ≤ ⌊x * (2 : ℝ) ^ m⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hx.1 (by positivity))
      let inc : { c : reedMullerCode m d // rmWordWeight c.val ≤ ⌊x₀ * (2 : ℝ) ^ m⌋₊ } →
          { c : reedMullerCode m d // rmWordWeight c.val ≤ ⌊x * (2 : ℝ) ^ m⌋₊ } :=
        fun c => ⟨c.val, c.property.trans hfl⟩
      exact Nat.card_le_card_of_injective inc fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hmono_hi : rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ ≤ rmLowWeightCount m d ⌊x₁ * (2 : ℝ) ^ m⌋₊ := by
      unfold rmLowWeightCount
      have hfl : ⌊x * (2 : ℝ) ^ m⌋₊ ≤ ⌊x₁ * (2 : ℝ) ^ m⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hx.2 (by positivity))
      let inc : { c : reedMullerCode m d // rmWordWeight c.val ≤ ⌊x * (2 : ℝ) ^ m⌋₊ } →
          { c : reedMullerCode m d // rmWordWeight c.val ≤ ⌊x₁ * (2 : ℝ) ^ m⌋₊ } :=
        fun c => ⟨c.val, c.property.trans hfl⟩
      exact Nat.card_le_card_of_injective inc fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    have hlog_lo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos0 (Nat.cast_le (α := ℝ).2 hmono_lo)
    have hpos_x : (0 : ℝ) < (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) := by
      exact_mod_cast rmLowWeightCount_pos m d _
    have hlog_hi := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_x (Nat.cast_le (α := ℝ).2 hmono_hi)
    have hp : (0 : ℝ) ≤ (m : ℝ) ^ (d - ℓ - 1) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp] at hm0 hm1
    rw [abs_le]
    have hA := mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) hp
    have hB := mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) hp
    exact ⟨by linarith [(abs_le.1 hm0).1], by linarith [(abs_le.1 hm1).2]⟩

/-- External low-weight classification and enumeration for `RM(d, m)` below `2 d_min`
(Kasami–Tokura 1970; Sloane–Berlekamp 1970; Section II-C item 4 and Appendix B):
for fixed `d ≥ 2` and `e ≥ 1`, the exact shell at `2^{1-d}(1 - 2^{-e})` and the cumulative
count below `2^{1-d}(1 - 2^{-(e+1)})` are bracketed by the Type-1 Gaussian/quadratic product
and the sum of Type-1 and Type-2 terms over `1 ≤ μ ≤ e`. -/
def KasamiTokuraLowWeightEnumeration : Prop :=
  ∀ (d e : ℕ), 2 ≤ d → 1 ≤ e →
    let x_e (μ : ℕ) : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1) * (1 - (1 : ℝ) / (2 : ℝ) ^ μ)
    let type1 (m μ : ℕ) : ℝ :=
      if μ = 1 then (2 : ℝ) ^ d * gaussianTwo m d
      else (2 : ℝ) ^ (d - 2) * gaussianTwo m (d - 2) * quadraticLowWeightEnumerator (m - (d - 2)) μ
    let type2 (m μ : ℕ) : ℝ :=
      if 2 ≤ μ ∧ μ ≤ d then
        (2 : ℝ) ^ (d - μ) * gaussianTwo m (d - μ) * ((2 : ℝ) ^ μ * gaussianTwo (m - (d - μ)) μ) ^ 2
      else 0
    ∀ᶠ m in atTop,
      type1 m e ≤ (rmExactRelWeightCount m d (x_e e) : ℝ) ∧
      (∀ x : ℝ, x_e e ≤ x → x < x_e (e + 1) →
        (rmExactRelWeightCount m d (x_e e) : ℝ) ≤ (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) ∧
        (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) ≤
          1 + ∑ μ ∈ Finset.Icc 1 e, (type1 m μ + type2 m μ))

private theorem gaussianTwo_const_pos (k : ℕ) :
    0 < ∏ i ∈ range k, (1 : ℝ) / ((2 : ℝ) ^ i * ((2 : ℝ) ^ (i + 1) - 1)) := by
  refine Finset.prod_pos fun i _ => div_pos one_pos (mul_pos (by positivity) ?_)
  have : (2 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos i)
  linarith

private theorem quadraticLowWeight_const_pos (k : ℕ) :
    0 < (2 : ℝ) ^ (k * (k + 1)) *
      ∏ i ∈ range k, (1 / ((2 : ℝ) ^ (2 * i) * ((4 : ℝ) ^ (i + 1) - 1))) * (1 / (2 : ℝ) ^ (2 * i + 1)) := by
  refine mul_pos (by positivity) (Finset.prod_pos fun i _ => mul_pos (div_pos one_pos (mul_pos (by positivity) ?_)) (by positivity))
  have : (4 : ℝ) ≤ (4 : ℝ) ^ (i + 1) := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos i)
  linarith

private theorem gaussianTwo_shifted_tendsto (k s : ℕ) :
    Tendsto (fun m => gaussianTwo (m - s) k / (2 : ℝ) ^ (k * m)) atTop
      (𝓝 ((1 / (2 : ℝ) ^ (k * s)) * ∏ i ∈ range k, 1 / ((2 : ℝ) ^ i * ((2 : ℝ) ^ (i + 1) - 1)))) := by
  have hm : Tendsto (fun m : ℕ => m - s) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b + s)] with m hm; omega
  have h := ((gaussianTwo_normalized_tendsto k).comp hm).const_mul (1 / (2 : ℝ) ^ (k * s))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop s] with m hm
  have he : k * m = k * s + k * (m - s) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hm]
  simp only [Function.comp_apply, he, pow_add]
  field_simp

private theorem quadraticLowWeight_shifted_tendsto (k s : ℕ) :
    Tendsto (fun m => quadraticLowWeightEnumerator (m - s) k / (2 : ℝ) ^ (2 * k * m)) atTop
      (𝓝 ((1 / (2 : ℝ) ^ (2 * k * s)) * ((2 : ℝ) ^ (k * (k + 1)) *
        ∏ i ∈ range k, (1 / ((2 : ℝ) ^ (2 * i) * ((4 : ℝ) ^ (i + 1) - 1))) * (1 / (2 : ℝ) ^ (2 * i + 1))))) := by
  have hm : Tendsto (fun m : ℕ => m - s) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b + s)] with m hm; omega
  have h := ((quadraticLowWeightEnumerator_normalized_tendsto k).comp hm).const_mul (1 / (2 : ℝ) ^ (2 * k * s))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop s] with m hm
  have he : 2 * k * m = 2 * k * s + 2 * k * (m - s) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hm]
  simp only [Function.comp_apply, he, pow_add]
  field_simp

/-- Theorem 4, Part 2 (Low-weight regime `2^{-d} ≤ x < 2^{1-d}`, `d ≥ 2`):
both the cumulative count and the exact shell count at `2^{1-d}(1 - 2^{-e})` satisfy
`log₂ A = (d - 2 + 2e) m + O_{d, e}(1)`. -/
theorem fixed_degree_cumulative_low (hKT : KasamiTokuraLowWeightEnumeration)
    {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hxLo : (1 : ℝ) / (2 : ℝ) ^ d ≤ x) (hxHi : x < (1 : ℝ) / (2 : ℝ) ^ (d - 1)) :
    let e := ⌊Real.logb 2 (1 / (1 - (2 : ℝ) ^ (d - 1) * x))⌋₊
    1 ≤ e ∧
    ((fun m : ℕ => Real.logb 2 (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) -
      ((d - 2 + 2 * e : ℕ) : ℝ) * (m : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) ∧
    ((fun m : ℕ => Real.logb 2 (rmExactRelWeightCount m d
        ((1 : ℝ) / (2 : ℝ) ^ (d - 1) * (1 - (1 : ℝ) / (2 : ℝ) ^ e)) : ℝ) -
      ((d - 2 + 2 * e : ℕ) : ℝ) * (m : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) := by
  intro e
  have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (d - 1) * x := by
    have := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (d - 1))).1 hxHi
    linarith
  have h1sub_le : 1 - (2 : ℝ) ^ (d - 1) * x ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ (d - 1) * x ≥ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hxLo (by positivity : 0 ≤ (2 : ℝ) ^ (d - 1))
      have hd_eq : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 1) * 2 := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hd_eq, mul_one_div, div_mul_eq_div_div, div_self (by positivity)] at this
      linarith
    linarith
  have he1 : 1 ≤ e := by
    dsimp [e]
    apply (Nat.le_floor_iff (Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ h1sub_pos]; linarith))).2
    rw [Nat.cast_one, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one, le_div_iff₀ h1sub_pos]
    linarith
  let x_e (μ : ℕ) : ℝ := (1 : ℝ) / (2 : ℝ) ^ (d - 1) * (1 - (1 : ℝ) / (2 : ℝ) ^ μ)
  have hx_ge : x_e e ≤ x := by
    have hlog_ge : (e : ℝ) ≤ Real.logb 2 (1 / (1 - (2 : ℝ) ^ (d - 1) * x)) :=
      Nat.floor_le (Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ h1sub_pos]; linarith))
    have hpow : (2 : ℝ) ^ e ≤ 1 / (1 - (2 : ℝ) ^ (d - 1) * x) := by
      have := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).1 hlog_ge
      rwa [Real.rpow_natCast] at this
    have hmul := (le_div_iff₀ h1sub_pos).1 hpow
    have h1 : 1 - (2 : ℝ) ^ (d - 1) * x ≤ 1 / (2 : ℝ) ^ e := by
      rw [le_div_iff₀ (by positivity)]; linarith
    dsimp [x_e]; rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  have hx_lt : x < x_e (e + 1) := by
    have hlog_lt : Real.logb 2 (1 / (1 - (2 : ℝ) ^ (d - 1) * x)) < ((e + 1 : ℕ) : ℝ) := by
      push_cast; simpa [e] using Nat.lt_floor_add_one (Real.logb 2 (1 / (1 - (2 : ℝ) ^ (d - 1) * x)))
    have hpow : 1 / (1 - (2 : ℝ) ^ (d - 1) * x) < (2 : ℝ) ^ (e + 1) := by
      have := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).1 hlog_lt
      rwa [Real.rpow_natCast] at this
    have hmul := (div_lt_iff₀ h1sub_pos).1 hpow
    have h1 : 1 / (2 : ℝ) ^ (e + 1) < 1 - (2 : ℝ) ^ (d - 1) * x := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    dsimp [x_e]; rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
  -- Normalize by 2^((d - 2 + 2e) * m) using EnumerativeFactors
  let E := d - 2 + 2 * e
  let type1 (m μ : ℕ) : ℝ :=
    if μ = 1 then (2 : ℝ) ^ d * gaussianTwo m d
    else (2 : ℝ) ^ (d - 2) * gaussianTwo m (d - 2) * quadraticLowWeightEnumerator (m - (d - 2)) μ
  let type2 (m μ : ℕ) : ℝ :=
    if 2 ≤ μ ∧ μ ≤ d then
      (2 : ℝ) ^ (d - μ) * gaussianTwo m (d - μ) * ((2 : ℝ) ^ μ * gaussianTwo (m - (d - μ)) μ) ^ 2
    else 0
  -- Each type1(m, μ) / 2^((d-2+2μ)*m) converges to a positive constant c1(μ)
  have ht1_lim (μ : ℕ) (hμ : 1 ≤ μ) :
      ∃ c > 0, Tendsto (fun m => type1 m μ / (2 : ℝ) ^ ((d - 2 + 2 * μ) * m)) atTop (𝓝 c) := by
    by_cases h1 : μ = 1
    · subst h1
      have hdeq : d - 2 + 2 * 1 = d := by omega
      refine ⟨(2 : ℝ) ^ d * ∏ i ∈ range d, 1 / ((2 : ℝ) ^ i * ((2 : ℝ) ^ (i + 1) - 1)),
        mul_pos (by positivity) (gaussianTwo_const_pos d), ?_⟩
      have h := (gaussianTwo_normalized_tendsto d).const_mul ((2 : ℝ) ^ d)
      refine h.congr' (Eventually.of_forall fun m => ?_)
      simp [type1, hdeq, mul_div_assoc]
    · have hmul_lim := ((gaussianTwo_normalized_tendsto (d - 2)).const_mul ((2 : ℝ) ^ (d - 2))).mul
        (quadraticLowWeight_shifted_tendsto μ (d - 2))
      let c1 : ℝ := ((2 : ℝ) ^ (d - 2) *
          ∏ i ∈ range (d - 2), 1 / ((2 : ℝ) ^ i * ((2 : ℝ) ^ (i + 1) - 1))) *
        ((1 / (2 : ℝ) ^ (2 * μ * (d - 2))) * ((2 : ℝ) ^ (μ * (μ + 1)) *
          ∏ i ∈ range μ, (1 / ((2 : ℝ) ^ (2 * i) * ((4 : ℝ) ^ (i + 1) - 1))) * (1 / (2 : ℝ) ^ (2 * i + 1))))
      refine ⟨c1, mul_pos (mul_pos (by positivity) (gaussianTwo_const_pos (d - 2)))
        (mul_pos (by positivity) (quadraticLowWeight_const_pos μ)), ?_⟩
      refine hmul_lim.congr' (Eventually.of_forall fun m => ?_)
      simp only [type1, if_neg h1]
      have hexp : (d - 2 + 2 * μ) * m = (d - 2) * m + 2 * μ * m := by ring
      rw [hexp, pow_add]
      field_simp
  have hgauss_nn (k : ℕ) : ∀ m ≥ k, 0 ≤ gaussianTwo m k := by
    intro m hm
    unfold gaussianTwo
    refine Finset.prod_nonneg fun i hi => div_nonneg ?_ ?_
    · have hi' : i < k := Finset.mem_range.1 hi
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - i) := one_le_pow₀ (by norm_num)
      linarith
    · have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos i)
      linarith
  have hquad_nn (k : ℕ) : ∀ m ≥ 2 * k, 0 ≤ quadraticLowWeightEnumerator m k := by
    intro m hm
    unfold quadraticLowWeightEnumerator
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i hi => div_nonneg (mul_nonneg ?_ ?_) ?_)
    · have : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 2 * i) := one_le_pow₀ (by norm_num)
      linarith
    · have : (1 : ℝ) ≤ (2 : ℝ) ^ (m - (2 * i + 1)) := one_le_pow₀ (by norm_num)
      linarith
    · have h1 : (4 : ℝ) ≤ (4 : ℝ) ^ (i + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos i)
      linarith
  -- Each type1(m, μ) / 2^(E * m) is eventually bounded
  have ht1_bdd (μ : ℕ) (hμ : μ ∈ Finset.Icc 1 e) :
      ∃ C > 0, ∀ᶠ m in atTop, type1 m μ / (2 : ℝ) ^ (E * m) ≤ C := by
    obtain ⟨c, hc, hlim⟩ := ht1_lim μ (Finset.mem_Icc.1 hμ).1
    refine ⟨c + 1, by linarith, ?_⟩
    filter_upwards [hlim.eventually (eventually_lt_nhds (lt_add_one c)),
      eventually_ge_atTop (d + 2 * μ)] with m hm hmb
    have hnn : 0 ≤ type1 m μ := by
      unfold type1
      split_ifs
      · exact mul_nonneg (by positivity) (hgauss_nn d m (by omega))
      · exact mul_nonneg (mul_nonneg (by positivity) (hgauss_nn (d - 2) m (by omega)))
          (hquad_nn μ (m - (d - 2)) (by omega))
    have hEge : d - 2 + 2 * μ ≤ E := by
      have hμe : μ ≤ e := (Finset.mem_Icc.1 hμ).2
      dsimp [E]; omega
    calc type1 m μ / (2 : ℝ) ^ (E * m)
        ≤ type1 m μ / (2 : ℝ) ^ ((d - 2 + 2 * μ) * m) :=
          div_le_div_of_nonneg_left hnn (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right m hEge))
      _ ≤ c + 1 := hm.le
  -- Each type2(m, μ) / 2^(E * m) is eventually bounded (since d + μ ≤ d - 2 + 2μ ≤ E for 2 ≤ μ ≤ e)
  have ht2_bdd (μ : ℕ) (hμ : μ ∈ Finset.Icc 1 e) :
      ∃ C > 0, ∀ᶠ m in atTop, type2 m μ / (2 : ℝ) ^ (E * m) ≤ C := by
    by_cases hcond : 2 ≤ μ ∧ μ ≤ d
    · have hlim := ((gaussianTwo_normalized_tendsto (d - μ)).const_mul ((2 : ℝ) ^ (d - μ))).mul
        (((gaussianTwo_shifted_tendsto μ (d - μ)).const_mul ((2 : ℝ) ^ μ)).pow 2)
      let L : ℝ := ((2 : ℝ) ^ (d - μ) *
          ∏ i ∈ range (d - μ), 1 / ((2 : ℝ) ^ i * ((2 : ℝ) ^ (i + 1) - 1))) *
        ((2 : ℝ) ^ μ * ((1 / (2 : ℝ) ^ (μ * (d - μ))) *
          ∏ i ∈ range μ, 1 / ((2 : ℝ) ^ i * ((2 : ℝ) ^ (i + 1) - 1)))) ^ 2
      have hL : Tendsto _ atTop (𝓝 L) := hlim
      refine ⟨|L| + 1, by positivity, ?_⟩
      filter_upwards [hL.eventually (Metric.ball_mem_nhds L zero_lt_one),
        eventually_ge_atTop (d + μ)] with m hm hmb
      rw [Real.dist_eq] at hm
      have hval : type2 m μ / (2 : ℝ) ^ ((d + μ) * m) =
          ((2 : ℝ) ^ (d - μ) * (gaussianTwo m (d - μ) / (2 : ℝ) ^ ((d - μ) * m))) *
          ((2 : ℝ) ^ μ * (gaussianTwo (m - (d - μ)) μ / (2 : ℝ) ^ (μ * m))) ^ 2 := by
        simp only [type2, if_pos hcond]
        have hexp : (d + μ) * m = (d - μ) * m + (μ * m + μ * m) := by
          rw [← add_mul, ← add_mul]; congr 1; omega
        rw [hexp, pow_add, pow_add]
        field_simp
      have hnn : 0 ≤ type2 m μ := by
        simp only [type2, if_pos hcond]
        exact mul_nonneg (mul_nonneg (by positivity) (hgauss_nn (d - μ) m (by omega))) (sq_nonneg _)
      have hEge : d + μ ≤ E := by
        have hμe : μ ≤ e := (Finset.mem_Icc.1 hμ).2
        dsimp [E]; omega
      have hdiv_le : type2 m μ / (2 : ℝ) ^ (E * m) ≤ type2 m μ / (2 : ℝ) ^ ((d + μ) * m) :=
        div_le_div_of_nonneg_left hnn (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right m hEge))
      linarith [le_abs_self L, (abs_lt.1 hm).2, hval]
    · refine ⟨1, zero_lt_one, Eventually.of_forall fun m => ?_⟩
      simp [type2, hcond]
  -- Combine lower bound from type1(m, e) and upper bound from 1 + ∑ (type1 + type2)
  obtain ⟨cLo, hcLo_pos, ht1e_lim⟩ := ht1_lim e he1
  have hsum_bdd : ∃ C > 0, ∀ᶠ m in atTop,
      (1 + ∑ μ ∈ Finset.Icc 1 e, (type1 m μ + type2 m μ)) / (2 : ℝ) ^ (E * m) ≤ C := by
    have hall : ∀ μ ∈ Finset.Icc 1 e, ∃ C > 0, ∀ᶠ m in atTop,
        (type1 m μ + type2 m μ) / (2 : ℝ) ^ (E * m) ≤ C := fun μ hμ => by
      obtain ⟨C1, hC1, hf1⟩ := ht1_bdd μ hμ
      obtain ⟨C2, hC2, hf2⟩ := ht2_bdd μ hμ
      refine ⟨C1 + C2, by linarith, ?_⟩
      filter_upwards [hf1, hf2] with m hm1 hm2
      rw [add_div]; linarith
    choose Cfun hCpos hCev using hall
    refine ⟨1 + ∑ μ ∈ (Finset.Icc 1 e).attach, Cfun μ.val μ.property, by
      have hnn : 0 ≤ ∑ μ ∈ (Finset.Icc 1 e).attach, Cfun μ.val μ.property :=
        Finset.sum_nonneg fun μ _ => (hCpos μ.val μ.property).le
      linarith, ?_⟩
    have hfin : ∀ᶠ m in atTop, ∀ μ ∈ (Finset.Icc 1 e).attach,
        (type1 m μ.val + type2 m μ.val) / (2 : ℝ) ^ (E * m) ≤ Cfun μ.val μ.property :=
      (Filter.eventually_all_finset _).2 fun μ _ => hCev μ.val μ.property
    filter_upwards [hfin] with m hm
    rw [add_div, Finset.sum_div]
    have h1 : (1 : ℝ) / (2 : ℝ) ^ (E * m) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    have h2 : ∑ μ ∈ Finset.Icc 1 e, (type1 m μ + type2 m μ) / (2 : ℝ) ^ (E * m) ≤
        ∑ μ ∈ (Finset.Icc 1 e).attach, Cfun μ.val μ.property := by
      rw [← Finset.sum_attach (Finset.Icc 1 e)]
      exact Finset.sum_le_sum fun μ hμ => hm μ hμ
    linarith
  obtain ⟨cHi, hcHi_pos, hhi_ev⟩ := hsum_bdd
  have hbounds : ∀ᶠ m in atTop,
      (cLo / 2) * (2 : ℝ) ^ (E * m) ≤ (rmExactRelWeightCount m d (x_e e) : ℝ) ∧
      (rmExactRelWeightCount m d (x_e e) : ℝ) ≤ (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) ∧
      (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ cHi * (2 : ℝ) ^ (E * m) := by
    filter_upwards [hKT d e hd he1, ht1e_lim.eventually (eventually_gt_nhds (half_lt_self hcLo_pos)), hhi_ev]
      with m hmKT hmLo hmHi
    have h1 : (cLo / 2) * (2 : ℝ) ^ (E * m) ≤ type1 m e := by
      have := (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (E * m))).1 hmLo
      exact this.le
    have h2 := hmKT.2 x hx_ge hx_lt
    have h3 : 1 + ∑ μ ∈ Finset.Icc 1 e, (type1 m μ + type2 m μ) ≤ cHi * (2 : ℝ) ^ (E * m) :=
      (div_le_iff₀ (by positivity)).1 hmHi
    exact ⟨h1.trans hmKT.1, h2.1, h2.2.trans h3⟩
  have hlog_sandwich (F : ℕ → ℝ)
      (hF : ∀ᶠ m in atTop, (cLo / 2) * (2 : ℝ) ^ (E * m) ≤ F m ∧ F m ≤ cHi * (2 : ℝ) ^ (E * m)) :
      (fun m : ℕ => Real.logb 2 (F m) - (E : ℝ) * (m : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    refine isBigO_iff.2 ⟨max |Real.logb 2 (cLo / 2)| |Real.logb 2 cHi|, ?_⟩
    filter_upwards [hF] with m ⟨hlo, hhi⟩
    have hposL : 0 < (cLo / 2) * (2 : ℝ) ^ (E * m) := mul_pos (half_pos hcLo_pos) (by positivity)
    have hposF : 0 < F m := lt_of_lt_of_le hposL hlo
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hposL hlo
    have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hposF hhi
    rw [Real.logb_mul (half_pos hcLo_pos).ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hl
    rw [Real.logb_mul hcHi_pos.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hu
    push_cast at hl hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_le]
    have hA := le_max_left |Real.logb 2 (cLo / 2)| |Real.logb 2 cHi|
    have hB := le_max_right |Real.logb 2 (cLo / 2)| |Real.logb 2 cHi|
    exact ⟨by linarith [neg_abs_le (Real.logb 2 (cLo / 2))],
           by linarith [le_abs_self (Real.logb 2 cHi)]⟩
  exact ⟨he1,
    hlog_sandwich (fun m => (rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊ : ℝ))
      (hbounds.mono fun _ h => ⟨h.1.trans h.2.1, h.2.2⟩),
    hlog_sandwich (fun m => (rmExactRelWeightCount m d (x_e e) : ℝ))
      (hbounds.mono fun _ h => ⟨h.1, h.2.1.trans h.2.2⟩)⟩

open Lean in
run_cmd do
  for name in #[``reedMuller_min_relWeight, ``directional_deriv_weight_le,
      ``template_cost_le_of_relWeight_lt, ``template_linear_in_z_of_relWeight_lt,
      ``template_eq_affineZ_of_linear_in_z, ``affineZ_relWeight_ge,
      ``exists_klp_template, ``fixed_degree_cumulative_medium,
      ``fixed_degree_cumulative_plateau_and_endpoint, ``fixed_degree_cumulative_low] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
