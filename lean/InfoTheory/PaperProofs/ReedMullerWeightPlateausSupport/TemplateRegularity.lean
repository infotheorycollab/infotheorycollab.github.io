import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.AtomWeights
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.CarryIsolation
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.DigitDependence
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.TemplateCoefficients
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.TemplateLower
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.TemplateUpper
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerBiasSet
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalEnumerator

/-! Weighted Boolean templates, the cited nonclassical regularity interface,
and the exact leading-order template characterization (Theorem 3). -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (reedMullerCode_mono)
open CssStabilizerGvBarriers ReedMullerGeneralDmc
open Asymptotics Filter Finset Set Function
open scoped BigOperators Classical

/-- A finite cost-`j` degree-`d` weighted Boolean template `H(y, z)` with
`ny` cost-1 variables and `nz` cost-`j` variables. -/
structure WeightedTemplate (d j : ℕ) where
  ny : ℕ
  nz : ℕ
  monomials : Finset (Finset (Fin (ny + nz)))
  deg_le : weightedDegreeAtMost (templateCost ny nz j) monomials d

/-- The Boolean evaluation function `H(y, z)` of a weighted template. -/
noncomputable def WeightedTemplate.eval {d j : ℕ} (H : WeightedTemplate d j)
    (y : BitVector H.ny) (z : BitVector H.nz) : ZMod 2 :=
  templateEval H.monomials y z

/-- The signed bias of a weighted template. -/
noncomputable def WeightedTemplate.bias {d j : ℕ} (H : WeightedTemplate d j) : ℝ :=
  booleanBias (fun p : BitVector H.ny × BitVector H.nz => H.eval p.1 p.2)

/-- The relative Hamming weight of a weighted template. -/
noncomputable def WeightedTemplate.relWeight {d j : ℕ} (H : WeightedTemplate d j) : ℝ :=
  (1 - H.bias) / 2

/-- The effective codimension `E(H) = nz - dim K(H)` of a weighted template. -/
noncomputable def WeightedTemplate.effectiveCodim {d j : ℕ} (H : WeightedTemplate d j) : ℕ :=
  H.nz - Module.finrank (ZMod 2) (templateStabilizer H.eval)

/-- Total number of template variables `ny + nz`. -/
def WeightedTemplate.totalVars {d j : ℕ} (H : WeightedTemplate d j) : ℕ :=
  H.ny + H.nz

/-- Exact relative-weight shell count `A_{xN}(d, m)` in `RM(d, m)`. -/
noncomputable def rmExactRelWeightCount (m d : ℕ) (x : ℝ) : ℕ :=
  Nat.card {c : reedMullerCode m d // (rmWordWeight c.val : ℝ) / (2 : ℝ) ^ m = x}

/-- Target count `A_I(d, m)` for either cumulative (`Icc 0 x`) or exact (`{x}`) mode. -/
inductive TemplateTarget (x : ℝ) where
  | cumulative : TemplateTarget x
  | exact : TemplateTarget x

/-- The target weight interval `I ⊆ [0, 1]`. -/
def TemplateTarget.interval {x : ℝ} : TemplateTarget x → Set ℝ
  | .cumulative => Icc 0 x
  | .exact => {x}

/-- The codeword count `A_I(d, m)` corresponding to a target mode. -/
noncomputable def TemplateTarget.count {x : ℝ} (t : TemplateTarget x) (m d : ℕ) : ℕ :=
  match t with
  | .cumulative => rmLowWeightCount m d ⌊x * (2 : ℝ) ^ m⌋₊
  | .exact => rmExactRelWeightCount m d x

/-- Evaluation of an integer sum of squarefree monomials on a binary point. -/
def intMonomialSum {m : ℕ} (S : Finset (Finset (Fin m))) (x : BitVector m) : ℤ :=
  ∑ T ∈ S, ∏ a ∈ T, if x a = 1 then (1 : ℤ) else 0

theorem intMonomialSum_cast_zmod2 {m : ℕ} (S : Finset (Finset (Fin m))) (x : BitVector m) :
    ((intMonomialSum S x : ℤ) : ZMod 2) = xorMonomialSum S x := by
  unfold intMonomialSum xorMonomialSum
  push_cast
  refine Finset.sum_congr rfl fun T _ => ?_
  refine Finset.prod_congr rfl fun a _ => ?_
  have h : x a = 0 ∨ x a = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x a)
  rcases h with ha | ha <;> simp [ha]

theorem xorMonomialSum_mem_reedMuller {m d : ℕ} {S : Finset (Finset (Fin m))}
    (hS : ∀ T ∈ S, T.card ≤ d) : xorMonomialSum S ∈ reedMullerCode m d := by
  have he : xorMonomialSum S = ∑ T ∈ S, rmMonomial m T := by
    funext x
    simp [xorMonomialSum, rmMonomial, Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun T hT => Submodule.subset_span ⟨T, hS T hT, rfl⟩

/-- Nonclassical polynomial regularity, atom equidistribution, and degree preservation
(Bhattacharyya et al. 2013, Thm. 4.1; Bhowmick–Lovett 2018, Lemmas 2.9–2.11),
stated directly on the binary digits of the normal form (Eq. 9) of a factor. -/
def NonclassicalRegularity : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (τ : ℕ → ℝ), (∀ C, 0 < τ C) →
    ∃ C₀ : ℕ, ∀ (m : ℕ), C₀ * d * (d + 1) ≤ m → ∀ (f : BitVector m → ZMod 2),
      f ∈ reedMullerCode m d →
      ∃ (C : ℕ) (_ : C ≤ C₀) (D k : Fin C → ℕ),
        (∀ i, 1 ≤ D i ∧ D i ≤ d) ∧
        (∀ i, k i < D i) ∧
        ∃ (B : ℕ) (idx : Fin B ≃ (i : Fin C) × Fin (k i + 1))
          (S : ∀ i : Fin C, Fin (k i + 1) → Finset (Finset (Fin m)))
          (F : Finset (Finset (Fin B))),
          (∀ i h, ∀ T ∈ S i h, 1 ≤ T.card ∧ T.card ≤ D i - h.val) ∧
          let digits : BitVector m → BitVector B := fun x q =>
            let ih := idx q
            let Sfn : ℕ → ℤ := fun h =>
              if hh : h < k ih.1 + 1 then intMonomialSum (S ih.1 ⟨h, hh⟩) x else 0
            (dyadicDigit (dyadicLift Sfn (k ih.1)) ih.2.val : ZMod 2)
          (∀ x, f x = xorMonomialSum F (digits x)) ∧
          (∀ b : BitVector B, |atomProbability digits b - 1 / Fintype.card (BitVector B)| ≤ τ C) ∧
          (∀ (blocks : Fin B → Finset (Fin m)),
            (∀ q, (blocks q).card = D (idx q).1 - (idx q).2.val) →
            Pairwise (Disjoint on blocks) →
            (fun x => xorMonomialSum F (fun q => ∏ a ∈ blocks q, x a)) ∈ reedMullerCode m d)

theorem relWeight_eq_uniformEventWeight {b : ℕ} (F : Finset (Finset (Fin b))) :
    (1 - booleanBias (xorMonomialSum F)) / 2 =
      uniformEventWeight (fun v : BitVector b => xorMonomialSum F v = 1) := by
  rw [booleanBias_eq_one_sub_fraction]
  have hU : uniformEventWeight (fun v : BitVector b => xorMonomialSum F v = 1) =
      ((Finset.univ.filter fun a : BitVector b => xorMonomialSum F a = 1).card : ℝ) /
        (Fintype.card (BitVector b) : ℝ) := by
    unfold uniformEventWeight
    congr 1
    trans (∑ a : BitVector b, if xorMonomialSum F a = 1 then (1 : ℝ) else 0)
    · exact Finset.sum_congr rfl fun a _ => by by_cases h : xorMonomialSum F a = 1 <;> simp [h]
    · rw [Finset.sum_boole]
  rw [hU]
  ring

theorem uniformEventWeight_mem_dyadicGrid {b : ℕ} (E : BitVector b → Prop) :
    uniformEventWeight E ∈ dyadicGrid b := by
  classical
  unfold uniformEventWeight dyadicGrid
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : Fintype.card (BitVector b) = 2 ^ b := by
    simp [BitVector, Fintype.card_fun, ZMod.card]
  rw [hcard]
  refine Finset.mem_image.2 ⟨(Finset.univ.filter E).card, ?_, by push_cast; rfl⟩
  rw [Finset.mem_range]
  have hle : (Finset.univ.filter E).card ≤ Fintype.card (BitVector b) :=
    Finset.card_filter_le _ _
  rw [hcard] at hle
  omega

theorem templateRelWeight_eq_word {d j : ℕ} (H : WeightedTemplate d j) :
    H.relWeight = (rmWordWeight (xorMonomialSum H.monomials) : ℝ) / (2 : ℝ) ^ (H.ny + H.nz) := by
  unfold WeightedTemplate.relWeight WeightedTemplate.bias WeightedTemplate.eval templateEval
  let e := Fin.appendEquiv (α := ZMod 2) H.ny H.nz
  have hbias : booleanBias (fun p : BitVector H.ny × BitVector H.nz =>
      xorMonomialSum H.monomials (Fin.append p.1 p.2)) =
      booleanBias (xorMonomialSum H.monomials) := by
    unfold booleanBias
    rw [← e.sum_comp (fun x => signChar (xorMonomialSum H.monomials x)), Fintype.card_congr e]
    rfl
  rw [hbias, bias_eq_one_sub_twice_weight]
  ring

theorem template_relWeight_nonneg {d j : ℕ} (H : WeightedTemplate d j) : 0 ≤ H.relWeight := by
  rw [templateRelWeight_eq_word]
  positivity

theorem template_relWeight_le_one {d j : ℕ} (H : WeightedTemplate d j) : H.relWeight ≤ 1 := by
  rw [templateRelWeight_eq_word]
  apply (div_le_one (by positivity)).2
  have h : rmWordWeight (xorMonomialSum H.monomials) ≤ 2 ^ (H.ny + H.nz) := by
    unfold rmWordWeight
    calc (Finset.univ.filter _).card ≤ Fintype.card (BitVector (H.ny + H.nz)) :=
          Finset.card_filter_le _ _
      _ = 2 ^ (H.ny + H.nz) := by simp [BitVector, Fintype.card_fun, ZMod.card]
  exact_mod_cast h

/-- A nonconstant `RM(d, n)` codeword yields a cost-1 template with positive effective codimension
and the same relative weight. -/
theorem exists_costOne_template_of_word {d n : ℕ} {f : BitVector n → ZMod 2}
    (hf : f ∈ reedMullerCode n d) (hnc : ∃ x y, f x ≠ f y) :
    ∃ H : WeightedTemplate d 1,
      H.relWeight = (rmWordWeight f : ℝ) / (2 : ℝ) ^ n ∧ 0 < H.effectiveCodim := by
  obtain ⟨F, hFdeg, hFeq⟩ := reedMuller_has_monomial_expansion hf
  let F' : Finset (Finset (Fin (0 + n))) :=
    F.map (Finset.mapEmbedding (finCongr (Nat.zero_add n).symm).toEmbedding).toEmbedding
  have hF'eq : ∀ x : BitVector (0 + n), xorMonomialSum F' x = f (x ∘ finCongr (Nat.zero_add n).symm) := by
    intro x
    rw [hFeq]
    unfold F' xorMonomialSum
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp [Finset.mapEmbedding_apply]
  have hF'cost : weightedDegreeAtMost (templateCost 0 n 1) F' d := by
    intro T hT
    obtain ⟨U, hU, rfl⟩ := Finset.mem_map.1 hT
    unfold monomialCost
    have h1 : ∀ i : Fin (0 + n), templateCost 0 n 1 i = 1 := by
      intro i
      unfold templateCost
      refine Fin.addCases (fun j => Fin.elim0 j) (fun _ => by simp only [Fin.addCases_right]) i
    simp_rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
    simpa [Finset.mapEmbedding_apply] using hFdeg U hU
  let H : WeightedTemplate d 1 := ⟨0, n, F', hF'cost⟩
  refine ⟨H, ?_, ?_⟩
  · rw [templateRelWeight_eq_word]
    have he : rmWordWeight (xorMonomialSum F') = rmWordWeight f := by
      unfold rmWordWeight
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      let e : BitVector (0 + n) ≃ BitVector n :=
        (finCongr (Nat.zero_add n)).arrowCongr (Equiv.refl (ZMod 2))
      refine Fintype.card_congr (e.subtypeEquiv ?_)
      intro x
      rw [hF'eq]
      rfl
    rw [he, Nat.zero_add]
  · unfold WeightedTemplate.effectiveCodim
    have hlt : Module.finrank (ZMod 2) (templateStabilizer H.eval) < n := by
      have hne : templateStabilizer H.eval ≠ ⊤ := by
        intro htop
        obtain ⟨x, y, hxy⟩ := hnc
        have hv : (y - x) ∈ templateStabilizer H.eval := by
          rw [htop]; trivial
        have heval := hv Fin.elim0 x
        have happ (z : BitVector n) : Fin.append Fin.elim0 z ∘ finCongr (Nat.zero_add n).symm = z := by
          funext i
          have hi : finCongr (Nat.zero_add n).symm i = Fin.natAdd 0 i := Fin.ext (by simp)
          simp only [Function.comp_apply, hi]
          exact Fin.append_right Fin.elim0 z i
        have h1 : H.eval Fin.elim0 (x + (y - x)) = f y := by
          unfold WeightedTemplate.eval templateEval
          rw [hF'eq, happ, add_sub_cancel]
        have h2 : H.eval Fin.elim0 x = f x := by
          unfold WeightedTemplate.eval templateEval
          rw [hF'eq, happ]
        rw [h1, h2] at heval
        exact hxy heval.symm
      have hlt' := Submodule.finrank_lt hne
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hlt'
    exact Nat.sub_pos_of_lt hlt

/-- Nonemptiness of the admissible template class `T_d(I)` for both cumulative and exact modes. -/
theorem exists_admissible_template {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2))
    (t : TemplateTarget x)
    (hvalid : match t with | .cumulative => (1 : ℝ) / (2 : ℝ) ^ d ≤ x | .exact => reedMullerAttainable d x) :
    ∃ (j : ℕ) (_ : 1 ≤ j ∧ j ≤ d) (H : WeightedTemplate d j),
      H.relWeight ∈ t.interval ∧ 0 < H.effectiveCodim := by
  cases t with
  | cumulative =>
    let f : BitVector d → ZMod 2 := rmMonomial d Finset.univ
    have hf : f ∈ reedMullerCode d d := Submodule.subset_span ⟨Finset.univ, by simp, rfl⟩
    have hw : rmWordWeight f = 1 := by
      unfold rmWordWeight f rmMonomial
      have hfilt : (Finset.univ.filter fun v : BitVector d => (∏ i : Fin d, v i) = 1) = {fun _ => 1} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hv
          funext i
          by_contra hi
          have h0 : v i = 0 := ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (v i)).resolve_right hi
          have hprod := Finset.prod_eq_zero (Finset.mem_univ i) h0
          rw [hprod] at hv
          exact zero_ne_one hv
        · rintro rfl; simp
      rw [hfilt, Finset.card_singleton]
    have hnc : ∃ u v : BitVector d, f u ≠ f v := by
      refine ⟨fun _ => 1, fun _ => 0, ?_⟩
      simp only [f, rmMonomial, Finset.prod_const_one]
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) rfl]
      exact one_ne_zero
    obtain ⟨H, hHw, hHe⟩ := exists_costOne_template_of_word hf hnc
    refine ⟨1, ⟨le_rfl, hd⟩, H, ?_, hHe⟩
    rw [hHw, hw, Nat.cast_one]
    exact ⟨by positivity, hvalid⟩
  | exact =>
    obtain ⟨n, f, hf, hfw⟩ := hvalid
    have hnc : ∃ u v : BitVector n, f u ≠ f v := by
      by_contra! hconst
      have h0 : (rmWordWeight f : ℝ) / (2 : ℝ) ^ n = 0 ∨ (rmWordWeight f : ℝ) / (2 : ℝ) ^ n = 1 := by
        cases n with
        | zero =>
          by_cases h1 : f Fin.elim0 = 1
          · right
            have hw : rmWordWeight f = 1 := by
              unfold rmWordWeight
              have : (Finset.univ.filter fun v : BitVector 0 => f v = 1) = Finset.univ := by
                ext v; simp [Subsingleton.elim v Fin.elim0, h1]
              rw [this]; simp [BitVector]
            simp [hw]
          · left
            have hw : rmWordWeight f = 0 := by
              unfold rmWordWeight
              have : (Finset.univ.filter fun v : BitVector 0 => f v = 1) = ∅ := by
                ext v; simp [Subsingleton.elim v Fin.elim0, h1]
              rw [this]; simp
            simp [hw]
        | succ n' =>
          have hall : ∀ u, f u = f 0 := fun u => hconst u 0
          by_cases h1 : f 0 = 1
          · right
            have hw : rmWordWeight f = 2 ^ (n' + 1) := by
              unfold rmWordWeight
              have : (Finset.univ.filter fun v : BitVector (n' + 1) => f v = 1) = Finset.univ := by
                ext v; simp [hall v, h1]
              rw [this]; simp [BitVector, ZMod.card]
            rw [hw, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
          · left
            have hw : rmWordWeight f = 0 := by
              unfold rmWordWeight
              have : (Finset.univ.filter fun v : BitVector (n' + 1) => f v = 1) = ∅ := by
                ext v; simp [hall v, h1]
              rw [this]; simp
            simp [hw]
      rw [hfw] at h0
      rcases h0 with h0 | h1 <;> linarith [hx.1, hx.2]
    obtain ⟨H, hHw, hHe⟩ := exists_costOne_template_of_word hf hnc
    exact ⟨1, ⟨le_rfl, hd⟩, H, by rw [TemplateTarget.interval, Set.mem_singleton_iff, hHw, hfw], hHe⟩

/-- Dropping unused coordinates from a polynomial preserves its relative weight. -/
private theorem drop_unused_relWeight {b b' : ℕ} (emb : Fin b' ↪ Fin b)
    (F : Finset (Finset (Fin b))) (F' : Finset (Finset (Fin b')))
    (hmap : ∀ x : BitVector b, xorMonomialSum F x = xorMonomialSum F' (x ∘ emb)) :
    (1 - booleanBias (xorMonomialSum F)) / 2 = (1 - booleanBias (xorMonomialSum F')) / 2 := by
  classical
  let proj : BitVector b → BitVector b' := fun x => x ∘ emb
  have hfib (v : BitVector b') : (Finset.univ.filter fun x : BitVector b => proj x = v).card = 2 ^ (b - b') := by
    let rest := {i : Fin b // i ∉ Set.range emb}
    let e : {x : BitVector b // proj x = v} ≃ (rest → ZMod 2) :=
      { toFun := fun x i => x.val i.val
        invFun := fun g =>
          ⟨fun i => if h : i ∈ Set.range emb then v (Classical.choose h) else g ⟨i, h⟩, by
            funext j
            have hj : emb j ∈ Set.range emb := ⟨j, rfl⟩
            simp only [proj, Function.comp_apply, dif_pos hj]
            congr 1
            exact emb.injective (Classical.choose_spec hj)⟩
        left_inv := fun x => by
          apply Subtype.ext; funext i
          by_cases h : i ∈ Set.range emb
          · simp only [dif_pos h]
            have h1 : v (Classical.choose h) = x.val (emb (Classical.choose h)) :=
              congrFun x.property.symm (Classical.choose h)
            rw [h1, Classical.choose_spec h]
          · simp [h]
        right_inv := fun g => by
          funext ⟨i, hi⟩
          simp [hi] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card]
    have hrest : Fintype.card rest = b - b' := by
      have h1 := Fintype.card_subtype_compl (fun i : Fin b => i ∈ Set.range emb)
      have h2 : Fintype.card {i : Fin b // i ∈ Set.range emb} = b' := by
        rw [Fintype.card_congr (Equiv.ofInjective emb emb.injective).symm, Fintype.card_fin]
      rw [Fintype.card_fin] at h1
      dsimp only [rest]
      omega
    rw [hrest]
  have hbias : booleanBias (xorMonomialSum F) = booleanBias (xorMonomialSum F') := by
    unfold booleanBias
    have hsum : (∑ x : BitVector b, signChar (xorMonomialSum F x)) =
        (2 : ℝ) ^ (b - b') * ∑ v : BitVector b', signChar (xorMonomialSum F' v) := by
      rw [← Fintype.sum_fiberwise proj]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hconst (x : {x : BitVector b // proj x = v}) :
          signChar (xorMonomialSum F x.val) = signChar (xorMonomialSum F' v) := by
        rw [hmap x.val]
        change signChar (xorMonomialSum F' (proj x.val)) = _
        rw [x.property]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Fintype.card_subtype, hfib v]
      push_cast; ring
    rw [hsum]
    have hcb : (Fintype.card (BitVector b) : ℝ) = (2 : ℝ) ^ b := by
      simp [BitVector, Fintype.card_fun, ZMod.card]
    have hcb' : (Fintype.card (BitVector b') : ℝ) = (2 : ℝ) ^ b' := by
      simp [BitVector, Fintype.card_fun, ZMod.card]
    have hle : b' ≤ b := by
      have := Fintype.card_le_of_injective emb emb.injective
      simpa using this
    rw [hcb, hcb', show (2 : ℝ) ^ b = (2 : ℝ) ^ (b - b') * (2 : ℝ) ^ b' by
      rw [← pow_add, Nat.sub_add_cancel hle]]
    field_simp
  rw [hbias]

/-- Every template of cost `s` gives the lower bound `E(H) * ∑_{i ≤ s} choose(m - (ny+nz), i) ≤ log₂ A_I(d, m)`. -/
theorem template_target_lower_bound {d s : ℕ} (hs : 1 ≤ s) {x : ℝ} (t : TemplateTarget x)
    (H : WeightedTemplate d s) (hH : H.relWeight ∈ t.interval) :
    ∀ᶠ m in atTop,
      (H.effectiveCodim : ℝ) * (∑ i ∈ range (s + 1), (((m - H.totalVars).choose i) : ℝ)) ≤
        Real.logb 2 (t.count m d : ℝ) := by
  filter_upwards [eventually_ge_atTop H.totalVars] with m hm
  let u := m - H.totalVars
  have hmu : m = H.ny + (H.nz + u) := by dsimp [u, WeightedTemplate.totalVars] at hm ⊢; omega
  have hlower := template_bias_level_lower H.monomials H.deg_le hs (u := u)
  have hcard_le : Nat.card {c : reedMullerCode (H.ny + (H.nz + u)) d //
      booleanBias c.val = H.bias} ≤ t.count m d := by
    rw [hmu]
    cases t with
    | cumulative =>
      unfold TemplateTarget.count rmLowWeightCount
      let inc : {c : reedMullerCode (H.ny + (H.nz + u)) d // booleanBias c.val = H.bias} →
          {c : reedMullerCode (H.ny + (H.nz + u)) d // rmWordWeight c.val ≤ ⌊x * (2 : ℝ) ^ (H.ny + (H.nz + u))⌋₊} :=
        fun c => ⟨c.val, by
          have hw : (rmWordWeight c.val.val : ℝ) / (2 : ℝ) ^ (H.ny + (H.nz + u)) = H.relWeight := by
            have hb := c.property
            rw [bias_eq_one_sub_twice_weight] at hb
            unfold WeightedTemplate.relWeight
            linarith
          have hle : (rmWordWeight c.val.val : ℝ) ≤ x * (2 : ℝ) ^ (H.ny + (H.nz + u)) := by
            have h1 : H.relWeight ≤ x := hH.2
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ (H.ny + (H.nz + u)))
            rw [← hw] at h2
            rwa [div_mul_cancel₀ _ (by positivity)] at h2
          exact Nat.le_floor hle⟩
      exact Nat.card_le_card_of_injective inc (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
    | exact =>
      unfold TemplateTarget.count rmExactRelWeightCount
      let inc : {c : reedMullerCode (H.ny + (H.nz + u)) d // booleanBias c.val = H.bias} →
          {c : reedMullerCode (H.ny + (H.nz + u)) d // (rmWordWeight c.val : ℝ) / (2 : ℝ) ^ (H.ny + (H.nz + u)) = x} :=
        fun c => ⟨c.val, by
          have hb := c.property
          rw [bias_eq_one_sub_twice_weight] at hb
          have hrel : H.relWeight = x := hH
          unfold WeightedTemplate.relWeight at hrel
          linarith⟩
      exact Nat.card_le_card_of_injective inc (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  have hpow_le : (2 : ℝ) ^ (H.effectiveCodim * ∑ i ∈ range (s + 1), u.choose i) ≤ (t.count m d : ℝ) := by
    exact_mod_cast hlower.trans hcard_le
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow_le
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  push_cast at hlog
  exact hlog

/-- Helper: constructing pairwise disjoint blocks of given sizes in `Fin m`. -/
private theorem exists_disjoint_blocks {B m : ℕ} (cost : Fin B → ℕ)
    (hsum : ∑ q : Fin B, cost q ≤ m) :
    ∃ blocks : Fin B → Finset (Fin m),
      (∀ q, (blocks q).card = cost q) ∧ Pairwise (Disjoint on blocks) := by
  let start (q : Fin B) : ℕ := ∑ r ∈ Finset.univ.filter (· < q), cost r
  have hle (q : Fin B) : start q + cost q ≤ m := by
    have hdis : Disjoint (Finset.univ.filter (· < q)) {q} := by
      simp [Finset.disjoint_singleton_right]
    have hsub : Finset.univ.filter (· < q) ∪ {q} ⊆ Finset.univ := Finset.subset_univ _
    calc start q + cost q
        = ∑ r ∈ Finset.univ.filter (· < q) ∪ {q}, cost r := by
          rw [Finset.sum_union hdis, Finset.sum_singleton]
      _ ≤ ∑ r : Fin B, cost r := Finset.sum_le_sum_of_subset hsub
      _ ≤ m := hsum
  let blocks (q : Fin B) : Finset (Fin m) :=
    (Finset.range (cost q)).attach.image fun i => ⟨start q + i.val, by
      have hi := Finset.mem_range.1 i.property; have := hle q; omega⟩
  refine ⟨blocks, ?_, ?_⟩
  · intro q
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      apply Subtype.ext
      have := congrArg Fin.val hab
      dsimp at this
      omega
  · intro q₁ q₂ hne
    change Disjoint (blocks q₁) (blocks q₂)
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.1 ha₁
    obtain ⟨i₂, _, heq⟩ := Finset.mem_image.1 ha₂
    have hval := congrArg Fin.val heq
    dsimp at hval
    have hi₁ := Finset.mem_range.1 i₁.property
    have hi₂ := Finset.mem_range.1 i₂.property
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep : start q₁ + cost q₁ ≤ start q₂ := by
        have hdis : Disjoint (Finset.univ.filter (· < q₁)) {q₁} := by
          simp [Finset.disjoint_singleton_right]
        have hsub : Finset.univ.filter (· < q₁) ∪ {q₁} ⊆ Finset.univ.filter (· < q₂) := by
          intro r hr
          rcases Finset.mem_union.1 hr with hr | hr
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2.trans hlt⟩
          · rw [Finset.mem_singleton.1 hr]
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
        calc start q₁ + cost q₁
            = ∑ r ∈ Finset.univ.filter (· < q₁) ∪ {q₁}, cost r := by
              rw [Finset.sum_union hdis, Finset.sum_singleton]
          _ ≤ start q₂ := Finset.sum_le_sum_of_subset hsub
      omega
    · have hsep : start q₂ + cost q₂ ≤ start q₁ := by
        have hdis : Disjoint (Finset.univ.filter (· < q₂)) {q₂} := by
          simp [Finset.disjoint_singleton_right]
        have hsub : Finset.univ.filter (· < q₂) ∪ {q₂} ⊆ Finset.univ.filter (· < q₁) := by
          intro r hr
          rcases Finset.mem_union.1 hr with hr | hr
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2.trans hgt⟩
          · rw [Finset.mem_singleton.1 hr]
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩
        calc start q₂ + cost q₂
            = ∑ r ∈ Finset.univ.filter (· < q₂) ∪ {q₂}, cost r := by
              rw [Finset.sum_union hdis, Finset.sum_singleton]
          _ ≤ start q₁ := Finset.sum_le_sum_of_subset hsub
      omega

/-- Metadata record for a bounded-complexity nonclassical factor with `C ≤ C₀`.
The digit indexing `Fin B ≃ Σ i, Fin (k i + 1)` is canonically determined by `(C, k)`. -/
private structure FactorMetadata (d C₀ : ℕ) where
  C : Fin (C₀ + 1)
  D : Fin C.val → Fin (d + 1)
  k : Fin C.val → Fin (d + 1)
  F : Finset (Finset (Fin (Fintype.card ((i : Fin C.val) × Fin ((k i).val + 1)))))

private noncomputable instance factorMetadataFintype (d C₀ : ℕ) : Fintype (FactorMetadata d C₀) := by
  let e : FactorMetadata d C₀ ≃
      Σ C : Fin (C₀ + 1),
        (Fin C.val → Fin (d + 1)) ×
        Σ k : Fin C.val → Fin (d + 1),
          Finset (Finset (Fin (Fintype.card ((i : Fin C.val) × Fin ((k i).val + 1))))) :=
    { toFun := fun m => ⟨m.C, m.D, ⟨m.k, m.F⟩⟩
      invFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Number of subsets of `Fin m` of cardinality strictly less than `s`. -/
private theorem card_finset_card_lt (m s : ℕ) :
    Fintype.card {T : Finset (Fin m) // T.card < s} = ∑ j ∈ range s, m.choose j := by
  have h1 : Fintype.card {T : Finset (Fin m) // T.card < s} =
      (Finset.univ.filter fun T : Finset (Fin m) => T.card < s).card := Fintype.card_subtype _
  rw [h1]
  have hpart : Finset.univ.filter (fun T : Finset (Fin m) => T.card < s) =
      (range s).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin m))) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨T.card, h, rfl⟩, fun ⟨j, hj, heq⟩ => heq ▸ hj⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T ha hb
    rw [Finset.mem_powersetCard] at ha hb
    exact hab (ha.2.symm.trans hb.2)

/-- Step 3a helper: if `F` has weighted degree `≤ d` under `cost : Fin B → [1, d]` and
relative weight in `I`, then every active digit of `F` has cost `≤ sStar`. -/
private theorem active_digit_cost_le_sStar {d B sStar : ℕ} {I : Set ℝ}
    {cost : Fin B → ℕ} {F : Finset (Finset (Fin B))}
    (hcost_ge : ∀ q, 1 ≤ cost q) (hcost_le : ∀ q, cost q ≤ d)
    (hWdeg : weightedDegreeAtMost cost F d)
    (hFint : (1 - booleanBias (xorMonomialSum F)) / 2 ∈ I)
    (hsMax : ∀ j, 1 ≤ j → j ≤ d →
      (∃ H : WeightedTemplate d j, H.relWeight ∈ I ∧ 0 < H.effectiveCodim) → j ≤ sStar) :
    ∀ S_mon ∈ F, ∀ q ∈ S_mon, cost q ≤ sStar := by
  intro S_mon hS_mon q hq
  by_contra! hgt
  have hiso := isolated_digit_cost_le hcost_ge hWdeg q
  have hBpos : 1 ≤ B := Fin.pos q
  let eOther : Fin (B - 1) ≃ {r : Fin B // r ≠ q} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq])).symm
  let eReFun : Fin ((B - 1) + 1) → Fin B := Fin.addCases (fun i => (eOther i).val) (fun _ => q)
  have heReBij : Function.Bijective eReFun := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp; omega⟩
    intro a b
    refine Fin.addCases (fun ia => ?_) (fun ia => ?_) a
    · refine Fin.addCases (fun ib => ?_) (fun ib => ?_) b
      · intro hab
        simp only [eReFun, Fin.addCases_left] at hab
        rw [eOther.injective (Subtype.ext hab)]
      · intro hab
        simp only [eReFun, Fin.addCases_left, Fin.addCases_right] at hab
        exact absurd hab (eOther ia).property
    · refine Fin.addCases (fun ib => ?_) (fun ib => ?_) b
      · intro hab
        simp only [eReFun, Fin.addCases_left, Fin.addCases_right] at hab
        exact absurd hab.symm (eOther ib).property
      · intro _
        fin_cases ia; fin_cases ib; rfl
  let eRe : Fin ((B - 1) + 1) ≃ Fin B := Equiv.ofBijective eReFun heReBij
  let F' : Finset (Finset (Fin ((B - 1) + 1))) :=
    F.map (Finset.mapEmbedding eRe.symm.toEmbedding).toEmbedding
  have hF'cost : weightedDegreeAtMost (templateCost (B - 1) 1 (cost q)) F' d := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := Finset.mem_map.1 hU
    unfold monomialCost
    rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.sum_map]
    have heq : ∑ r ∈ V, templateCost (B - 1) 1 (cost q) (eRe.symm r) =
        ∑ r ∈ V, if r = q then cost q else 1 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : r = q
      · subst hr
        have hq' : eRe.symm r = Fin.natAdd (B - 1) 0 := by
          apply eRe.injective; simp [eRe, eReFun]
        rw [hq', if_pos rfl]; simp [templateCost]
      · obtain ⟨i, hi⟩ := eOther.surjective ⟨r, hr⟩
        have hr' : eRe.symm r = Fin.castAdd 1 i := by
          apply eRe.injective
          have h1 : eRe (Fin.castAdd 1 i) = (eOther i).val := by simp [eRe, eReFun]
          rw [Equiv.apply_symm_apply, h1, hi]
        rw [hr', if_neg hr]; simp [templateCost]
    simp only [Equiv.coe_toEmbedding]
    rw [heq]; exact hiso V hV
  let Hq : WeightedTemplate d (cost q) := ⟨B - 1, 1, F', hF'cost⟩
  have heval1 (w : BitVector B) : xorMonomialSum F' (fun j => w (eRe j)) = xorMonomialSum F w := by
    unfold F' xorMonomialSum
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.prod_map]
    refine Finset.prod_congr rfl fun r _ => by simp
  have hHq_w : Hq.relWeight = (1 - booleanBias (xorMonomialSum F)) / 2 := by
    rw [templateRelWeight_eq_word]
    have h1 : (rmWordWeight (xorMonomialSum F') : ℝ) / (2 : ℝ) ^ ((B - 1) + 1) =
        (1 - booleanBias (xorMonomialSum F')) / 2 := by
      rw [bias_eq_one_sub_twice_weight]; ring
    rw [h1]
    have hbias : booleanBias (xorMonomialSum F') = booleanBias (xorMonomialSum F) := by
      unfold booleanBias
      let eV : BitVector B ≃ BitVector ((B - 1) + 1) := eRe.symm.arrowCongr (Equiv.refl (ZMod 2))
      rw [← eV.sum_comp (fun v => signChar (xorMonomialSum F' v)), Fintype.card_congr eV]
      congr 1; refine Finset.sum_congr rfl fun w _ => ?_
      congr 1; exact heval1 w
    rw [hbias]
  have hHq_e : 0 < Hq.effectiveCodim := by
    obtain ⟨v, hv⟩ := (active_digit_iff F q).1 ⟨S_mon, hS_mon, hq⟩
    have hns : (fun _ : Fin 1 => (1 : ZMod 2)) ∉ templateStabilizer Hq.eval := by
      intro hmem
      let y0 : BitVector (B - 1) := fun i => v (eRe (Fin.castAdd 1 i))
      let z0 : BitVector 1 := fun _ => v q
      have h0 := hmem y0 z0
      have hA : Hq.eval y0 z0 = xorMonomialSum F v := by
        unfold WeightedTemplate.eval templateEval
        have : Fin.append y0 z0 = fun j => v (eRe j) := by
          funext j
          refine Fin.addCases (fun i => by simp [y0]) (fun i => by
            fin_cases i; simp [z0, eRe, eReFun]) j
        rw [this, heval1]
      have hB : Hq.eval y0 (z0 + fun _ => 1) = xorMonomialSum F (Function.update v q (v q + 1)) := by
        unfold WeightedTemplate.eval templateEval
        have : Fin.append y0 (z0 + fun _ => 1) = fun j => Function.update v q (v q + 1) (eRe j) := by
          funext j
          refine Fin.addCases (fun i => by
            have hne : eRe (Fin.castAdd 1 i) ≠ q := by
              have h1 : eRe (Fin.castAdd 1 i) = (eOther i).val := by simp [eRe, eReFun]
              rw [h1]; exact (eOther i).property
            simp [y0, Function.update_of_ne hne]) (fun i => by
            fin_cases i
            have hq' : eRe (Fin.natAdd (B - 1) 0) = q := by simp [eRe, eReFun]
            simp [z0, hq']) j
        rw [this, heval1]
      rw [hA, hB] at h0
      have hvq : v q = 1 := by
        by_contra hne
        have hv0 : v q = 0 := ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (v q)).resolve_right hne
        have : Function.update v q 0 = v := by ext r; by_cases h : r = q <;> simp [h, hv0]
        exact hv (by rw [this])
      have h11 : v q + 1 = 0 := by rw [hvq]; decide
      rw [h11] at h0
      exact hv h0
    have hlt : Module.finrank (ZMod 2) (templateStabilizer Hq.eval) < 1 := by
      have hne : templateStabilizer Hq.eval ≠ ⊤ := fun htop => hns (by rw [htop]; trivial)
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_lt hne
    exact Nat.sub_pos_of_lt hlt
  have hle := hsMax (cost q) (hcost_ge q) (hcost_le q) ⟨Hq, hHq_w ▸ hFint, hHq_e⟩
  omega

/-- Step 3b helper: carry-isolation encoding bound on a single `FactorMetadata` fiber. -/
private theorem factor_fiber_encoding_bound {d C₀ m sStar eMaxSmall : ℕ} {I : Set ℝ}
    (md : FactorMetadata d C₀)
    (hD : ∀ i, 1 ≤ (md.D i).val ∧ (md.D i).val ≤ d)
    (hk : ∀ i, (md.k i).val < (md.D i).val)
    (hBle : Fintype.card ((i : Fin md.C.val) × Fin ((md.k i).val + 1)) ≤ d * C₀)
    (hWdeg : weightedDegreeAtMost
      (fun q => (md.D ((Fintype.equivFin _).symm q).1).val - ((Fintype.equivFin _).symm q).2.val)
      md.F d)
    (hNoHigh : ∀ S_mon ∈ md.F, ∀ q ∈ S_mon,
      (md.D ((Fintype.equivFin _).symm q).1).val - ((Fintype.equivFin _).symm q).2.val ≤ sStar)
    (hFint : (1 - booleanBias (xorMonomialSum md.F)) / 2 ∈ I)
    (heMaxLe : ∀ H : WeightedTemplate d sStar, H.totalVars ≤ d * C₀ → H.relWeight ∈ I →
      H.effectiveCodim ≤ eMaxSmall)
    {J : Type*} (word : J → BitVector m → ZMod 2) (hword : Function.Injective word)
    (getS : J → ∀ i : Fin md.C.val, Fin ((md.k i).val + 1) → Finset (Finset (Fin m)))
    (hSdeg : ∀ f i h, ∀ T ∈ getS f i h, 1 ≤ T.card ∧ T.card ≤ (md.D i).val - h.val)
    (heval : ∀ f (x : BitVector m), word f x = xorMonomialSum md.F (fun q =>
      let ih := (Fintype.equivFin ((i : Fin md.C.val) × Fin ((md.k i).val + 1))).symm q
      let Sfn : ℕ → ℤ := fun h =>
        if hh : h < (md.k ih.1).val + 1 then intMonomialSum (getS f ih.1 ⟨h, hh⟩) x else 0
      (dyadicDigit (dyadicLift Sfn (md.k ih.1).val) ih.2.val : ZMod 2))) :
    Nat.card J ≤
      2 ^ (d * C₀ * ∑ j ∈ range sStar, m.choose j) *
      2 ^ (eMaxSmall * ∑ j ∈ range (sStar + 1), m.choose j) := by
  let B := Fintype.card ((i : Fin md.C.val) × Fin ((md.k i).val + 1))
  let idx : Fin B ≃ (i : Fin md.C.val) × Fin ((md.k i).val + 1) :=
    (Fintype.equivFin ((i : Fin md.C.val) × Fin ((md.k i).val + 1))).symm
  let cost : Fin B → ℕ := fun q => (md.D (idx q).1).val - (idx q).2.val
  let Ysub := {q : Fin B // cost q < sStar}
  let Zsub := {q : Fin B // cost q = sStar}
  let ny := Fintype.card Ysub
  let nz := Fintype.card Zsub
  let eY : Fin ny ≃ Ysub := (Fintype.equivFin Ysub).symm
  let eZ : Fin nz ≃ Zsub := (Fintype.equivFin Zsub).symm
  let embFun : Fin (ny + nz) → Fin B := Fin.addCases (fun i => (eY i).val) (fun i => (eZ i).val)
  have hembInj : Function.Injective embFun := by
    intro a b
    refine Fin.addCases (fun ia => ?_) (fun ia => ?_) a
    · refine Fin.addCases (fun ib => ?_) (fun ib => ?_) b
      · intro hab; simp only [embFun, Fin.addCases_left] at hab
        rw [eY.injective (Subtype.ext hab)]
      · intro hab; simp only [embFun, Fin.addCases_left, Fin.addCases_right] at hab
        have h1 := (eY ia).property; have h2 := (eZ ib).property
        rw [hab] at h1; omega
    · refine Fin.addCases (fun ib => ?_) (fun ib => ?_) b
      · intro hab; simp only [embFun, Fin.addCases_left, Fin.addCases_right] at hab
        have h1 := (eZ ia).property; have h2 := (eY ib).property
        rw [hab] at h1; omega
      · intro hab; simp only [embFun, Fin.addCases_right] at hab
        rw [eZ.injective (Subtype.ext hab)]
  let emb : Fin (ny + nz) ↪ Fin B := ⟨embFun, hembInj⟩
  have hnyz_le : ny + nz ≤ B := by
    have := Fintype.card_le_of_injective emb emb.injective
    simpa using this
  have hInRange (S_mon : Finset (Fin B)) (hS : S_mon ∈ md.F) (q : Fin B) (hq : q ∈ S_mon) :
      q ∈ Set.range emb := by
    have hle := hNoHigh S_mon hS q hq
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact ⟨Fin.castAdd nz (eY.symm ⟨q, hlt⟩), by simp [emb, embFun]⟩
    · exact ⟨Fin.natAdd ny (eZ.symm ⟨q, heq⟩), by simp [emb, embFun]⟩
  let pullSet (S_mon : Finset (Fin B)) : Finset (Fin (ny + nz)) :=
    Finset.univ.filter fun r => emb r ∈ S_mon
  let F' : Finset (Finset (Fin (ny + nz))) := md.F.image pullSet
  have hpull_inj : ∀ S₁ ∈ md.F, ∀ S₂ ∈ md.F, pullSet S₁ = pullSet S₂ → S₁ = S₂ := by
    intro S₁ h₁ S₂ h₂ heq
    ext q
    constructor
    · intro hq
      obtain ⟨r, hr⟩ := hInRange S₁ h₁ q hq
      have hr₁ : r ∈ pullSet S₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.symm ▸ hq⟩
      rw [heq] at hr₁
      exact hr ▸ (Finset.mem_filter.1 hr₁).2
    · intro hq
      obtain ⟨r, hr⟩ := hInRange S₂ h₂ q hq
      have hr₂ : r ∈ pullSet S₂ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.symm ▸ hq⟩
      rw [← heq] at hr₂
      exact hr ▸ (Finset.mem_filter.1 hr₂).2
  have hF'eval (v : BitVector B) : xorMonomialSum md.F v = xorMonomialSum F' (v ∘ emb) := by
    unfold F' xorMonomialSum
    rw [Finset.sum_image (fun S₁ h₁ S₂ h₂ heq => hpull_inj S₁ h₁ S₂ h₂ heq)]
    refine Finset.sum_congr rfl fun S_mon hS => ?_
    symm
    refine Finset.prod_nbij (fun r => emb r) (fun r hr => (Finset.mem_filter.1 hr).2)
      (fun _ _ _ _ h => emb.injective h) ?_ (fun _ _ => rfl)
    intro q hq
    obtain ⟨r, hr⟩ := hInRange S_mon hS q hq
    exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.symm ▸ hq⟩, hr⟩
  have hF'cost : weightedDegreeAtMost (templateCost ny nz sStar) F' d := by
    intro U hU
    obtain ⟨S_mon, hS, rfl⟩ := Finset.mem_image.1 hU
    unfold monomialCost
    have hle1 : ∑ r ∈ pullSet S_mon, templateCost ny nz sStar r ≤
        ∑ r ∈ pullSet S_mon, cost (emb r) := by
      refine Finset.sum_le_sum fun r _ => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) r
      · simp only [templateCost, Fin.addCases_left, emb, embFun, Function.Embedding.coeFn_mk]
        have h1 := hk (idx (eY i).val).1
        have h2 := (idx (eY i).val).2.isLt
        show 1 ≤ (md.D (idx (eY i).val).1).val - (idx (eY i).val).2.val
        omega
      · simp only [templateCost, Fin.addCases_right, emb, embFun, Function.Embedding.coeFn_mk]
        exact ((eZ i).property : cost (eZ i).val = sStar).ge
    have hsum_eq : ∑ r ∈ pullSet S_mon, cost (emb r) = ∑ q ∈ S_mon, cost q := by
      refine Finset.sum_nbij (fun r => emb r) (fun r hr => (Finset.mem_filter.1 hr).2)
        (fun _ _ _ _ h => emb.injective h) ?_ (fun _ _ => rfl)
      intro q hq
      obtain ⟨r, hr⟩ := hInRange S_mon hS q hq
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr.symm ▸ hq⟩, hr⟩
    exact (hle1.trans_eq hsum_eq).trans (hWdeg S_mon hS)
  let H' : WeightedTemplate d sStar := ⟨ny, nz, F', hF'cost⟩
  have hH'var : H'.totalVars ≤ d * C₀ := by
    unfold WeightedTemplate.totalVars; dsimp only [H']; exact hnyz_le.trans hBle
  have hH'w : H'.relWeight ∈ I := by
    rw [templateRelWeight_eq_word]
    have h1 : (rmWordWeight (xorMonomialSum F') : ℝ) / (2 : ℝ) ^ (ny + nz) =
        (1 - booleanBias (xorMonomialSum F')) / 2 := by
      rw [bias_eq_one_sub_twice_weight]; ring
    rw [h1, ← drop_unused_relWeight emb md.F F' hF'eval]
    exact hFint
  have he'le : H'.effectiveCodim ≤ eMaxSmall := heMaxLe H' hH'var hH'w
  let e' := H'.effectiveCodim
  obtain ⟨_, M, _, _, hker⟩ := template_shift_coordinates H'.eval
  let LowMon := {T : Finset (Fin m) // T.card < sStar}
  let Desc := Fin B → Finset LowMon
  let recoverS (desc : Desc) (i : Fin md.C.val) (h : Fin ((md.k i).val + 1)) :
      Finset (Finset (Fin m)) :=
    (desc (idx.symm ⟨i, h⟩)).image Subtype.val
  let recoverSfn (desc : Desc) (v : BitVector m) (i : Fin md.C.val) (h : ℕ) : ℤ :=
    if hh : h < (md.k i).val + 1 then intMonomialSum (recoverS desc i ⟨h, hh⟩) v else 0
  let yFn (desc : Desc) (v : BitVector m) : BitVector ny := fun i =>
    let ih := idx (eY i).val
    (dyadicDigit (dyadicLift (recoverSfn desc v ih.1) (md.k ih.1).val) ih.2.val : ZMod 2)
  let carryFn (desc : Desc) (v : BitVector m) : BitVector nz := fun i =>
    let ih := idx (eZ i).val
    (dyadicCarry (recoverSfn desc v ih.1) (md.k ih.1).val ih.2.val : ZMod 2)
  let descOf (f : J) : Desc := fun q =>
    if hlt : cost q < sStar then
      (getS f (idx q).1 (idx q).2).attach.image fun T =>
        ⟨T.val, lt_of_le_of_lt (hSdeg f _ _ T.val T.property).2 hlt⟩
    else ∅
  have hrec_eq (f : J) (i : Fin md.C.val) (h : Fin ((md.k i).val + 1))
      (hlt : (md.D i).val - h.val < sStar) :
      recoverS (descOf f) i h = getS f i h := by
    unfold recoverS descOf
    have hcost' : cost (idx.symm ⟨i, h⟩) < sStar := by
      dsimp only [cost]; rw [Equiv.apply_symm_apply]; exact hlt
    rw [dif_pos hcost']
    ext T
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    have hidx : idx (idx.symm ⟨i, h⟩) = ⟨i, h⟩ := Equiv.apply_symm_apply idx ⟨i, h⟩
    constructor
    · rintro ⟨T', _, ⟨U, hU, hTU⟩, rfl⟩
      have hUT : U = T' := congrArg Subtype.val hTU
      subst hUT
      rw [hidx] at hU
      exact hU
    · intro hT
      have hT' : T ∈ getS f (idx (idx.symm ⟨i, h⟩)).1 (idx (idx.symm ⟨i, h⟩)).2 := by
        rw [hidx]; exact hT
      exact ⟨T, lt_of_le_of_lt (hSdeg f i h T hT).2 hlt, ⟨T, hT', rfl⟩, rfl⟩
  let vOf (f : J) (x : BitVector m) : BitVector nz := fun i =>
    let ih := idx (eZ i).val
    xorMonomialSum (getS f ih.1 ih.2) x
  have hvMem (f : J) (i : Fin nz) : (fun x => vOf f x i) ∈ reedMullerCode m sStar := by
    refine xorMonomialSum_mem_reedMuller fun T hT => ?_
    have h1 := (hSdeg f _ _ T hT).2
    have h2 : cost (eZ i).val = sStar := (eZ i).property
    dsimp only [cost] at h2
    omega
  let coeffOf (f : J) (j : Fin e') : reedMullerCode m sStar :=
    ⟨fun x => M (vOf f x) j, by
      let b := Pi.basisFun (ZMod 2) (Fin nz)
      have he : (fun x => M (vOf f x) j) = ∑ i : Fin nz, M (b i) j • (fun x => vOf f x i) := by
        funext x
        have h := congrArg (fun w => M w j) (b.sum_repr (vOf f x))
        rw [map_sum] at h
        have h2 : (∑ i : Fin nz, M ((b.repr (vOf f x)) i • b i)) j =
            ∑ i : Fin nz, M ((b.repr (vOf f x)) i • b i) j :=
          Finset.sum_apply j Finset.univ (fun i => M ((b.repr (vOf f x)) i • b i))
        rw [h2] at h
        rw [← h, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, b, Pi.basisFun_repr]
        exact mul_comm _ _
      rw [he]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hvMem f i)⟩
  have heval_ok (f : J) (x : BitVector m) :
      word f x = H'.eval (yFn (descOf f) x) (vOf f x + carryFn (descOf f) x) := by
    rw [heval f x, hF'eval]
    unfold WeightedTemplate.eval templateEval
    congr 1; funext r
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · have hq : emb (Fin.castAdd nz i) = (eY i).val := by simp [emb, embFun]
      dsimp only [Function.comp_apply]
      rw [hq, Fin.append_left]
      dsimp only [yFn]
      let ih := idx (eY i).val
      have hlt_j : (md.D ih.1).val - ih.2.val < sStar := (eY i).property
      have hjle : ih.2.val ≤ (md.k ih.1).val := Nat.lt_succ_iff.1 ih.2.isLt
      let Sfn1 : ℕ → ℤ := fun h =>
        if hh : h < (md.k ih.1).val + 1 then intMonomialSum (getS f ih.1 ⟨h, hh⟩) x else 0
      let Sfn2 : ℕ → ℤ := recoverSfn (descOf f) x ih.1
      have hS_eq : ∀ h, ih.2.val ≤ h → h ≤ (md.k ih.1).val → Sfn1 h = Sfn2 h := by
        intro h hge hle
        have hh : h < (md.k ih.1).val + 1 := Nat.lt_succ_of_le hle
        dsimp only [Sfn1, Sfn2, recoverSfn]
        rw [dif_pos hh, dif_pos hh, hrec_eq f ih.1 ⟨h, hh⟩ (show (md.D ih.1).val - h < sStar by omega)]
      have hcar : dyadicCarry Sfn1 (md.k ih.1).val ih.2.val =
          dyadicCarry Sfn2 (md.k ih.1).val ih.2.val :=
        dyadicCarry_depends_only_on_lower_cost (fun h hgt hle => hS_eq h hgt.le hle)
      have hgoal : (dyadicDigit (dyadicLift Sfn1 (md.k ih.1).val) ih.2.val : ZMod 2) =
          (dyadicDigit (dyadicLift Sfn2 (md.k ih.1).val) ih.2.val : ZMod 2) := by
        rw [dyadicDigit_eq_sum_and_carry Sfn1 hjle, dyadicDigit_eq_sum_and_carry Sfn2 hjle,
          hS_eq ih.2.val le_rfl hjle, hcar]
      exact hgoal
    · have hq : emb (Fin.natAdd ny i) = (eZ i).val := by simp [emb, embFun]
      dsimp only [Function.comp_apply]
      rw [hq, Fin.append_right]
      dsimp only [Pi.add_apply, vOf, carryFn]
      let ih := idx (eZ i).val
      have heq_j : (md.D ih.1).val - ih.2.val = sStar := (eZ i).property
      have hjle : ih.2.val ≤ (md.k ih.1).val := Nat.lt_succ_iff.1 ih.2.isLt
      have hkd : (md.k ih.1).val < (md.D ih.1).val := hk ih.1
      let Sfn1 : ℕ → ℤ := fun h =>
        if hh : h < (md.k ih.1).val + 1 then intMonomialSum (getS f ih.1 ⟨h, hh⟩) x else 0
      let Sfn2 : ℕ → ℤ := recoverSfn (descOf f) x ih.1
      have hS_gt : ∀ h, ih.2.val < h → h ≤ (md.k ih.1).val → Sfn1 h = Sfn2 h := by
        intro h hgt hle
        have hh : h < (md.k ih.1).val + 1 := Nat.lt_succ_of_le hle
        dsimp only [Sfn1, Sfn2, recoverSfn]
        rw [dif_pos hh, dif_pos hh, hrec_eq f ih.1 ⟨h, hh⟩ (show (md.D ih.1).val - h < sStar by omega)]
      have hcar : dyadicCarry Sfn1 (md.k ih.1).val ih.2.val =
          dyadicCarry Sfn2 (md.k ih.1).val ih.2.val :=
        dyadicCarry_depends_only_on_lower_cost hS_gt
      have hgoal : (dyadicDigit (dyadicLift Sfn1 (md.k ih.1).val) ih.2.val : ZMod 2) =
          xorMonomialSum (getS f ih.1 ih.2) x + (dyadicCarry Sfn2 (md.k ih.1).val ih.2.val : ZMod 2) := by
        rw [dyadicDigit_eq_sum_and_carry Sfn1 hjle, hcar]
        have hmod2 : ∀ a : ℤ, ((a % 2 : ℤ) : ZMod 2) = (a : ZMod 2) := fun a => by
          have := congrArg (Int.cast (R := ZMod 2)) (Int.emod_add_mul_ediv a 2)
          push_cast at this
          have h2 : (2 : ZMod 2) = 0 := rfl
          rw [h2, zero_mul, add_zero] at this
          exact this
        rw [hmod2]
        push_cast
        congr 1
        have hh : ih.2.val < (md.k ih.1).val + 1 := ih.2.isLt
        dsimp only [Sfn1]
        rw [dif_pos hh, intMonomialSum_cast_zmod2]
      exact hgoal
  have hcount := count_from_projected_template_polynomials H'.eval M hker
    word hword descOf yFn carryFn vOf coeffOf (fun _ _ => rfl) heval_ok
  have hDescCard : Nat.card Desc ≤ 2 ^ (d * C₀ * ∑ j ∈ range sStar, m.choose j) := by
    rw [Nat.card_eq_fintype_card]
    have h1 : Fintype.card Desc = 2 ^ (B * ∑ j ∈ range sStar, m.choose j) := by
      simp only [Desc, LowMon, Fintype.card_fun, Fintype.card_finset, Fintype.card_fin,
        card_finset_card_lt, ← pow_mul, mul_comm]
    rw [h1]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBle)
  exact hcount.trans (Nat.mul_le_mul hDescCard
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ he'le)))

/-- Theorem 3 (Weighted-Template Characterization for Fixed Degree):
For every `d ≥ 3`, `x ∈ (0, 1/2]`, and either cumulative (`I = [0, x]`, `x ≥ 2^{-d}`) or
exact (`I = {x}`, `x` `d`-attainable) target, the lexicographic maximum `(s_*, e_*)` over
all finite weighted templates exists, is attained on `ny + nz ≤ d * C₀`, and satisfies
`log₂ A_I(d, m) = e_* * choose(m, s_*) + O_{d, x}(m^{s_* - 1})`. -/
theorem weighted_template_characterization (hReg : NonclassicalRegularity)
    {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2))
    (t : TemplateTarget x)
    (hvalid : match t with | .cumulative => (1 : ℝ) / (2 : ℝ) ^ d ≤ x | .exact => reedMullerAttainable d x) :
    ∃ (C₀ sStar eStar : ℕ), 1 ≤ sStar ∧ sStar ≤ d ∧ 1 ≤ eStar ∧
      (∀ (j : ℕ), 1 ≤ j → j ≤ d → ∀ (H : WeightedTemplate d j),
        H.relWeight ∈ t.interval → 0 < H.effectiveCodim →
          j < sStar ∨ (j = sStar ∧ H.effectiveCodim ≤ eStar)) ∧
      (∃ H : WeightedTemplate d sStar,
        H.totalVars ≤ d * C₀ ∧ H.relWeight ∈ t.interval ∧ H.effectiveCodim = eStar) ∧
      (fun m : ℕ => Real.logb 2 (t.count m d : ℝ) - (eStar : ℝ) * (m.choose sStar : ℝ)) =O[atTop]
        (fun m : ℕ => (m : ℝ) ^ (sStar - 1)) := by
  classical
  -- Step 0: Determine the maximal cost sStar ∈ {1, ..., d} prior to any variable bound.
  let hasCost (j : ℕ) : Prop :=
    ∃ H : WeightedTemplate d j, H.relWeight ∈ t.interval ∧ 0 < H.effectiveCodim
  obtain ⟨j₀, ⟨hj₀lo, hj₀hi⟩, H₀, hH₀w, hH₀e⟩ :=
    exists_admissible_template (by omega : 1 ≤ d) hx t hvalid
  let Jset : Finset ℕ := (Finset.Icc 1 d).filter hasCost
  have hJne : Jset.Nonempty := ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj₀lo, hj₀hi⟩, ⟨H₀, hH₀w, hH₀e⟩⟩⟩
  let sStar := Jset.max' hJne
  have hsMem := Finset.mem_filter.1 (Jset.max'_mem hJne)
  have hsLo : 1 ≤ sStar := (Finset.mem_Icc.1 hsMem.1).1
  have hsHi : sStar ≤ d := (Finset.mem_Icc.1 hsMem.1).2
  have hsExists : hasCost sStar := hsMem.2
  have hsMax : ∀ j, 1 ≤ j → j ≤ d → hasCost j → j ≤ sStar := fun j h1 h2 hc =>
    Finset.le_max' Jset j (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hc⟩)
  -- Step 1: Choose tolerance τ(C) = 2^{-(dC+1)} * η(dC) and invoke NonclassicalRegularity.
  let η (C : ℕ) : ℝ := (dyadic_grid_snap (d * C) hx.1).choose
  have hηSpec (C : ℕ) := (dyadic_grid_snap (d * C) hx.1).choose_spec
  let τ (C : ℕ) : ℝ := η C / (2 : ℝ) ^ (d * C + 1)
  have hτPos (C : ℕ) : 0 < τ C := div_pos (hηSpec C).1 (by positivity)
  obtain ⟨C₀, hC₀⟩ := hReg d (by omega) τ hτPos
  let boundedCodims : Finset ℕ := (Finset.range (d * C₀ + 1)).filter fun e =>
    ∃ H : WeightedTemplate d sStar, H.totalVars ≤ d * C₀ ∧ H.relWeight ∈ t.interval ∧
      H.effectiveCodim = e
  let eMaxSmall : ℕ := boundedCodims.sup id
  have heMaxLe (H : WeightedTemplate d sStar) (hvar : H.totalVars ≤ d * C₀)
      (hw : H.relWeight ∈ t.interval) : H.effectiveCodim ≤ eMaxSmall := by
    have hle : H.effectiveCodim ≤ d * C₀ := by
      unfold WeightedTemplate.effectiveCodim WeightedTemplate.totalVars at *
      omega
    have hmem : H.effectiveCodim ∈ boundedCodims :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ⟨H, hvar, hw, rfl⟩⟩
    exact Finset.le_sup (f := id) hmem
  -- Step 2 & 3: Upper bound on log₂ (t.count m d)
  let MetaCount := Fintype.card (FactorMetadata d C₀)
  let Uconst : ℝ := Real.logb 2 (MetaCount + 1 : ℝ) + (d * C₀ + eMaxSmall : ℝ) * (sStar + 1 : ℝ) + 2
  have hUpos : 0 ≤ Uconst := by
    unfold Uconst
    have h1 : 0 ≤ Real.logb 2 (MetaCount + 1 : ℝ) :=
      Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg MetaCount : (0 : ℝ) ≤ MetaCount)])
    positivity
  have hUpper : ∀ᶠ m in atTop,
      Real.logb 2 (t.count m d : ℝ) ≤
        (eMaxSmall : ℝ) * (m.choose sStar : ℝ) + Uconst * (m : ℝ) ^ (sStar - 1) := by
    filter_upwards [eventually_ge_atTop (max (C₀ * d * (d + 1)) 1)] with m hm
    have hmReg : C₀ * d * (d + 1) ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    let Target := {f : reedMullerCode m d //
      match t with
      | .cumulative => rmWordWeight f.val ≤ ⌊x * (2 : ℝ) ^ m⌋₊
      | .exact => (rmWordWeight f.val : ℝ) / (2 : ℝ) ^ m = x}
    have hcountEq : t.count m d = Nat.card Target := by cases t <;> rfl
    rw [hcountEq]
    let canonB (md : FactorMetadata d C₀) : ℕ :=
      Fintype.card ((i : Fin md.C.val) × Fin ((md.k i).val + 1))
    let canonIdx (md : FactorMetadata d C₀) :
        Fin (canonB md) ≃ (i : Fin md.C.val) × Fin ((md.k i).val + 1) :=
      (Fintype.equivFin ((i : Fin md.C.val) × Fin ((md.k i).val + 1))).symm
    let metaCost (md : FactorMetadata d C₀) : Fin (canonB md) → ℕ :=
      fun q => (md.D (canonIdx md q).1).val - (canonIdx md q).2.val
    have hfactor (f : Target) :
        ∃ (md : FactorMetadata d C₀)
          (S : ∀ i : Fin md.C.val, Fin ((md.k i).val + 1) → Finset (Finset (Fin m))),
          (∀ i, 1 ≤ (md.D i).val ∧ (md.D i).val ≤ d) ∧
          (∀ i, (md.k i).val < (md.D i).val) ∧
          canonB md ≤ d * C₀ ∧
          (∀ i h, ∀ T ∈ S i h, 1 ≤ T.card ∧ T.card ≤ (md.D i).val - h.val) ∧
          weightedDegreeAtMost (metaCost md) md.F d ∧
          (∀ S_mon ∈ md.F, ∀ q ∈ S_mon, metaCost md q ≤ sStar) ∧
          ((1 - booleanBias (xorMonomialSum md.F)) / 2) ∈ t.interval ∧
          ∀ v : BitVector m, f.val.val v = xorMonomialSum md.F (fun q =>
            let ih := canonIdx md q
            let Sfn : ℕ → ℤ := fun h =>
              if hh : h < (md.k ih.1).val + 1 then intMonomialSum (S ih.1 ⟨h, hh⟩) v else 0
            (dyadicDigit (dyadicLift Sfn (md.k ih.1).val) ih.2.val : ZMod 2)) := by
      obtain ⟨C, hC, D, k, hD, hk, B, idx, S, F, hS, hmeas, hequidist, hdegpres⟩ :=
        hC₀ m hmReg f.val.val f.val.property
      have hB_le_dC : B ≤ d * C := by
        have hcard : B = ∑ i : Fin C, (k i + 1) := by
          rw [← Fintype.card_fin B, Fintype.card_congr idx, Fintype.card_sigma]
          simp
        rw [hcard]
        calc ∑ i : Fin C, (k i + 1) ≤ ∑ _i : Fin C, d := Finset.sum_le_sum fun i _ => by
              have := hk i; have := (hD i).2; omega
          _ = C * d := by simp
          _ = d * C := Nat.mul_comm C d
      have hB_le : B ≤ d * C₀ := hB_le_dC.trans (Nat.mul_le_mul_left d hC)
      let Dfin : Fin C → Fin (d + 1) := fun i => ⟨D i, by have := (hD i).2; omega⟩
      let kfin : Fin C → Fin (d + 1) := fun i => ⟨k i, by have := hk i; have := (hD i).2; omega⟩
      let B' := Fintype.card ((i : Fin C) × Fin ((kfin i).val + 1))
      let idx' : Fin B' ≃ (i : Fin C) × Fin ((kfin i).val + 1) :=
        (Fintype.equivFin ((i : Fin C) × Fin ((kfin i).val + 1))).symm
      let eCan : Fin B' ≃ Fin B := idx'.trans idx.symm
      let Fcan : Finset (Finset (Fin B')) :=
        F.map (Finset.mapEmbedding eCan.symm.toEmbedding).toEmbedding
      let md : FactorMetadata d C₀ := ⟨⟨C, by omega⟩, Dfin, kfin, Fcan⟩
      have heCan_idx : ∀ q : Fin B', idx (eCan q) = idx' q := fun q => by simp [eCan]
      have hFcan_eval : ∀ v : BitVector B, xorMonomialSum Fcan (v ∘ eCan) = xorMonomialSum F v := by
        intro v
        unfold Fcan xorMonomialSum
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.prod_map]
        refine Finset.prod_congr rfl fun r _ => by simp
      let cost : Fin B' → ℕ := fun q => D (idx' q).1 - (idx' q).2.val
      have hcost_ge : ∀ q, 1 ≤ cost q := fun q => by
        have h1 := hk (idx' q).1
        have h2 : (idx' q).2.val < k (idx' q).1 + 1 := (idx' q).2.isLt
        dsimp only [cost]; omega
      have hcost_le : ∀ q, cost q ≤ d := fun q => by
        have := (hD (idx' q).1).2; dsimp only [cost]; omega
      have hB'eq : B' = B := by
        rw [← Fintype.card_fin B', ← Fintype.card_fin B]
        exact Fintype.card_congr eCan
      have hcostSum : ∑ q : Fin B', cost q ≤ m := by
        have h1 : ∑ q : Fin B', cost q ≤ d * B' := by
          calc ∑ q : Fin B', cost q ≤ ∑ _q : Fin B', d := Finset.sum_le_sum fun q _ => hcost_le q
            _ = B' * d := by simp
            _ = d * B' := Nat.mul_comm B' d
        have h2 : d * B' ≤ C₀ * d * (d + 1) := by
          rw [hB'eq]
          have := Nat.mul_le_mul_left d hB_le
          nlinarith
        exact (h1.trans h2).trans hmReg
      obtain ⟨blocks, hblocks_card, hblocks_disj⟩ := exists_disjoint_blocks cost hcostSum
      have hblocks_ne : ∀ q, (blocks q).Nonempty := fun q =>
        Finset.card_pos.1 (by rw [hblocks_card q]; exact hcost_ge q)
      have hWdeg : weightedDegreeAtMost cost Fcan d := by
        refine (weighted_lift_reedMuller_membership_iff blocks cost hblocks_card hblocks_ne hblocks_disj Fcan d).1 ?_
        let blocksB : Fin B → Finset (Fin m) := fun r => blocks (eCan.symm r)
        have hbc : ∀ r, (blocksB r).card = D (idx r).1 - (idx r).2.val := fun r => by
          rw [hblocks_card (eCan.symm r)]
          have h := heCan_idx (eCan.symm r)
          rw [Equiv.apply_symm_apply] at h
          dsimp only [cost]; rw [h]
        have hbd : Pairwise (Disjoint on blocksB) := fun r₁ r₂ hne =>
          hblocks_disj (fun h => hne (eCan.symm.injective h))
        have hmem := hdegpres blocksB hbc hbd
        have heq : (fun v : BitVector m => xorMonomialSum Fcan (fun q => ∏ a ∈ blocks q, v a)) =
            (fun v : BitVector m => xorMonomialSum F (fun r => ∏ a ∈ blocksB r, v a)) := by
          funext v
          have h1 : (fun q => ∏ a ∈ blocks q, v a) = (fun r => ∏ a ∈ blocksB r, v a) ∘ eCan := by
            funext q; simp [blocksB]
          rw [h1, hFcan_eval]
        rwa [heq]
      let digitsB : BitVector m → BitVector B := fun v r =>
        let ih := idx r
        let Sfn : ℕ → ℤ := fun h =>
          if hh : h < k ih.1 + 1 then intMonomialSum (S ih.1 ⟨h, hh⟩) v else 0
        (dyadicDigit (dyadicLift Sfn (k ih.1)) ih.2.val : ZMod 2)
      have happrox := uniformEventWeight_approx digitsB (fun b => xorMonomialSum F b = 1)
        (hτPos C).le hequidist
      have hfw_eq : uniformEventWeight ((fun b => xorMonomialSum F b = 1) ∘ digitsB) =
          (rmWordWeight f.val.val : ℝ) / (2 : ℝ) ^ m := by
        unfold uniformEventWeight rmWordWeight
        rw [show Fintype.card (BitVector m) = 2 ^ m by simp [BitVector, ZMod.card]]
        push_cast
        congr 1
        trans (∑ a : BitVector m, if f.val.val a = 1 then (1 : ℝ) else 0)
        · exact Finset.sum_congr rfl fun a _ => by
            have ha : f.val.val a = xorMonomialSum F (digitsB a) := hmeas a
            by_cases h : f.val.val a = 1 <;> simp [Function.comp_apply, ← ha, h]
        · rw [Finset.sum_boole]
      rw [hfw_eq] at happrox
      have hcardB : (Fintype.card (BitVector B) : ℝ) * τ C < η C := by
        rw [show Fintype.card (BitVector B) = 2 ^ B by simp [BitVector, Fintype.card_fun, ZMod.card]]
        push_cast; unfold τ
        have hpow : (2 : ℝ) ^ B ≤ (2 : ℝ) ^ (d * C) := pow_le_pow_right₀ (by norm_num) hB_le_dC
        have hpos : 0 < η C := (hηSpec C).1
        rw [pow_succ]
        have h1 : (2 : ℝ) ^ B * (η C / ((2 : ℝ) ^ (d * C) * 2)) ≤
            (2 : ℝ) ^ (d * C) * (η C / ((2 : ℝ) ^ (d * C) * 2)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        have h2 : (2 : ℝ) ^ (d * C) * (η C / ((2 : ℝ) ^ (d * C) * 2)) = η C / 2 := by field_simp
        linarith
      have hsnap := (hηSpec C).2 hB_le_dC _ (uniformEventWeight_mem_dyadicGrid _)
        ((rmWordWeight f.val.val : ℝ) / (2 : ℝ) ^ m) (happrox.trans_lt hcardB)
      have hFint : (1 - booleanBias (xorMonomialSum F)) / 2 ∈ t.interval := by
        rw [relWeight_eq_uniformEventWeight]
        cases t with
        | cumulative =>
          have hfle : (rmWordWeight f.val.val : ℝ) / (2 : ℝ) ^ m ≤ x := by
            have h1 : (rmWordWeight f.val.val : ℝ) ≤ (⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) := by exact_mod_cast f.property
            have h2 : (⌊x * (2 : ℝ) ^ m⌋₊ : ℝ) ≤ x * (2 : ℝ) ^ m := Nat.floor_le (mul_nonneg hx.1.le (by positivity))
            exact (div_le_iff₀ (by positivity)).2 (h1.trans h2)
          exact ⟨by unfold uniformEventWeight; positivity, hsnap.2 hfle⟩
        | exact => exact hsnap.1 f.property
      have hbiasCan : booleanBias (xorMonomialSum Fcan) = booleanBias (xorMonomialSum F) := by
        unfold booleanBias
        let eV : BitVector B ≃ BitVector B' := eCan.symm.arrowCongr (Equiv.refl (ZMod 2))
        rw [← eV.sum_comp (fun v => signChar (xorMonomialSum Fcan v)), Fintype.card_congr eV]
        congr 1; refine Finset.sum_congr rfl fun v _ => ?_
        congr 1; exact hFcan_eval v
      have hFcanInt : (1 - booleanBias (xorMonomialSum Fcan)) / 2 ∈ t.interval := by rwa [hbiasCan]
      have hNoHigh := active_digit_cost_le_sStar hcost_ge hcost_le hWdeg hFcanInt hsMax
      refine ⟨md, S, hD, hk, ?_, hS, hWdeg, hNoHigh, hFcanInt, ?_⟩
      · change B' ≤ d * C₀; rw [hB'eq]; exact hB_le
      · intro v
        rw [hmeas v, ← hFcan_eval (digitsB v)]
        congr 1; funext q
        change digitsB v (eCan q) = _
        dsimp only [digitsB, canonIdx, md, kfin]
        rw [heCan_idx q]
    let pickMeta (f : Target) : FactorMetadata d C₀ := (hfactor f).choose
    have hcard_sum : Nat.card Target ≤
        ∑ md : FactorMetadata d C₀, Nat.card {f : Target // pickMeta f = md} := by
      have h1 : Nat.card Target =
          Nat.card (Σ md : FactorMetadata d C₀, {f : Target // pickMeta f = md}) :=
        Nat.card_congr (Equiv.sigmaFiberEquiv pickMeta).symm
      rw [h1, Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact Finset.sum_le_sum fun md _ => by rw [Nat.card_eq_fintype_card]
    let lowerSum := ∑ j ∈ range sStar, m.choose j
    let topSum := ∑ j ∈ range (sStar + 1), m.choose j
    have hfiber_bound (md : FactorMetadata d C₀) :
        Nat.card {f : Target // pickMeta f = md} ≤
          2 ^ (d * C₀ * lowerSum) * 2 ^ (eMaxSmall * topSum) := by
      by_cases hne : Nonempty {f : Target // pickMeta f = md}
      · obtain ⟨⟨f₀, hf₀⟩⟩ := hne
        have hmeta_props :
            (∀ i, 1 ≤ (md.D i).val ∧ (md.D i).val ≤ d) ∧
            (∀ i, (md.k i).val < (md.D i).val) ∧
            canonB md ≤ d * C₀ ∧
            weightedDegreeAtMost (metaCost md) md.F d ∧
            (∀ S_mon ∈ md.F, ∀ q ∈ S_mon, metaCost md q ≤ sStar) ∧
            ((1 - booleanBias (xorMonomialSum md.F)) / 2) ∈ t.interval := by
          have hsp := (hfactor f₀).choose_spec
          have : pickMeta f₀ = md := hf₀
          rw [← this]
          obtain ⟨_, h1, h2, h3, _, h4, h5, h6, _⟩ := hsp
          exact ⟨h1, h2, h3, h4, h5, h6⟩
        obtain ⟨hD, hk, hBle, hWdeg, hNoHigh, hFint⟩ := hmeta_props
        let getS (f : {f : Target // pickMeta f = md}) :
            ∀ i : Fin md.C.val, Fin ((md.k i).val + 1) → Finset (Finset (Fin m)) :=
          cast (congrArg (fun m' : FactorMetadata d C₀ =>
            ∀ i : Fin m'.C.val, Fin ((m'.k i).val + 1) → Finset (Finset (Fin m))) f.property)
            (hfactor f.val).choose_spec.choose
        have hgetS_spec (f : {f : Target // pickMeta f = md}) :
            (∀ i h, ∀ T ∈ getS f i h, 1 ≤ T.card ∧ T.card ≤ (md.D i).val - h.val) ∧
            ∀ v : BitVector m, f.val.val.val v = xorMonomialSum md.F (fun q =>
              let ih := canonIdx md q
              let Sfn : ℕ → ℤ := fun h =>
                if hh : h < (md.k ih.1).val + 1 then intMonomialSum (getS f ih.1 ⟨h, hh⟩) v else 0
              (dyadicDigit (dyadicLift Sfn (md.k ih.1).val) ih.2.val : ZMod 2)) := by
          obtain ⟨fval, hfval⟩ := f
          dsimp only [getS]
          cases hfval
          exact ⟨(hfactor fval).choose_spec.choose_spec.2.2.2.1,
            (hfactor fval).choose_spec.choose_spec.2.2.2.2.2.2.2⟩
        exact factor_fiber_encoding_bound md hD hk hBle hWdeg hNoHigh hFint heMaxLe
          (fun f : {f : Target // pickMeta f = md} => f.val.val.val)
          (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
          getS (fun f => (hgetS_spec f).1) (fun f => (hgetS_spec f).2)
      · rw [Nat.card_eq_fintype_card]
        haveI : IsEmpty {f : Target // pickMeta f = md} := not_nonempty_iff.1 hne
        rw [Fintype.card_eq_zero]
        exact Nat.zero_le _
    have htotal : Nat.card Target ≤
        (MetaCount + 1) * (2 ^ (d * C₀ * lowerSum) * 2 ^ (eMaxSmall * topSum)) := by
      calc Nat.card Target
          ≤ ∑ md : FactorMetadata d C₀, Nat.card {f : Target // pickMeta f = md} := hcard_sum
        _ ≤ ∑ _md : FactorMetadata d C₀, (2 ^ (d * C₀ * lowerSum) * 2 ^ (eMaxSmall * topSum)) :=
            Finset.sum_le_sum fun md _ => hfiber_bound md
        _ = MetaCount * (2 ^ (d * C₀ * lowerSum) * 2 ^ (eMaxSmall * topSum)) := by simp [MetaCount]
        _ ≤ (MetaCount + 1) * (2 ^ (d * C₀ * lowerSum) * 2 ^ (eMaxSmall * topSum)) :=
            Nat.mul_le_mul_right _ (Nat.le_succ _)
    by_cases hzero : Nat.card Target = 0
    · rw [hzero, Nat.cast_zero, Real.logb_zero]
      positivity
    · have hposT : (0 : ℝ) < (Nat.card Target : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
      have hreal : (Nat.card Target : ℝ) ≤
          (MetaCount + 1 : ℝ) * (2 : ℝ) ^ (d * C₀ * lowerSum + eMaxSmall * topSum) := by
        rw [pow_add]; exact_mod_cast htotal
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hposT hreal
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
      push_cast at hlog
      have hlower_le : (lowerSum : ℝ) ≤ (sStar : ℝ) * (m : ℝ) ^ (sStar - 1) := by
        have hnat : lowerSum ≤ sStar * m ^ (sStar - 1) := by
          unfold lowerSum
          calc ∑ j ∈ range sStar, m.choose j
              ≤ ∑ _j ∈ range sStar, m ^ (sStar - 1) := Finset.sum_le_sum fun j hj => by
                have hj' : j ≤ sStar - 1 := by have := Finset.mem_range.1 hj; omega
                exact (Nat.choose_le_pow m j).trans (Nat.pow_le_pow_right hm1 hj')
            _ = sStar * m ^ (sStar - 1) := by simp
        exact_mod_cast hnat
      have htop_eq : (topSum : ℝ) = (m.choose sStar : ℝ) + (lowerSum : ℝ) := by
        unfold topSum lowerSum
        rw [Finset.sum_range_succ, Nat.cast_add, add_comm]
      have h1le : (1 : ℝ) ≤ (m : ℝ) ^ (sStar - 1) := one_le_pow₀ (by exact_mod_cast hm1)
      have hlogM : Real.logb 2 (MetaCount + 1 : ℝ) ≤ Real.logb 2 (MetaCount + 1 : ℝ) * (m : ℝ) ^ (sStar - 1) := by
        have hnn : 0 ≤ Real.logb 2 (MetaCount + 1 : ℝ) :=
          Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg MetaCount : (0 : ℝ) ≤ MetaCount)])
        exact le_mul_of_one_le_right hnn h1le
      have hmul_lo : (d : ℝ) * (C₀ : ℝ) * (lowerSum : ℝ) + (eMaxSmall : ℝ) * (lowerSum : ℝ) ≤
          ((d * C₀ + eMaxSmall : ℝ) * (sStar : ℝ)) * (m : ℝ) ^ (sStar - 1) := by
        have h1 : (d : ℝ) * (C₀ : ℝ) * (lowerSum : ℝ) + (eMaxSmall : ℝ) * (lowerSum : ℝ) =
            (d * C₀ + eMaxSmall : ℝ) * (lowerSum : ℝ) := by ring
        rw [h1, mul_assoc]
        exact mul_le_mul_of_nonneg_left hlower_le (by positivity)
      have hUstep : (d * C₀ + eMaxSmall : ℝ) * (sStar : ℝ) * (m : ℝ) ^ (sStar - 1) ≤
          ((d * C₀ + eMaxSmall : ℝ) * (sStar + 1 : ℝ) + 2) * (m : ℝ) ^ (sStar - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hnn : (0 : ℝ) ≤ d * C₀ + eMaxSmall := by positivity
        linarith
      rw [htop_eq] at hlog
      have hexp : (eMaxSmall : ℝ) * ((m.choose sStar : ℝ) + (lowerSum : ℝ)) =
          (eMaxSmall : ℝ) * (m.choose sStar : ℝ) + (eMaxSmall : ℝ) * (lowerSum : ℝ) := by ring
      rw [hexp] at hlog
      have hUeq : Uconst * (m : ℝ) ^ (sStar - 1) =
          Real.logb 2 (MetaCount + 1 : ℝ) * (m : ℝ) ^ (sStar - 1) +
          ((d * C₀ + eMaxSmall : ℝ) * (sStar + 1 : ℝ) + 2) * (m : ℝ) ^ (sStar - 1) := by
        dsimp only [Uconst]; ring
      rw [hUeq]
      linarith
  -- Step 4: Finiteness bootstrap via leading_coefficient_le_of_bounds!
  obtain ⟨k, hkEq⟩ : ∃ k, sStar = k + 1 := ⟨sStar - 1, by omega⟩
  have hLowerExp (H : WeightedTemplate d sStar) (hH : H.relWeight ∈ t.interval) :
      ∀ᶠ m : ℕ in atTop,
        (H.effectiveCodim : ℝ) * (m.choose sStar : ℝ) -
          ((H.effectiveCodim : ℝ) * (H.totalVars + k + 1 : ℕ)) * (m : ℝ) ^ k ≤
          Real.logb 2 (t.count m d : ℝ) := by
    filter_upwards [template_target_lower_bound hsLo t H hH, eventually_ge_atTop 1] with m hm hm1
    have hb := (abs_le.1 (choose_sum_fixed_offset_bound m H.totalVars k hm1)).1
    have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg H.effectiveCodim : 0 ≤ (H.effectiveCodim : ℝ))
    have hch : m.choose sStar = m.choose (k + 1) := by rw [hkEq]
    have hrg : range (sStar + 1) = range (k + 2) := by rw [hkEq]
    rw [hrg] at hm
    rw [hch]
    linarith
  have hAllLe (H : WeightedTemplate d sStar) (hH : H.relWeight ∈ t.interval) :
      H.effectiveCodim ≤ eMaxSmall := by
    have hu : ∀ᶠ m : ℕ in atTop, Real.logb 2 (t.count m d : ℝ) ≤
        (eMaxSmall : ℝ) * (m.choose (k + 1) : ℝ) + Uconst * (m : ℝ) ^ k := by
      filter_upwards [hUpper] with m hm
      have hch : m.choose sStar = m.choose (k + 1) := by rw [hkEq]
      have hsub : sStar - 1 = k := by omega
      rwa [hch, hsub] at hm
    have hl : ∀ᶠ m : ℕ in atTop,
        (H.effectiveCodim : ℝ) * (m.choose (k + 1) : ℝ) -
          ((H.effectiveCodim : ℝ) * (H.totalVars + k + 1 : ℕ)) * (m : ℝ) ^ k ≤
          Real.logb 2 (t.count m d : ℝ) := by
      filter_upwards [hLowerExp H hH] with m hm
      have hch : m.choose sStar = m.choose (k + 1) := by rw [hkEq]
      rwa [hch] at hm
    exact_mod_cast leading_coefficient_le_of_bounds hl hu
  obtain ⟨H₁, hH₁w, hH₁e⟩ := hsExists
  have hePos : 1 ≤ eMaxSmall := hH₁e.trans_le (hAllLe H₁ hH₁w)
  have hBne : boundedCodims.Nonempty := by
    by_contra hemp
    dsimp only [eMaxSmall] at hePos
    rw [Finset.not_nonempty_iff_eq_empty.1 hemp, Finset.sup_empty, Nat.bot_eq_zero] at hePos
    omega
  obtain ⟨eBest, heBestMem, heBestEq⟩ := Finset.exists_mem_eq_sup boundedCodims hBne id
  obtain ⟨Hstar, hHstarVar, hHstarW, hHstarE⟩ := (Finset.mem_filter.1 heBestMem).2
  have hHstarE' : Hstar.effectiveCodim = eMaxSmall := hHstarE.trans heBestEq.symm
  refine ⟨C₀, sStar, eMaxSmall, hsLo, hsHi, hePos, ?_, ⟨Hstar, hHstarVar, hHstarW, hHstarE'⟩, ?_⟩
  · intro j hj1 hjd H hHw hHe
    have hle := hsMax j hj1 hjd ⟨H, hHw, hHe⟩
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, hAllLe H hHw⟩
  · let Lconst : ℝ := (eMaxSmall : ℝ) * (Hstar.totalVars + k + 1 : ℕ)
    refine isBigO_iff.2 ⟨max Lconst Uconst, ?_⟩
    filter_upwards [hLowerExp Hstar hHstarW, hUpper] with m hlo hhi
    rw [hHstarE'] at hlo
    have hsub : sStar - 1 = k := by omega
    rw [hsub] at hhi ⊢
    have hp : (0 : ℝ) ≤ (m : ℝ) ^ k := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_le]
    have hb1 := mul_le_mul_of_nonneg_right (le_max_left Lconst Uconst) hp
    have hb2 := mul_le_mul_of_nonneg_right (le_max_right Lconst Uconst) hp
    exact ⟨by linarith, by linarith⟩

open Lean in
run_cmd do
  for name in #[``exists_costOne_template_of_word, ``exists_admissible_template,
      ``template_target_lower_bound, ``weighted_template_characterization] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
