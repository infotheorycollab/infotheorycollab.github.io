import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.StochRealize
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HashBinning

/-!
# Theorem 2 (`thm:parallel`): Stochastic Parallel Binning, Chain Subsumption, and Superadditivity

This file proves Theorem 2 of the manuscript:
1. **(a) Universal achievability (`RparStoch_clconv_subset_kSourceRegion`):**
   `closure (convexHull ℝ (RparStoch P)) ⊆ kSourceRegion P`.
2. **(b) Exact subsumption of nested chains (`Rm_subset_RparStoch`):**
   For every `r : ℕ`, `Rm P r ⊆ RparStoch P` (and hence `convexHull ℝ (Rm P r) ⊆ kSourceRegion P`).
3. **(c) Minkowski superadditivity over independent products:**
   - `kSourceRegion_prod_superadd`: `kSourceRegion P + kSourceRegion Q ⊆ kSourceRegion (prodSource P Q)`
   - `RparStoch_prod_superadd`: `RparStoch P + RparStoch Q ⊆ RparStoch (prodSource P Q)`
   - `RparDet_prod_superadd`: `RparDet P + RparDet Q ⊆ RparDet (prodSource P Q)`
-/

open scoped BigOperators Pointwise
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

private lemma heq_of_mpr {α β : Type} (h : α = β) (x : β) : HEq (h.mpr x) x := by subst h; rfl

/-! ### Helper lemmas for `parallelPhi` and `coupleAux` -/

/-- `parallelPhi` against `Unit` equals `parallelPhiConst` of the first marginal. -/
lemma parallelPhi_unit_eq_const {d : ℕ} {V : Fin d → Type} [∀ l, Fintype (V l)]
    (J : ProbDist ((∀ l : Fin d, V l) × Unit)) (R : Fin d → ℝ) :
    parallelPhi J R = parallelPhiConst J.fst R := by
  unfold parallelPhi parallelPhiConst
  refine Finset.inf'_congr (Finset.univ_nonempty) rfl fun S _ => ?_
  congr 1
  rw [condEntropy_unit]
  congr 1
  rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
  rfl

/-- Conditional entropy given `Fin n → Unit` equals unconditional Shannon entropy. -/
lemma condEntropy_fin_unit {α : Type} [Fintype α] {n : ℕ}
    (Q : ProbDist (α × (Fin n → Unit))) :
    condEntropy Q = shannonEntropy Q.fst := by
  let e : (Fin n → Unit) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ _ => ()
      left_inv := fun f => funext fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : condEntropy (Q.map (fun ab => (ab.1, e ab.2))) = condEntropy Q :=
    condEntropy_map_prodCongr Q (Equiv.refl α) e
  rw [← h1, condEntropy_unit]
  congr 1
  rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
  rfl

/-- Product channel `Q^n : Channel (Fin n → X) (Fin n → U)` applying `Q` independently to each coordinate. -/
def channelPower {X U : Type} [Fintype X] [Fintype U] (Q : Channel X U) (n : ℕ) :
    Channel (Fin n → X) (Fin n → U) :=
  fun x =>
    { pmf := fun u => ∏ i : Fin n, (Q (x i)).pmf (u i)
      nonneg := fun u => Finset.prod_nonneg fun i _ => (Q (x i)).nonneg (u i)
      sum_one := by
        rw [← Fintype.prod_sum (fun (i : Fin n) (a : U) => (Q (x i)).pmf a)]
        exact Finset.prod_eq_one fun i _ => (Q (x i)).sum_one }

/-- Applying `channelPower Q n` to the `n`-fold i.i.d. source `Pr` produces the same joint
    distribution as `prodDist (coupleAux P Q) n` re-indexed. -/
lemma coupleAux_channelPower_eq_prodDist {m : ℕ} {X : Type} {Y : Fin m → Type} {U : Type}
    [Fintype X] [∀ j, Fintype (Y j)] [Fintype U]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (Q : Channel X U) (n : ℕ) :
    let Pr : ProbDist ((Fin n → X) × (∀ j : Fin m, Fin n → Y j)) :=
      (prodDist P n).map (fun z => (fun i => (z i).1, fun j i => (z i).2 j))
    coupleAux Pr (channelPower Q n) =
      (prodDist (coupleAux P Q) n).map (fun w =>
        (fun i => (w i).1, (fun i => (w i).2.1, fun j i => (w i).2.2 j))) := by
  intro Pr
  classical
  apply ProbDist.ext_pmf
  funext ⟨u, x, y⟩
  have hPr : Pr.pmf (x, y) = ∏ i : Fin n, P.pmf (x i, fun j => y j i) := by
    let eP : (Fin n → X × (∀ j : Fin m, Y j)) ≃ ((Fin n → X) × (∀ j : Fin m, Fin n → Y j)) :=
      { toFun := fun z => (fun i => (z i).1, fun j i => (z i).2 j)
        invFun := fun xy i => (xy.1 i, fun j => xy.2 j i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    dsimp only [Pr, ProbDist.map]
    rw [Finset.sum_eq_single (eP.symm (x, y))]
    · simp [eP]; rfl
    · intro z _ hne
      have : (fun i => (z i).1, fun j i => (z i).2 j) ≠ (x, y) := fun h =>
        hne (by rw [← h]; rfl)
      rw [if_neg this]
    · intro h; exact absurd (Finset.mem_univ _) h
  let eC : (Fin n → U × X × (∀ j : Fin m, Y j)) ≃
      ((Fin n → U) × (Fin n → X) × (∀ j : Fin m, Fin n → Y j)) :=
    { toFun := fun w => (fun i => (w i).1, (fun i => (w i).2.1, fun j i => (w i).2.2 j))
      invFun := fun uxy i => (uxy.1 i, (uxy.2.1 i, fun j => uxy.2.2 j i))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  dsimp only [coupleAux, ProbDist.map]
  rw [Finset.sum_eq_single (eC.symm (u, x, y))]
  · rw [if_pos (by simp [eC]), hPr]
    simp only [channelPower, prodDist, coupleAux, eC, Equiv.coe_fn_symm_mk]
    rw [← Finset.prod_mul_distrib]
  · intro w _ hne
    have : (fun i => (w i).1, (fun i => (w i).2.1, fun j i => (w i).2.2 j)) ≠ (u, x, y) := fun h =>
      hne (by rw [← h]; rfl)
    rw [if_neg this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Composing `coupleAux P Q` with a deterministic post-processing `g : U → W` equals
    `coupleAux P (compChannel Q (detChannel g))`. -/
lemma coupleAux_comp_det {m : ℕ} {X : Type} {Y : Fin m → Type} {U W : Type}
    [Fintype X] [∀ j, Fintype (Y j)] [Fintype U] [Fintype W] [DecidableEq W]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (Q : Channel X U) (g : U → W) :
    coupleAux P (compChannel Q (detChannel g)) =
      (coupleAux P Q).map (fun t => (g t.1, t.2)) := by
  classical
  apply ProbDist.ext_pmf
  funext ⟨w, x, y⟩
  dsimp only [coupleAux, compChannel, pushforward, jointOfChannel, ProbDist.snd, detChannel, pointMass, ProbDist.map]
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (x, y)]
  · by_cases h : g u = w
    · subst h; simp
    · have h' : w ≠ g u := Ne.symm h
      simp [h, h']
  · intro xy _ hne
    have : (g u, xy) ≠ (w, x, y) := fun h => hne (Prod.mk.inj h).2
    rw [if_neg this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part (a): Universal achievability of `RparStoch` (Theorem 2(a)) -/

set_option maxHeartbeats 800000 in
/-- Every point of `RparStoch P` lies in `kSourceRegion P`. -/
theorem parallelTuple_mem_kSourceRegion {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {d : ℕ} {V : Fin d → Type} [∀ l, Fintype (V l)]
    (Q : Channel X (∀ l : Fin d, V l)) (R : Fin d → ℝ) (hR : ∀ l, 0 ≤ R l) :
    parallelTuple P Q R ∈ kSourceRegion P := by
  classical
  -- Side observations Z_0 = Unit, Z_1 = X, Z_{j+2} = Y_j (using dite to avoid Fin.cases whnf)
  let Z : Fin (m + 2) → Type := fun r =>
    if h0 : r.1 = 0 then Unit
    else if h1 : r.1 = 1 then X
    else Y ⟨r.1 - 2, by omega⟩
  haveI : ∀ r : Fin (m + 2), Fintype (Z r) := fun r => by
    dsimp only [Z]; split_ifs <;> infer_instance
  haveI : ∀ r : Fin (m + 2), DecidableEq (Z r) := fun _ => Classical.decEq _
  let J := coupleAux P Q
  let extractZ : X × (∀ j : Fin m, Y j) → (∀ r : Fin (m + 2), Z r) := fun xy r =>
    if h0 : r.1 = 0 then cast (by dsimp only [Z]; simp [h0]) ()
    else if h1 : r.1 = 1 then cast (by dsimp only [Z]; simp [h0, h1]) xy.1
    else cast (by dsimp only [Z]; simp [h0, h1]) (xy.2 ⟨r.1 - 2, by omega⟩)
  let Pall : ProbDist ((∀ l : Fin d, V l) × (∀ r : Fin (m + 2), Z r)) :=
    J.map (fun t => (t.1, extractZ t.2))
  obtain ⟨C, hCnn, hhash⟩ := exists_good_parallel_hash Pall R hR
  -- Show parallelTuple P Q R ∈ closure (kSourceRegion P) = kSourceRegion P
  have hcl_eq : closure (kSourceRegion P) = kSourceRegion P := isClosed_closure.closure_eq
  rw [← hcl_eq]
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Pick n ≥ 1 large enough that 2 * (2*(m+2)*d + C * √n) / n < ε
  let A : ℝ := 2 * ((m + 2 : ℕ) : ℝ) * (d : ℝ)
  have hAnn : 0 ≤ A := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * A / ε + 1) ((4 * C / ε + 1) ^ 2))
  let n : ℕ := max 1 N
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_gt : max (4 * A / ε + 1) ((4 * C / ε + 1) ^ 2) < (n : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_max_right _ _))
  have h1 : 4 * A / ε < (n : ℝ) := by linarith [le_max_left (4 * A / ε + 1) ((4 * C / ε + 1) ^ 2)]
  have h2 : (4 * C / ε + 1) ^ 2 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn_gt
  have h2_sqrt : 4 * C / ε < Real.sqrt (n : ℝ) := by
    have hnn : 0 ≤ 4 * C / ε + 1 := by positivity
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) h2
    rw [Real.sqrt_sq hnn] at hlt
    linarith
  have herr_lt : 2 * (A + C * Real.sqrt (n : ℝ)) / (n : ℝ) < ε := by
    have hA_term : 2 * A / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]
      have := (div_lt_iff₀ hε).mp h1
      linarith
    have hC_term : 2 * (C * Real.sqrt (n : ℝ)) / (n : ℝ) < ε / 2 := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have : 2 * (C * Real.sqrt (n : ℝ)) / (n : ℝ) = 2 * C / Real.sqrt (n : ℝ) := by
        calc 2 * (C * Real.sqrt (n : ℝ)) / (n : ℝ)
            = 2 * (C * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
          _ = 2 * C / Real.sqrt (n : ℝ) := by field_simp [hsq_pos.ne']
      rw [this, div_lt_iff₀ hsq_pos]
      have := (div_lt_iff₀ hε).mp h2_sqrt
      linarith
    have hsplit : 2 * (A + C * Real.sqrt (n : ℝ)) / (n : ℝ) =
        2 * A / (n : ℝ) + 2 * (C * Real.sqrt (n : ℝ)) / (n : ℝ) := by ring
    linarith
  -- Get the deterministic hash B at blocklength n
  let K : Fin d → ℕ := fun l => Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R l)))
  obtain ⟨B, hB⟩ := hhash n hn1
  -- Build the reverse channel Qn : (Fin n → X) → ProbDist (∀ l, Fin (K l))
  let gB : (Fin n → ∀ l : Fin d, V l) → (∀ l : Fin d, Fin (K l)) :=
    fun v l => B l (fun i => v i l)
  let Qn : Channel (Fin n → X) (∀ l : Fin d, Fin (K l)) :=
    compChannel (channelPower Q n) (detChannel gB)
  let Pr : ProbDist ((Fin n → X) × (∀ j : Fin m, Fin n → Y j)) :=
    (prodDist P n).map (fun z => (fun i => (z i).1, fun j i => (z i).2 j))
  let v_n : Fin (m + 1) → ℝ := ((1 : ℝ) / (n : ℝ)) • singleAuxPoint Pr Qn
  have hvn_mem : v_n ∈ kSourceRegion P := stoch_realize P n hn1 Qn
  refine ⟨v_n, hvn_mem, ?_⟩
  -- Relate coupleAux Pr Qn to prodDist Pall n
  have hcouple_eq : coupleAux Pr Qn =
      (prodDist J n).map (fun w =>
        (fun l => B l (fun i => (w i).1 l), (fun i => (w i).2.1, fun j i => (w i).2.2 j))) := by
    dsimp only [Qn, J]
    rw [coupleAux_comp_det, coupleAux_channelPower_eq_prodDist, InfoTheory.Bridge.map_comp_eq]
    rfl
  have hPall_prod : prodDist Pall n =
      (prodDist J n).map (fun w i => ((w i).1, extractZ (w i).2)) := by
    dsimp only [Pall]
    exact (prodDist_map J (fun t => (t.1, extractZ t.2)) n).symm
  -- Helper: conditional entropy H(B* | Z_r^n) under prodDist Pall n
  have hHB_eq : ∀ r : Fin (m + 2),
      condEntropy ((prodDist Pall n).map (fun w =>
        ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 r))) =
      condEntropy ((prodDist J n).map (fun w =>
        ((fun l => B l (fun i => (w i).1 l)), fun i => extractZ (w i).2 r))) := by
    intro r
    rw [hPall_prod, InfoTheory.Bridge.map_comp_eq]
    rfl
  -- r = 0 (const)
  have hB0 := hB 0
  let eZ0 : Z 0 ≃ Unit := Equiv.cast (by dsimp only [Z]; simp)
  have hphi0 : parallelPhi (Pall.map (fun t => (t.1, t.2 0))) R =
      parallelPhiConst (J.map fun t => t.1) R := by
    have hmap : (Pall.map (fun t => (t.1, t.2 0))).map (fun ab => (ab.1, eZ0 ab.2)) = J.map (fun t => (t.1, ())) := by
      dsimp only [Pall]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; congr 1
    have h1 : parallelPhi (Pall.map (fun t => (t.1, t.2 0))) R = parallelPhi (J.map (fun t => (t.1, ()))) R := by
      unfold parallelPhi
      refine Finset.inf'_congr (Finset.univ_nonempty) rfl fun S _ => ?_
      congr 1
      have hc := condEntropy_map_prodCongr ((Pall.map (fun t => (t.1, t.2 0))).map (fun t => ((fun l : S => t.1 l.1), t.2))) (Equiv.refl _) eZ0
      rw [← hc, ← hmap]
      congr 1
      simp only [InfoTheory.Bridge.map_comp_eq]
      rfl
    rw [h1, parallelPhi_unit_eq_const]
    congr 1; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have hH0 : condEntropy ((prodDist Pall n).map (fun w =>
        ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 0))) =
      shannonEntropy ((coupleAux Pr Qn).map fun t => t.1) := by
    rw [hHB_eq 0]
    let eFn : (Fin n → Z 0) ≃ (Fin n → Unit) := Equiv.arrowCongr (Equiv.refl (Fin n)) eZ0
    have hce1 := condEntropy_map_prodCongr ((prodDist J n).map (fun w =>
        ((fun l => B l (fun i => (w i).1 l)), fun i => extractZ (w i).2 0))) (Equiv.refl _) eFn
    rw [← hce1, condEntropy_fin_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
      hcouple_eq, InfoTheory.Bridge.map_comp_eq]
    rfl
  have hB0_1 := hB0.1
  have hB0_2 := hB0.2
  rw [hphi0, hH0] at hB0_1 hB0_2
  -- Coordinate-wise distance bound via dist_pi_lt_iff
  rw [dist_pi_lt_iff hε]
  intro idx
  refine Fin.cases ?_ ?_ idx
  · -- idx = 0 (X coordinate)
    let r1 : Fin (m + 2) := ⟨1, by omega⟩
    have hB1 := hB r1
    let eZ1 : Z r1 ≃ X := Equiv.cast (by dsimp only [Z, r1]; simp)
    have heZ1 : ∀ xy, eZ1 (extractZ xy r1) = xy.1 := fun xy => by
      dsimp only [eZ1, extractZ, r1]; simp only [Nat.one_ne_zero, ↓reduceDIte, Equiv.cast_apply, cast_cast, cast_eq]
    have hphi1 : parallelPhi (Pall.map (fun t => (t.1, t.2 r1))) R =
        parallelPhi (J.map (fun t => (t.1, t.2.1))) R := by
      unfold parallelPhi
      refine Finset.inf'_congr (Finset.univ_nonempty) rfl fun S _ => ?_
      congr 1
      have hc := condEntropy_map_prodCongr ((Pall.map (fun t => (t.1, t.2 r1))).map (fun t => ((fun l : S => t.1 l.1), t.2))) (Equiv.refl _) eZ1
      rw [← hc]; dsimp only [Pall]; simp only [InfoTheory.Bridge.map_comp_eq]
      congr 1
    have hH1 : condEntropy ((prodDist Pall n).map (fun w =>
          ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 r1))) =
        condEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.1))) := by
      rw [hHB_eq r1, hcouple_eq, InfoTheory.Bridge.map_comp_eq]
      let eFn : (Fin n → Z r1) ≃ (Fin n → X) := Equiv.arrowCongr (Equiv.refl (Fin n)) eZ1
      have hc := condEntropy_map_prodCongr ((prodDist J n).map (fun w =>
          ((fun l => B l (fun i => (w i).1 l)), fun i => extractZ (w i).2 r1))) (Equiv.refl _) eFn
      rw [← hc, InfoTheory.Bridge.map_comp_eq]; congr 1
    have hB1_1 := hB1.1
    have hB1_2 := hB1.2
    rw [hphi1, hH1] at hB1_1 hB1_2
    -- H(X^n | B*) = H(X^n) - H(B*) + H(B* | X^n)
    have hchain : condEntropy ((coupleAux Pr Qn).map (fun t => (t.2.1, t.1))) =
        shannonEntropy ((coupleAux Pr Qn).map (fun t => t.2.1)) -
        shannonEntropy ((coupleAux Pr Qn).map (fun t => t.1)) +
        condEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.1))) := by
      unfold condEntropy
      have hsw : ((coupleAux Pr Qn).map (fun t => (t.2.1, t.1))).map Prod.swap =
          (coupleAux Pr Qn).map (fun t => (t.1, t.2.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hsh : shannonEntropy ((coupleAux Pr Qn).map (fun t => (t.2.1, t.1))) =
          shannonEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.1))) := by
        rw [← hsw, shannonEntropy_swap]
      have hsnd1 : ((coupleAux Pr Qn).map (fun t => (t.2.1, t.1))).snd =
          (coupleAux Pr Qn).map (fun t => t.1) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hsnd2 : ((coupleAux Pr Qn).map (fun t => (t.1, t.2.1))).snd =
          (coupleAux Pr Qn).map (fun t => t.2.1) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsh, hsnd1, hsnd2]; ring
    have hHXn : shannonEntropy ((coupleAux Pr Qn).map (fun t => t.2.1)) = (n : ℝ) * sourceHX P := by
      have hmarg : (coupleAux Pr Qn).map (fun t => t.2.1) = prodDist P.fst n := by
        have h1 := coupleAux_marg Pr Qn
        have h2 : (coupleAux Pr Qn).map (fun t => t.2.1) = Pr.map Prod.fst := by
          calc (coupleAux Pr Qn).map (fun t => t.2.1)
              = ((coupleAux Pr Qn).map (fun t => (t.2.1, t.2.2))).map Prod.fst := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
            _ = Pr.map Prod.fst := by rw [h1]
        rw [h2]; dsimp only [Pr]
        rw [InfoTheory.Bridge.map_comp_eq, fst_eq_map, ← prodDist_map]
        rfl
      rw [hmarg, shannonEntropy_prodDist]; rfl
    change |parallelTuple P Q R 0 - v_n 0| < ε
    have hvn0 : v_n 0 = sourceHX P -
        shannonEntropy ((coupleAux Pr Qn).map (fun t => t.1)) / (n : ℝ) +
        condEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.1))) / (n : ℝ) := by
      dsimp only [v_n, singleAuxPoint]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.cases_zero]
      rw [hchain, hHXn]
      field_simp [hn_pos.ne']
    have hpar0 : parallelTuple P Q R 0 =
        sourceHX P - parallelPhiConst (J.map fun t => t.1) R +
        parallelPhi (J.map (fun t => (t.1, t.2.1))) R := by
      simp [parallelTuple, J]
    rw [hpar0, hvn0]
    have hdiff : (sourceHX P - parallelPhiConst (J.map fun t => t.1) R +
          parallelPhi (J.map (fun t => (t.1, t.2.1))) R) -
        (sourceHX P - shannonEntropy ((coupleAux Pr Qn).map (fun t => t.1)) / (n : ℝ) +
          condEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.1))) / (n : ℝ)) =
        (((n : ℝ) * parallelPhi (J.map (fun t => (t.1, t.2.1))) R -
            condEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.1)))) -
          ((n : ℝ) * parallelPhiConst (J.map fun t => t.1) R -
            shannonEntropy ((coupleAux Pr Qn).map (fun t => t.1)))) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    have hbound := (div_lt_iff₀ hn_pos).mp herr_lt
    rw [abs_lt]
    constructor <;> linarith [hB0_1, hB0_2, hB1_1, hB1_2]
  · -- idx = j.succ (Y_j coordinate)
    intro j
    have hBj := hB j.succ.succ
    let eZj : Z j.succ.succ ≃ Y j := Equiv.cast (by dsimp only [Z]; simp)
    have heZj : ∀ xy, eZj (extractZ xy j.succ.succ) = xy.2 j := fun xy => by
      dsimp only [eZj, extractZ]
      have h0 : ¬ (j.succ.succ.1 = 0) := by simp
      have h1 : ¬ (j.succ.succ.1 = 1) := by simp
      simp only [h0, h1, ↓reduceDIte, Equiv.cast_apply, cast_cast, cast_eq]; rfl
    have hphij : parallelPhi (Pall.map (fun t => (t.1, t.2 j.succ.succ))) R =
        parallelPhi (J.map (fun t => (t.1, t.2.2 j))) R := by
      unfold parallelPhi
      refine Finset.inf'_congr (Finset.univ_nonempty) rfl fun S _ => ?_
      congr 1
      have hc := condEntropy_map_prodCongr ((Pall.map (fun t => (t.1, t.2 j.succ.succ))).map (fun t => ((fun l : S => t.1 l.1), t.2))) (Equiv.refl _) eZj
      rw [← hc]; dsimp only [Pall]; simp only [InfoTheory.Bridge.map_comp_eq]
      congr 1
    have hHj : condEntropy ((prodDist Pall n).map (fun w =>
          ((fun l => B l (fun i => (w i).1 l)), fun i => (w i).2 j.succ.succ))) =
        condEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.2 j))) := by
      rw [hHB_eq j.succ.succ, hcouple_eq, InfoTheory.Bridge.map_comp_eq]
      let eFn : (Fin n → Z j.succ.succ) ≃ (Fin n → Y j) := Equiv.arrowCongr (Equiv.refl (Fin n)) eZj
      have hc := condEntropy_map_prodCongr ((prodDist J n).map (fun w =>
          ((fun l => B l (fun i => (w i).1 l)), fun i => extractZ (w i).2 j.succ.succ))) (Equiv.refl _) eFn
      rw [← hc, InfoTheory.Bridge.map_comp_eq]; congr 1
    have hBj_1 := hBj.1
    have hBj_2 := hBj.2
    rw [hphij, hHj] at hBj_1 hBj_2
    have hchain : condEntropy ((coupleAux Pr Qn).map (fun t => (t.2.2 j, t.1))) =
        shannonEntropy ((coupleAux Pr Qn).map (fun t => t.2.2 j)) -
        shannonEntropy ((coupleAux Pr Qn).map (fun t => t.1)) +
        condEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.2 j))) := by
      unfold condEntropy
      have hsw : ((coupleAux Pr Qn).map (fun t => (t.2.2 j, t.1))).map Prod.swap =
          (coupleAux Pr Qn).map (fun t => (t.1, t.2.2 j)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hsh : shannonEntropy ((coupleAux Pr Qn).map (fun t => (t.2.2 j, t.1))) =
          shannonEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.2 j))) := by
        rw [← hsw, shannonEntropy_swap]
      have hsnd1 : ((coupleAux Pr Qn).map (fun t => (t.2.2 j, t.1))).snd =
          (coupleAux Pr Qn).map (fun t => t.1) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hsnd2 : ((coupleAux Pr Qn).map (fun t => (t.1, t.2.2 j))).snd =
          (coupleAux Pr Qn).map (fun t => t.2.2 j) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsh, hsnd1, hsnd2]; ring
    have hHYn : shannonEntropy ((coupleAux Pr Qn).map (fun t => t.2.2 j)) = (n : ℝ) * sourceHY P j := by
      have hmarg : (coupleAux Pr Qn).map (fun t => t.2.2 j) = prodDist (P.map (fun t => t.2 j)) n := by
        have h1 := coupleAux_marg Pr Qn
        have h2 : (coupleAux Pr Qn).map (fun t => t.2.2 j) = Pr.map (fun t => t.2 j) := by
          calc (coupleAux Pr Qn).map (fun t => t.2.2 j)
              = ((coupleAux Pr Qn).map (fun t => (t.2.1, t.2.2))).map (fun xy => xy.2 j) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
            _ = Pr.map (fun t => t.2 j) := by rw [h1]
        rw [h2]
        dsimp only [Pr]
        rw [InfoTheory.Bridge.map_comp_eq, ← prodDist_map]
        rfl
      rw [hmarg, shannonEntropy_prodDist]; rfl
    change |parallelTuple P Q R j.succ - v_n j.succ| < ε
    have hvnj : v_n j.succ = sourceHY P j -
        shannonEntropy ((coupleAux Pr Qn).map (fun t => t.1)) / (n : ℝ) +
        condEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.2 j))) / (n : ℝ) := by
      dsimp only [v_n, singleAuxPoint]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.cases_succ]
      rw [hchain, hHYn]
      field_simp [hn_pos.ne']
    have hparj : parallelTuple P Q R j.succ =
        sourceHY P j - parallelPhiConst (J.map fun t => t.1) R +
        parallelPhi (J.map (fun t => (t.1, t.2.2 j))) R := by
      simp [parallelTuple, J]
    rw [hparj, hvnj]
    have hdiff : (sourceHY P j - parallelPhiConst (J.map fun t => t.1) R +
          parallelPhi (J.map (fun t => (t.1, t.2.2 j))) R) -
        (sourceHY P j - shannonEntropy ((coupleAux Pr Qn).map (fun t => t.1)) / (n : ℝ) +
          condEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.2 j))) / (n : ℝ)) =
        (((n : ℝ) * parallelPhi (J.map (fun t => (t.1, t.2.2 j))) R -
            condEntropy ((coupleAux Pr Qn).map (fun t => (t.1, t.2.2 j)))) -
          ((n : ℝ) * parallelPhiConst (J.map fun t => t.1) R -
            shannonEntropy ((coupleAux Pr Qn).map (fun t => t.1)))) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    have hbound := (div_lt_iff₀ hn_pos).mp herr_lt
    rw [abs_lt]
    constructor <;> linarith [hB0_1, hB0_2, hBj_1, hBj_2]

/-- **Theorem 2(a) (`thm:parallel`)**: `clconv RparStoch(P) ⊆ E(P)`. -/
theorem RparStoch_clconv_subset_kSourceRegion {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    closure (convexHull ℝ (RparStoch P)) ⊆ kSourceRegion P := by
  have hsub : RparStoch P ⊆ kSourceRegion P := by
    rintro _ ⟨d, _, V, _, Q, R, hR, rfl⟩
    exact parallelTuple_mem_kSourceRegion P Q R hR
  have hconv : convexHull ℝ (RparStoch P) ⊆ kSourceRegion P :=
    convexHull_min hsub (kSourceRegion_convex P)
  exact closure_minimal hconv isClosed_closure

/-! ### Part (b): Exact subsumption of nested chains `Rm P r ⊆ RparStoch P` (Theorem 2(b)) -/

/-- Conditional entropy `H(A | B) = H(A, B) - H(B)` when `A` is a function of `C` and `C` is
    equivalent to `(A, ...)` — specifically, if `f` is a deterministic function of `a`,
    then `H(a, f a | z) = H(a | z)`. -/
lemma condEntropy_pair_det_left {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × γ)) (f : α → β) :
    condEntropy (P.map (fun t => ((t.1, f t.1), t.2))) = condEntropy P := by
  let g : α → α × β := fun a => (a, f a)
  have hg : Function.Injective g := fun a₁ a₂ h => (Prod.mk.inj h).1
  unfold condEntropy
  have hjoint : shannonEntropy (P.map (fun t => ((t.1, f t.1), t.2))) = shannonEntropy P :=
    InfoTheory.Bridge.shannonEntropy_map_injective P (fun t₁ t₂ h =>
      Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
  have hsnd : (P.map (fun t => ((t.1, f t.1), t.2))).snd = P.snd := by
    rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hjoint, hsnd]

/-- Extract a reverse channel `Q : Channel X U` from a joint distribution `J : ProbDist (U × X × Y)`
    satisfying `IsMarkovChain J` and `J.map (fun t => (t.2.1, t.2.2)) = P`. -/
lemma exists_channel_of_markov {m : ℕ} {X U : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype U] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    (J : ProbDist (U × X × (∀ j : Fin m, Y j)))
    (hmarg : J.map (fun t => (t.2.1, t.2.2)) = P)
    (hmarkov : IsMarkovChain J) :
    ∃ Q : Channel X U, coupleAux P Q = J := by
  classical
  haveI : Nonempty U := by
    by_contra hne
    haveI : IsEmpty U := not_nonempty_iff.mp hne
    have h0 : ∑ t : U × X × (∀ j : Fin m, Y j), J.pmf t = 0 :=
      Finset.sum_eq_zero fun t _ => isEmptyElim t.1
    linarith [J.sum_one]
  let u₀ : U := Classical.arbitrary U
  let Jux : ProbDist (U × X) := J.map (fun t => (t.1, t.2.1))
  let Q : Channel X U := fun x =>
    if hx : 0 < Jux.snd.pmf x then
      { pmf := fun u => Jux.pmf (u, x) / Jux.snd.pmf x
        nonneg := fun u => div_nonneg (Jux.nonneg _) hx.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hx.ne']
          rfl }
    else pointMass u₀
  refine ⟨Q, ?_⟩
  apply ProbDist.ext_pmf
  funext ⟨u, x, y⟩
  let Jsw : ProbDist (U × (∀ j : Fin m, Y j) × X) := J.map (fun t => (t.1, t.2.2, t.2.1))
  have hci : Jsw = InfoTheory.Bridge.condIndepDist Jsw :=
    (InfoTheory.Bridge.condMutualInfo_eq_zero_iff Jsw).mp hmarkov
  have hJsw_pmf : Jsw.pmf (u, y, x) = J.pmf (u, x, y) := by
    dsimp only [Jsw, ProbDist.map]
    rw [Finset.sum_eq_single (u, x, y)]
    · simp
    · intro t _ hne
      rw [if_neg]; intro heq
      exact hne (Prod.ext (Prod.mk.inj heq).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj heq).2).2 (Prod.mk.inj (Prod.mk.inj heq).2).1))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJ_val : J.pmf (u, x, y) = (InfoTheory.Bridge.condIndepDist Jsw).pmf (u, y, x) := by
    rw [← hJsw_pmf, ← hci]
  have hP_xy : P.pmf (x, y) = ∑ u' : U, J.pmf (u', x, y) := by
    rw [← hmarg]; simp [ProbDist.map, Fintype.sum_prod_type]
  have hJux_snd : Jux.snd.pmf x = ∑ u' : U, ∑ y' : ∀ j, Y j, J.pmf (u', x, y') := by
    change ∑ u' : U, Jux.pmf (u', x) = _
    refine Finset.sum_congr rfl fun u' _ => ?_
    dsimp only [Jux]; simp only [ProbDist.map]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u']
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun y' _ => by simp
      · intro x' _ hx'; exact Finset.sum_eq_zero fun y' _ => by simp [hx']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u'' _ hu''; exact Finset.sum_eq_zero fun xy _ => by simp [hu'']
    · intro h; exact absurd (Finset.mem_univ _) h
  change P.pmf (x, y) * (Q x).pmf u = J.pmf (u, x, y)
  rw [hJ_val]
  unfold InfoTheory.Bridge.condIndepDist
  simp only
  have hpZ : (Jsw.map (fun t => t.2.2)).pmf x = Jux.snd.pmf x := by
    dsimp only [Jsw, Jux]; rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
  have hpXZ : (Jsw.map (fun t => (t.1, t.2.2))).pmf (u, x) = Jux.pmf (u, x) := by
    dsimp only [Jsw, Jux]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have hpYZ : (Jsw.map (fun t => (t.2.1, t.2.2))).pmf (y, x) = P.pmf (x, y) := by
    dsimp only [Jsw]; rw [InfoTheory.Bridge.map_comp_eq, ← hmarg]
    dsimp only [ProbDist.map]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (t.2.2, t.2.1) = (y, x)
    · have h' : (t.2.1, t.2.2) = (x, y) := Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      simp [h, h']
    · have h' : (t.2.1, t.2.2) ≠ (x, y) := fun hh => h (Prod.ext (Prod.mk.inj hh).2 (Prod.mk.inj hh).1)
      simp [h, h']
  by_cases hx : 0 < Jux.snd.pmf x
  · have hxne : (Jsw.map (fun t => t.2.2)).pmf x ≠ 0 := by rw [hpZ]; exact hx.ne'
    dsimp only [Q]
    rw [dif_pos hx, if_neg hxne, hpZ, hpXZ, hpYZ]
    ring
  · have hx0 : Jux.snd.pmf x = 0 := le_antisymm (not_lt.mp hx) (Jux.snd.nonneg x)
    have hP0 : P.pmf (x, y) = 0 := by
      have hle : P.pmf (x, y) ≤ Jux.snd.pmf x := by
        rw [hP_xy, hJux_snd]
        exact Finset.sum_le_sum fun u' _ =>
          Finset.single_le_sum (fun y' _ => J.nonneg (u', x, y')) (Finset.mem_univ y)
      linarith [P.nonneg (x, y)]
    rw [hP0, zero_mul, hpZ, if_pos hx0]

set_option maxHeartbeats 800000 in
/-- In a `NestedChain P r`, the prefix `(U_1, ..., U_s)` and stage `U_s` satisfy
    `H(U_1, ..., U_s) = ∑_{l < s} H(U_{l+1} | U_l)` and
    `I((U_1, ..., U_s); Z) = I(U_s; Z)` for every `Z` with `(U_1, ..., U_r) - X - Z`. -/
lemma nestedChain_prefix_info {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    {P : ProbDist (X × (∀ j : Fin m, Y j))} {r : ℕ}
    (C : NestedChain P r) :
    -- (1) For every l : Fin (r + 1), H(U_{l+1} | U_l) ≥ stageStepInfo l
    (∀ l : Fin (r + 1),
      C.stageStepInfo l ≤
        condEntropy (C.joint.map (fun t => (C.stageVal l.succ t, C.stageVal l.castSucc t)))) ∧
    -- (2) For every s : Fin (r + 2), H(prefix s) = ∑_{l : Fin (r+1), l.1 < s.1} H(U_{l+1} | U_l)
    (∀ s : Fin (r + 2),
      shannonEntropy (C.joint.map (fun t =>
        (fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t))) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1),
        condEntropy (C.joint.map (fun t => (C.stageVal l.succ t, C.stageVal l.castSucc t)))) ∧
    -- (3) For any Z = f(X, Y) with (U_1,...,U_r) - X - Z, I(prefix s; Z) = I(U_s; Z)
    (∀ {Ω : Type} [Fintype Ω] (f : X × (∀ j : Fin m, Y j) → Ω) (s : Fin (r + 2)),
      mutualInfo (C.joint.map (fun t =>
        ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f (t.2.1, t.2.2)))) =
      mutualInfo (C.joint.map (fun t => (C.stageVal s t, f (t.2.1, t.2.2))))) := by
  classical
  -- Part (1): stageStepInfo l = I(X; U_{l+1} | U_l) = H(U_{l+1} | U_l) - H(U_{l+1} | X, U_l) ≤ H(U_{l+1} | U_l)
  have hpart1 : ∀ l : Fin (r + 1),
      C.stageStepInfo l ≤
        condEntropy (C.joint.map (fun t => (C.stageVal l.succ t, C.stageVal l.castSucc t))) := by
    intro l
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub',
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    exact sub_le_self _ (condEntropy_nonneg _)
  -- Helper: split prefix of length k+1 into (prefix of length k, stageVal (k+1))
  let splitPref : ∀ (k : Fin (r + 1)),
      (∀ i : {i : Fin (r + 1) // i.1 < k.succ.1}, C.stageType i.1.succ) ≃
      ((∀ i : {i : Fin (r + 1) // i.1 < k.castSucc.1}, C.stageType i.1.succ) × C.stageType k.succ) := fun k =>
    { toFun := fun g => (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩, g ⟨k, Nat.lt_succ_self k.1⟩)
      invFun := fun p i =>
        if h : i.1.1 < k.1 then p.1 ⟨i.1, h⟩
        else (show C.stageType k.succ = C.stageType i.1.succ by
          congr 1; apply Fin.ext; simp only [Fin.val_succ]; have hi := i.2; simp only [Fin.val_succ] at hi; omega) ▸ p.2
      left_inv := fun g => by
        funext ⟨i, hi⟩; dsimp only; split_ifs with h
        · rfl
        · have hik : k = i := Fin.ext (by simp only [Fin.val_succ] at hi; omega)
          subst hik; rfl
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) ?_
        · dsimp only; simp only [Fin.val_castSucc] at hi; rw [dif_pos hi]
        · dsimp only; rw [dif_neg (lt_irrefl k.1)] }
  -- Helper: for s : Fin (r + 2) with 1 ≤ s.1 ≤ r, stageType s ≃ C.U ⟨s.1 - 1, _⟩
  let stageCastU : ∀ (s : Fin (r + 2)) (hs0 : s.1 ≠ 0) (hsr : s.1 ≤ r),
      C.stageType s ≃ C.U ⟨s.1 - 1, by omega⟩ := fun s hs0 hsr =>
    Equiv.cast (by unfold NestedChain.stageType; rw [dif_neg hs0, dif_pos hsr])
  let stageCastX : ∀ (s : Fin (r + 2)) (hs : s.1 = r + 1), C.stageType s ≃ X := fun s hs =>
    Equiv.cast (by unfold NestedChain.stageType; rw [dif_neg (by omega), dif_neg (by omega)])
  -- Helper: extract C.stageVal s t from C.joint's first coordinate (when s ≤ r) or X (when s = r + 1)
  have hstage_eq_U : ∀ (s : Fin (r + 2)) (hs0 : s.1 ≠ 0) (hsr : s.1 ≤ r) (t : (∀ j : Fin r, C.U j) × X × (∀ j : Fin m, Y j)),
      stageCastU s hs0 hsr (C.stageVal s t) = t.1 ⟨s.1 - 1, by omega⟩ := by
    intro s hs0 hsr t
    dsimp only [stageCastU, Equiv.cast_apply, NestedChain.stageVal]
    simp only [hs0, hsr, ↓reduceDIte, id_eq]
    exact cast_eq_iff_heq.mpr ((heq_of_mpr _ _).trans (heq_of_mpr _ _))
  have hstage_eq_X : ∀ (s : Fin (r + 2)) (hs : s.1 = r + 1) (t : (∀ j : Fin r, C.U j) × X × (∀ j : Fin m, Y j)),
      stageCastX s hs (C.stageVal s t) = t.2.1 := by
    intro s hs t
    dsimp only [stageCastX, Equiv.cast_apply, NestedChain.stageVal]
    have h1 : ¬ s.1 = 0 := by omega
    have h2 : ¬ s.1 ≤ r := by omega
    simp only [h1, h2, ↓reduceDIte, id_eq]
    exact cast_eq_iff_heq.mpr ((heq_of_mpr _ _).trans (heq_of_mpr _ _))
  have hstage_heq : ∀ {s₁ s₂ : Fin (r + 2)} (h : s₁ = s₂) (t), HEq (C.stageVal s₁ t) (C.stageVal s₂ t) := by
    intro s₁ s₂ h t; subst h; rfl
  -- Key Markov property for prefix: for every l : Fin (r + 1),
  -- I(pref l.castSucc; stageVal l.succ | stageVal l.castSucc) = 0, i.e., H(U_{l+1} | pref l) = H(U_{l+1} | U_l)!
  have hchain_step : ∀ l : Fin (r + 1),
      condEntropy (C.joint.map (fun t =>
        (C.stageVal l.succ t, fun i : {i : Fin (r + 1) // i.1 < l.castSucc.1} => C.stageVal i.1.succ t))) =
      condEntropy (C.joint.map (fun t => (C.stageVal l.succ t, C.stageVal l.castSucc t))) := by
    intro l
    by_cases hl0 : l.1 = 0
    · -- Both conditioning variables are subsingletons!
      let eU : C.stageType l.castSucc ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp [hl0])
      let e0 : (∀ i : {i : Fin (r + 1) // i.1 < l.castSucc.1}, C.stageType i.1.succ) ≃ C.stageType l.castSucc :=
        { toFun := fun _ => eU.symm ()
          invFun := fun _ ⟨i, hi⟩ => absurd (by simp [hl0] at hi : False) id
          left_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hl0] at hi
          right_inv := fun u => eU.injective (Subsingleton.elim _ _) }
      have h1 := condEntropy_map_prodCongr
        (C.joint.map (fun t => (C.stageVal l.succ t, fun i : {i : Fin (r + 1) // i.1 < l.castSucc.1} => C.stageVal i.1.succ t)))
        (Equiv.refl _) e0
      rw [InfoTheory.Bridge.map_comp_eq] at h1
      rw [← h1]; congr 1; congr 1; funext t
      refine Prod.ext rfl (eU.injective (Subsingleton.elim _ _))
    · -- l.1 ≥ 1: let s₀ : Fin r := ⟨l.1 - 1, _⟩, l.castSucc = ⟨l.1, _⟩ has stageVal = t.1 s₀!
      let lprev : Fin (r + 1) := ⟨l.1 - 1, by omega⟩
      have hlp_succ : lprev.succ = l.castSucc := by ext; simp [lprev]; omega
      let s₀ : Fin r := ⟨l.1 - 1, by omega⟩
      -- Rewrite pref l.castSucc via splitPref lprev as (pref lprev.castSucc, U_l)!
      let eIdx : {i : Fin (r + 1) // i.1 < l.castSucc.1} ≃ {i : Fin (r + 1) // i.1 < lprev.succ.1} :=
        { toFun := fun i => ⟨i.1, by rw [hlp_succ]; exact i.2⟩
          invFun := fun i => ⟨i.1, by rw [← hlp_succ]; exact i.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      let eP : (∀ i : {i : Fin (r + 1) // i.1 < l.castSucc.1}, C.stageType i.1.succ) ≃
          ((∀ i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1}, C.stageType i.1.succ) × C.stageType l.castSucc) :=
        { toFun := fun g => (fun i => g ⟨i.1, by dsimp only [lprev] at i; simp only [Fin.val_castSucc] at i ⊢; omega⟩,
            (Equiv.cast (by rw [hlp_succ])) (g ⟨lprev, by simp only [Fin.val_castSucc, lprev]; omega⟩))
          invFun := fun p i =>
            if h : i.1.1 < lprev.1 then p.1 ⟨i.1, h⟩
            else (show C.stageType l.castSucc = C.stageType i.1.succ by
              congr 1; apply Fin.ext; simp only [Fin.val_succ, Fin.val_castSucc]; have hi := i.2; simp only [Fin.val_castSucc] at hi; dsimp only [lprev] at h; omega) ▸ p.2
          left_inv := fun g => by
            funext ⟨i, hi⟩; dsimp only; split_ifs with h
            · rfl
            · have hik : i = lprev := Fin.ext (by simp only [Fin.val_castSucc] at hi; dsimp only [lprev] at h ⊢; omega)
              subst hik; rw [eqRec_eq_cast, Equiv.cast_apply, cast_cast, cast_eq]
          right_inv := fun ⟨a, b⟩ => by
            refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) ?_
            · dsimp only; simp only [Fin.val_castSucc] at hi; rw [dif_pos hi]
            · dsimp only; rw [dif_neg (lt_irrefl lprev.1), Equiv.cast_apply, eqRec_eq_cast, cast_cast, cast_eq] }
      have hce_split : condEntropy (C.joint.map (fun t =>
            (C.stageVal l.succ t, fun i : {i : Fin (r + 1) // i.1 < l.castSucc.1} => C.stageVal i.1.succ t))) =
          condEntropy (C.joint.map (fun t =>
            (C.stageVal l.succ t,
             ((fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t), C.stageVal l.castSucc t)))) := by
        have h1 := condEntropy_map_prodCongr
          (C.joint.map (fun t => (C.stageVal l.succ t, fun i : {i : Fin (r + 1) // i.1 < l.castSucc.1} => C.stageVal i.1.succ t)))
          (Equiv.refl _) eP
        rw [InfoTheory.Bridge.map_comp_eq] at h1
        rw [← h1]; congr 1; congr 1; funext t
        refine Prod.ext rfl (Prod.ext (funext fun ⟨i, hi⟩ => rfl) ?_)
        dsimp only [eP, Equiv.cast_apply]; exact cast_eq_iff_heq.mpr (hstage_heq hlp_succ t)
      rw [hce_split]
      -- Show I(U_{l+1}; pref lprev.castSucc | U_l) = 0 from C.markovStep s₀!
      have hcmi0 : condMutualInfo (C.joint.map (fun t =>
          (C.stageVal l.succ t,
           (fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t),
           C.stageVal l.castSucc t))) = 0 := by
        apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
        -- Map C.markovStep s₀: fst = {k < s₀}, snd = ({k > s₀}, X), cond = t.1 s₀!
        have hm := C.markovStep s₀
        unfold IsMarkovChain at hm
        rw [InfoTheory.Bridge.map_comp_eq] at hm
        -- Project fst to pref lprev.castSucc, snd to stageVal l.succ, and transport cond via (stageCastU l.castSucc).symm!
        let fPrev : (∀ k : {k : Fin r // k.1 < s₀.1}, C.U k.1) →
            (∀ i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1}, C.stageType i.1.succ) := fun g i =>
          (stageCastU i.1.succ (by simp) (by have hi := i.2; simp only [Fin.val_castSucc, Fin.val_succ, lprev] at hi ⊢; omega)).symm
            (g ⟨⟨i.1.succ.1 - 1, by have hi := i.2; simp only [Fin.val_castSucc, Fin.val_succ, lprev] at hi ⊢; omega⟩,
                by have hi := i.2; simp only [Fin.val_castSucc, Fin.val_succ, lprev, s₀] at hi ⊢; omega⟩)
        let fNext : ((∀ k : {k : Fin r // s₀.1 < k.1}, C.U k.1) × X) → C.stageType l.succ := fun p =>
          if hlr : l.succ.1 ≤ r then
            (stageCastU l.succ (by simp) hlr).symm (p.1 ⟨⟨l.succ.1 - 1, by simp only [Fin.val_succ] at hlr ⊢; omega⟩, by simp only [Fin.val_succ, s₀]; omega⟩)
          else
            (stageCastX l.succ (by simp only [Fin.val_succ] at hlr ⊢; omega)).symm p.2
        have hle1 := condMutualInfo_map_fst_le'
          (C.joint.map (fun t =>
            ((fun k : {k : Fin r // k.1 < s₀.1} => t.1 k.1),
             ((fun k : {k : Fin r // s₀.1 < k.1} => t.1 k.1), t.2.1),
             t.1 s₀))) fPrev
        have hle2 := condMutualInfo_map_snd_le'
          ((C.joint.map (fun t =>
            ((fun k : {k : Fin r // k.1 < s₀.1} => t.1 k.1),
             ((fun k : {k : Fin r // s₀.1 < k.1} => t.1 k.1), t.2.1),
             t.1 s₀))).map (fun q => (fPrev q.1, q.2.1, q.2.2))) fNext
        have hle : condMutualInfo (C.joint.map (fun t =>
            (fPrev (fun k : {k : Fin r // k.1 < s₀.1} => t.1 k.1),
             fNext ((fun k : {k : Fin r // s₀.1 < k.1} => t.1 k.1), t.2.1),
             t.1 s₀))) ≤ 0 := by
          let M0 := C.joint.map (fun t =>
            ((fun k : {k : Fin r // k.1 < s₀.1} => t.1 k.1),
             ((fun k : {k : Fin r // s₀.1 < k.1} => t.1 k.1), t.2.1), t.1 s₀))
          have hm0 : condMutualInfo M0 = 0 := hm
          have h1 : condMutualInfo (M0.map (fun q => (fPrev q.1, q.2.1, q.2.2))) ≤ condMutualInfo M0 :=
            condMutualInfo_map_fst_le' M0 fPrev
          have h2 : condMutualInfo ((M0.map (fun q => (fPrev q.1, q.2.1, q.2.2))).map (fun q => (q.1, fNext q.2.1, q.2.2))) ≤
              condMutualInfo (M0.map (fun q => (fPrev q.1, q.2.1, q.2.2))) :=
            condMutualInfo_map_snd_le' _ fNext
          have h3 : (M0.map (fun q => (fPrev q.1, q.2.1, q.2.2))).map (fun q => (q.1, fNext q.2.1, q.2.2)) =
              C.joint.map (fun t =>
                (fPrev (fun k : {k : Fin r // k.1 < s₀.1} => t.1 k.1),
                 fNext ((fun k : {k : Fin r // s₀.1 < k.1} => t.1 k.1), t.2.1), t.1 s₀)) := by
            dsimp only [M0]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [← h3]; exact le_trans h2 (le_trans h1 hm0.le)
        -- Match fPrev, fNext, t.1 s₀ with pref, stageVal l.succ, stageVal l.castSucc (up to stageCastU)!
        have hfPrev_eq : ∀ t, fPrev (fun k : {k : Fin r // k.1 < s₀.1} => t.1 k.1) =
            (fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t) := fun t => by
          funext ⟨i, hi⟩; dsimp only [fPrev]
          have hsr_i : i.succ.1 ≤ r := by simp only [Fin.val_castSucc, Fin.val_succ, lprev] at hi ⊢; omega
          rw [← hstage_eq_U i.succ (by simp) hsr_i t]
          exact (stageCastU i.succ (by simp) hsr_i).symm_apply_apply _
        have hfNext_eq : ∀ t, fNext ((fun k : {k : Fin r // s₀.1 < k.1} => t.1 k.1), t.2.1) = C.stageVal l.succ t := fun t => by
          dsimp only [fNext]; split_ifs with hlr
          · rw [← hstage_eq_U l.succ (by simp) hlr t]; exact (stageCastU l.succ (by simp) hlr).symm_apply_apply _
          · have hlx : l.succ.1 = r + 1 := by simp only [Fin.val_succ] at hlr ⊢; omega
            rw [← hstage_eq_X l.succ hlx t]; exact (stageCastX l.succ hlx).symm_apply_apply _
        have hcond_eq : ∀ t, t.1 s₀ = stageCastU l.castSucc hl0 (by simp only [Fin.val_castSucc]; omega) (C.stageVal l.castSucc t) := fun t =>
          (hstage_eq_U l.castSucc hl0 (by simp only [Fin.val_castSucc]; omega) t).symm
        -- Swap fst/snd and strip stageCastU on conditioning var
        have hmap_sw : (C.joint.map (fun t =>
              (C.stageVal l.succ t, (fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t), C.stageVal l.castSucc t))).map
            (fun t => (t.2.1, t.1, t.2.2)) =
            C.joint.map (fun t =>
              ((fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t),
               C.stageVal l.succ t, C.stageVal l.castSucc t)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [condMutualInfo_comm', hmap_sw]
        have heq_cmi : condMutualInfo (C.joint.map (fun t =>
              ((fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t),
               C.stageVal l.succ t, C.stageVal l.castSucc t))) =
            condMutualInfo (C.joint.map (fun t =>
              (fPrev (fun k : {k : Fin r // k.1 < s₀.1} => t.1 k.1),
               fNext ((fun k : {k : Fin r // s₀.1 < k.1} => t.1 k.1), t.2.1),
               t.1 s₀))) := by
          simp_rw [hfPrev_eq, hfNext_eq, hcond_eq]
          rw [condMutualInfo_eq_condEntropy_sub', condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          have h1 := condEntropy_map_prodCongr
            (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t), C.stageVal l.castSucc t)))
            (Equiv.refl _) (stageCastU l.castSucc hl0 (by simp only [Fin.val_castSucc]; omega))
          have h2 := condEntropy_map_prodCongr
            (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t),
              (C.stageVal l.succ t, C.stageVal l.castSucc t))))
            (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (stageCastU l.castSucc hl0 (by simp only [Fin.val_castSucc]; omega)))
          rw [InfoTheory.Bridge.map_comp_eq] at h1 h2
          have h1' : condEntropy (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t), stageCastU l.castSucc hl0 (by simp only [Fin.val_castSucc]; omega) (C.stageVal l.castSucc t)))) =
              condEntropy (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t), C.stageVal l.castSucc t))) := h1
          have h2' : condEntropy (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t), (C.stageVal l.succ t, stageCastU l.castSucc hl0 (by simp only [Fin.val_castSucc]; omega) (C.stageVal l.castSucc t))))) =
              condEntropy (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < lprev.castSucc.1} => C.stageVal i.1.succ t), (C.stageVal l.succ t, C.stageVal l.castSucc t)))) := h2
          dsimp only [Function.comp_def] at h1' h2' ⊢
          rw [h1', h2']
        exact heq_cmi.le.trans hle
      rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hcmi0
      dsimp only [Function.comp_def] at hcmi0
      linarith
  -- Part (2): induction on s.1 using condEntropy_chain_rule and hchain_step!
  have hpart2 : ∀ s : Fin (r + 2),
      shannonEntropy (C.joint.map (fun t =>
        (fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t))) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1),
        condEntropy (C.joint.map (fun t => (C.stageVal l.succ t, C.stageVal l.castSucc t))) := by
    intro ⟨s, hs⟩
    induction s with
    | zero =>
      have hempty : Finset.univ.filter (fun l : Fin (r + 1) => l.1 < 0) = ∅ := by ext l; simp
      rw [hempty, Finset.sum_empty]
      apply le_antisymm _ (shannonEntropy_nonneg _)
      haveI : Unique (∀ k : {k : Fin (r + 1) // k.1 < 0}, C.stageType k.1.succ) :=
        ⟨⟨fun ⟨k, hk⟩ => absurd hk (Nat.not_lt_zero _)⟩, fun g => funext fun ⟨k, hk⟩ => absurd hk (Nat.not_lt_zero _)⟩
      calc _ ≤ log2 (Fintype.card (∀ k : {k : Fin (r + 1) // k.1 < 0}, C.stageType k.1.succ) : ℝ) := shannonEntropy_le_log2_card _
        _ = 0 := by rw [Fintype.card_unique]; simp [log2]
    | succ s ih =>
      let k : Fin (r + 1) := ⟨s, by omega⟩
      have hfilt : Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s + 1) =
          insert k (Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k]; omega
      have hnotmem : k ∉ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s) := by simp [k]
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (by omega)]
      -- Use splitPref k + shannonEntropy_map_injective + condEntropy_chain_rule + hchain_step k!
      have hbij : shannonEntropy (C.joint.map (fun t =>
            (fun i : {i : Fin (r + 1) // i.1 < s + 1} => C.stageVal i.1.succ t))) =
          shannonEntropy (C.joint.map (fun t =>
            (C.stageVal k.succ t, fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t))) := by
        have h1 := InfoTheory.Bridge.shannonEntropy_map_injective
          (C.joint.map (fun t => (fun i : {i : Fin (r + 1) // i.1 < k.succ.1} => C.stageVal i.1.succ t)))
          ((splitPref k).trans (Equiv.prodComm _ _)).injective
        rw [InfoTheory.Bridge.map_comp_eq] at h1
        exact h1.symm
      rw [hbij]
      have hcr : shannonEntropy (C.joint.map (fun t =>
          (C.stageVal k.succ t, fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t))) =
          shannonEntropy (C.joint.map (fun t =>
          (C.stageVal k.succ t, fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t))).snd +
          condEntropy (C.joint.map (fun t =>
          (C.stageVal k.succ t, fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t))) := by
        unfold condEntropy; ring
      have hsnd : (C.joint.map (fun t =>
          (C.stageVal k.succ t, fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t))).snd =
          C.joint.map (fun t => fun i : {i : Fin (r + 1) // i.1 < s} => C.stageVal i.1.succ t) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsnd] at hcr
      rw [← hchain_step k]; linarith
  -- Part (3): I(prefix s; f(X, Y)) = I(U_s; f(X, Y))!
  have hpart3 : ∀ {Ω : Type} [Fintype Ω] (f : X × (∀ j : Fin m, Y j) → Ω) (s : Fin (r + 2)),
      mutualInfo (C.joint.map (fun t =>
        ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f (t.2.1, t.2.2)))) =
      mutualInfo (C.joint.map (fun t => (C.stageVal s t, f (t.2.1, t.2.2)))) := by
    intro Ω _ f s
    by_cases hs0 : s.1 = 0
    · -- Both prefix 0 and stageVal 0 are subsingletons, so both MIs = 0!
      have h0_pref : mutualInfo (C.joint.map (fun t =>
          ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f (t.2.1, t.2.2)))) = 0 := by
        apply le_antisymm _ (InfoTheory.Bridge.mutualInfo_nonneg _)
        rw [mutualInfo_eq_shannon_sub_cond']
        haveI : Unique (∀ k : {k : Fin (r + 1) // k.1 < s.1}, C.stageType k.1.succ) :=
          ⟨⟨fun ⟨k, hk⟩ => by omega⟩, fun g => funext fun ⟨k, hk⟩ => by omega⟩
        have hle : shannonEntropy (C.joint.map (fun t =>
            ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f (t.2.1, t.2.2)))).fst ≤ 0 := by
          calc _ ≤ log2 (Fintype.card (∀ k : {k : Fin (r + 1) // k.1 < s.1}, C.stageType k.1.succ) : ℝ) := shannonEntropy_le_log2_card _
            _ = 0 := by rw [Fintype.card_unique]; simp [log2]
        linarith [condEntropy_nonneg (C.joint.map (fun t =>
          ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f (t.2.1, t.2.2))))]
      have h0_st : mutualInfo (C.joint.map (fun t => (C.stageVal s t, f (t.2.1, t.2.2)))) = 0 := by
        apply le_antisymm _ (InfoTheory.Bridge.mutualInfo_nonneg _)
        rw [mutualInfo_eq_shannon_sub_cond']
        have hU : C.stageType s = Unit := by unfold NestedChain.stageType; simp [hs0]
        let eU : C.stageType s ≃ Unit := Equiv.cast hU
        haveI : Unique (C.stageType s) := ⟨⟨eU.symm ()⟩, fun u => eU.injective (Subsingleton.elim _ _)⟩
        have hcard : Fintype.card (C.stageType s) = 1 := @Fintype.card_unique (C.stageType s) _ _
        have hle : shannonEntropy (C.joint.map (fun t => (C.stageVal s t, f (t.2.1, t.2.2)))).fst ≤ 0 := by
          calc _ ≤ log2 (Fintype.card (C.stageType s) : ℝ) := shannonEntropy_le_log2_card _
            _ = 0 := by rw [hcard]; simp [log2]
        linarith [condEntropy_nonneg (C.joint.map (fun t => (C.stageVal s t, f (t.2.1, t.2.2))))]
      rw [h0_pref, h0_st]
    · -- s.1 ≥ 1: let k : Fin (r + 1) := ⟨s.1 - 1, _⟩ so k.succ = s, and pref s ≃ (pref k.castSucc, U_s)!
      let k : Fin (r + 1) := ⟨s.1 - 1, by omega⟩
      have hks : k.succ = s := by ext; simp [k]; omega
      let eP : (∀ i : {i : Fin (r + 1) // i.1 < s.1}, C.stageType i.1.succ) ≃
          ((∀ i : {i : Fin (r + 1) // i.1 < k.castSucc.1}, C.stageType i.1.succ) × C.stageType s) :=
        { toFun := fun g => (fun i => g ⟨i.1, by dsimp only [k] at i; simp only [Fin.val_castSucc] at i; omega⟩,
            (Equiv.cast (by rw [hks])) (g ⟨k, by dsimp only [k]; omega⟩))
          invFun := fun p i =>
            if h : i.1.1 < k.1 then p.1 ⟨i.1, h⟩
            else (show C.stageType s = C.stageType i.1.succ by
              congr 1; apply Fin.ext; simp only [Fin.val_succ]; have hi := i.2; dsimp only [k] at h; omega) ▸ p.2
          left_inv := fun g => by
            funext ⟨i, hi⟩; dsimp only; split_ifs with h
            · rfl
            · have hik : i = k := Fin.ext (by dsimp only [k] at h ⊢; omega)
              subst hik; rw [eqRec_eq_cast, Equiv.cast_apply, cast_cast, cast_eq]
          right_inv := fun ⟨a, b⟩ => by
            refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) ?_
            · dsimp only; simp only [Fin.val_castSucc] at hi; rw [dif_pos hi]
            · dsimp only; rw [dif_neg (lt_irrefl k.1), Equiv.cast_apply, eqRec_eq_cast, cast_cast, cast_eq] }
      -- Show I(pref s; f(X, Y)) = I(U_s; f(X, Y)) + I(pref k.castSucc; f(X, Y) | U_s), and the second term = 0!
      have hHZ_le : condEntropy (C.joint.map (fun t =>
            (f (t.2.1, t.2.2), ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), C.stageVal s t)))) =
          condEntropy (C.joint.map (fun t => (f (t.2.1, t.2.2), C.stageVal s t))) := by
        -- Equivalently I(f(X, Y); pref k.castSucc | U_s) = 0 ≤ I((X, Y); pref k.castSucc | U_s) = 0!
        have hcmi_XY : condMutualInfo (C.joint.map (fun t =>
            ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t),
             (t.2.1, t.2.2), C.stageVal s t))) = 0 := by
          apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
          -- Split I(A; (X, Y) | U_s) = I(A; X | U_s) + I(A; Y | (X, U_s))!
          have hsplit : condMutualInfo (C.joint.map (fun t =>
                ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t),
                 (t.2.1, t.2.2), C.stageVal s t))) =
              condMutualInfo (C.joint.map (fun t =>
                ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t),
                 t.2.1, C.stageVal s t))) +
              condMutualInfo (C.joint.map (fun t =>
                ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t),
                 t.2.2, (t.2.1, C.stageVal s t)))) := by
            simp only [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq]
            have h1 := condEntropy_map_prodCongr
              (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t),
                (t.2.2, (t.2.1, C.stageVal s t)))))
              (Equiv.refl _)
              { toFun := fun p => ((p.2.1, p.1), p.2.2), invFun := fun q => (q.1.2, (q.1.1, q.2)),
                left_inv := fun _ => rfl, right_inv := fun _ => rfl }
            rw [InfoTheory.Bridge.map_comp_eq] at h1
            have h1' : condEntropy (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t),
                ((t.2.1, t.2.2), C.stageVal s t)))) =
                condEntropy (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t),
                (t.2.2, (t.2.1, C.stageVal s t))))) := h1
            dsimp only [Function.comp_def] at h1' ⊢
            rw [h1']; ring
          rw [hsplit]
          -- Term 2: I(A; Y | (X, U_s)) ≤ I((A, U_s); Y | X) ≤ I(t.1; Y | X) = 0 from C.markovY!
          have hterm2 : condMutualInfo (C.joint.map (fun t =>
              ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t),
               t.2.2, (t.2.1, C.stageVal s t)))) = 0 := by
            apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
            have hchainY : condMutualInfo (C.joint.map (fun t =>
                  ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t),
                   t.2.2, (t.2.1, C.stageVal s t)))) +
                condMutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.2, t.2.1))) =
                condMutualInfo (C.joint.map (fun t =>
                  (((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), C.stageVal s t),
                   t.2.2, t.2.1))) := by
              rw [condMutualInfo_comm' (C.joint.map (fun t => (_, t.2.2, (t.2.1, C.stageVal s t)))),
                condMutualInfo_comm' (C.joint.map (fun t => (C.stageVal s t, t.2.2, t.2.1))),
                condMutualInfo_comm' (C.joint.map (fun t => ((_, C.stageVal s t), t.2.2, t.2.1)))]
              simp only [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq]
              have h1 := condEntropy_map_prodCongr
                (C.joint.map (fun t => (t.2.2, ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), (t.2.1, C.stageVal s t)))))
                (Equiv.refl _)
                { toFun := fun p => ((p.1, p.2.2), p.2.1), invFun := fun q => (q.1.1, (q.2, q.1.2)),
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl }
              have h2 := condEntropy_map_prodCongr
                (C.joint.map (fun t => (t.2.2, (C.stageVal s t, t.2.1))))
                (Equiv.refl _) (Equiv.prodComm _ _)
              rw [InfoTheory.Bridge.map_comp_eq] at h1 h2
              have h1' : condEntropy (C.joint.map (fun t => (t.2.2, (((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), C.stageVal s t), t.2.1)))) =
                  condEntropy (C.joint.map (fun t => (t.2.2, ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), (t.2.1, C.stageVal s t))))) := h1
              have h2' : condEntropy (C.joint.map (fun t => (t.2.2, (t.2.1, C.stageVal s t)))) =
                  condEntropy (C.joint.map (fun t => (t.2.2, (C.stageVal s t, t.2.1)))) := h2
              dsimp only [Function.comp_def] at h1' h2' ⊢
              rw [h1', h2']; ring
            have hleY : condMutualInfo (C.joint.map (fun t =>
                (((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), C.stageVal s t),
                 t.2.2, t.2.1))) = 0 := by
              apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
              -- Both A and U_s are deterministic functions of (t.1, t.2.1), so I((A, U_s); Y | X) ≤ I((t.1, X); Y | X) = I(t.1; Y | X) = 0!
              let extract : ((∀ j : Fin r, C.U j) × X) →
                  ((∀ i : {i : Fin (r + 1) // i.1 < k.castSucc.1}, C.stageType i.1.succ) × C.stageType s) := fun ux =>
                (fun i => (stageCastU i.1.succ (by simp) (by have hi := i.2; simp only [Fin.val_castSucc, Fin.val_succ, k] at hi ⊢; omega)).symm
                    (ux.1 ⟨i.1.succ.1 - 1, by have hi := i.2; simp only [Fin.val_castSucc, Fin.val_succ, k] at hi ⊢; omega⟩),
                 if hsr : s.1 ≤ r then (stageCastU s hs0 hsr).symm (ux.1 ⟨s.1 - 1, by omega⟩)
                 else (stageCastX s (by omega)).symm ux.2)
              have hex : ∀ t, extract (t.1, t.2.1) =
                  ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), C.stageVal s t) := fun t => by
                refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) ?_
                · dsimp only [extract]
                  have hsr_i : i.succ.1 ≤ r := by simp only [Fin.val_castSucc, Fin.val_succ, k] at hi ⊢; omega
                  rw [← hstage_eq_U i.succ (by simp) hsr_i t]
                  exact (stageCastU i.succ (by simp) hsr_i).symm_apply_apply _
                · dsimp only [extract]; split_ifs with hsr
                  · rw [← hstage_eq_U s hs0 hsr t]; exact (stageCastU s hs0 hsr).symm_apply_apply _
                  · have hsx : s.1 = r + 1 := by omega
                    rw [← hstage_eq_X s hsx t]; exact (stageCastX s hsx).symm_apply_apply _
              have hle1 := condMutualInfo_map_fst_le' (C.joint.map (fun t => ((t.1, t.2.1), t.2.2, t.2.1))) extract
              rw [InfoTheory.Bridge.map_comp_eq] at hle1
              have hmy0 : condMutualInfo (C.joint.map (fun t => ((t.1, t.2.1), t.2.2, t.2.1))) = 0 := by
                have hm := C.markovY; unfold IsMarkovChain at hm; rw [InfoTheory.Bridge.map_comp_eq] at hm
                rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub'] at hm ⊢
                simp only [InfoTheory.Bridge.map_comp_eq] at hm ⊢
                have hce : condEntropy (C.joint.map (fun t => (t.2.2, ((t.1, t.2.1), t.2.1)))) =
                    condEntropy (C.joint.map (fun t => (t.2.2, (t.1, t.2.1)))) := by
                  apply le_antisymm
                  · have := InfoTheory.Bridge.condEntropy_le_map_right (C.joint.map (fun t => (t.2.2, ((t.1, t.2.1), t.2.1)))) Prod.fst
                    rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
                  · have := InfoTheory.Bridge.condEntropy_le_map_right (C.joint.map (fun t => (t.2.2, (t.1, t.2.1)))) (fun p => (p, p.2))
                    rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
                dsimp only [Function.comp_def] at hce hm ⊢; rw [hce]; exact hm
              have hmap_ex : C.joint.map (fun t => (((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), C.stageVal s t), t.2.2, t.2.1)) =
                  C.joint.map (fun t => (extract (t.1, t.2.1), t.2.2, t.2.1)) := by
                congr 1; funext t; exact Prod.ext (hex t).symm rfl
              rw [hmap_ex]; exact le_trans hle1 hmy0.le
            linarith [InfoTheory.Bridge.condMutualInfo_nonneg (C.joint.map (fun t => (C.stageVal s t, t.2.2, t.2.1)))]
          -- Term 1: I(A; X | U_s) = 0!
          have hterm1 : condMutualInfo (C.joint.map (fun t =>
              ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t),
               t.2.1, C.stageVal s t))) = 0 := by
            apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
            by_cases hsr : s.1 ≤ r
            · let s₀ : Fin r := ⟨s.1 - 1, by omega⟩
              have hm := C.markovStep s₀; unfold IsMarkovChain at hm; rw [InfoTheory.Bridge.map_comp_eq] at hm
              let fPrev : (∀ j : {j : Fin r // j.1 < s₀.1}, C.U j.1) →
                  (∀ i : {i : Fin (r + 1) // i.1 < k.castSucc.1}, C.stageType i.1.succ) := fun g i =>
                (stageCastU i.1.succ (by simp) (by have hi := i.2; simp only [Fin.val_castSucc, Fin.val_succ, k] at hi ⊢; omega)).symm
                  (g ⟨⟨i.1.succ.1 - 1, by have hi := i.2; simp only [Fin.val_castSucc, Fin.val_succ, k] at hi ⊢; omega⟩,
                      by have hi := i.2; simp only [Fin.val_castSucc, Fin.val_succ, k, s₀] at hi ⊢; omega⟩)
              have hle : condMutualInfo (C.joint.map (fun t =>
                  (fPrev (fun j : {j : Fin r // j.1 < s₀.1} => t.1 j.1), t.2.1, t.1 s₀))) ≤ 0 := by
                let M0 := C.joint.map (fun t => ((fun j : {j : Fin r // j.1 < s₀.1} => t.1 j.1),
                  ((fun j : {j : Fin r // s₀.1 < j.1} => t.1 j.1), t.2.1), t.1 s₀))
                have hm0 : condMutualInfo M0 = 0 := hm
                have h1 := condMutualInfo_map_fst_le' M0 fPrev
                have h2 := condMutualInfo_map_snd_le' (M0.map (fun q => (fPrev q.1, q.2.1, q.2.2))) Prod.snd
                have h3 : (M0.map (fun q => (fPrev q.1, q.2.1, q.2.2))).map (fun q => (q.1, q.2.1.2, q.2.2)) =
                    C.joint.map (fun t => (fPrev (fun j : {j : Fin r // j.1 < s₀.1} => t.1 j.1), t.2.1, t.1 s₀)) := by
                  dsimp only [M0]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
                rw [← h3]; exact le_trans h2 (le_trans h1 hm0.le)
              have hfPrev_eq : ∀ t, fPrev (fun j : {j : Fin r // j.1 < s₀.1} => t.1 j.1) =
                  (fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t) := fun t => by
                funext ⟨i, hi⟩; dsimp only [fPrev]
                have hsr_i : i.succ.1 ≤ r := by simp only [Fin.val_castSucc, Fin.val_succ, k] at hi ⊢; omega
                rw [← hstage_eq_U i.succ (by simp) hsr_i t]
                exact (stageCastU i.succ (by simp) hsr_i).symm_apply_apply _
              have hcond_eq : ∀ t, t.1 s₀ = stageCastU s hs0 hsr (C.stageVal s t) := fun t => (hstage_eq_U s hs0 hsr t).symm
              have heq_cmi : condMutualInfo (C.joint.map (fun t =>
                    ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), t.2.1, C.stageVal s t))) =
                  condMutualInfo (C.joint.map (fun t =>
                    (fPrev (fun j : {j : Fin r // j.1 < s₀.1} => t.1 j.1), t.2.1, t.1 s₀))) := by
                simp_rw [hfPrev_eq, hcond_eq]
                rw [condMutualInfo_eq_condEntropy_sub', condMutualInfo_eq_condEntropy_sub',
                  InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
                  InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
                have h1 := condEntropy_map_prodCongr
                  (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), C.stageVal s t)))
                  (Equiv.refl _) (stageCastU s hs0 hsr)
                have h2 := condEntropy_map_prodCongr
                  (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), (t.2.1, C.stageVal s t))))
                  (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (stageCastU s hs0 hsr))
                rw [InfoTheory.Bridge.map_comp_eq] at h1 h2
                have h1' : condEntropy (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), stageCastU s hs0 hsr (C.stageVal s t)))) =
                    condEntropy (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), C.stageVal s t))) := h1
                have h2' : condEntropy (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), (t.2.1, stageCastU s hs0 hsr (C.stageVal s t))))) =
                    condEntropy (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), (t.2.1, C.stageVal s t)))) := h2
                dsimp only [Function.comp_def] at h1' h2' ⊢
                rw [h1', h2']
              exact heq_cmi.le.trans hle
            · -- s.1 = r + 1: stageVal s t = X (up to stageCastX), so I(A; X | X) = 0!
              have hsX : s.1 = r + 1 := by omega
              rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub',
                InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
              have h0 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal s t))) = 0 := by
                have h1 := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal s t))) (Equiv.refl _) (stageCastX s hsX)
                rw [InfoTheory.Bridge.map_comp_eq] at h1
                have heq : C.joint.map ((fun ab => ((Equiv.refl X) ab.1, stageCastX s hsX ab.2)) ∘ fun t => (t.2.1, C.stageVal s t)) =
                    (C.joint.map (fun t => t.2.1)).map (fun x => (x, x)) := by
                  rw [InfoTheory.Bridge.map_comp_eq]; congr 1; funext t
                  exact Prod.ext rfl (hstage_eq_X s hsX t)
                rw [← h1, heq, condEntropy_self_eq_zero]
              dsimp only [Function.comp_def] at h0 ⊢
              exact sub_nonpos.mpr (by rw [h0]; exact condEntropy_nonneg _)
          linarith
        have hle_f := condMutualInfo_map_snd_le'
          (C.joint.map (fun t => ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), (t.2.1, t.2.2), C.stageVal s t))) f
        rw [InfoTheory.Bridge.map_comp_eq, hcmi_XY] at hle_f
        have hcmi_f : condMutualInfo (C.joint.map (fun t =>
            ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), f (t.2.1, t.2.2), C.stageVal s t))) = 0 :=
          le_antisymm hle_f (InfoTheory.Bridge.condMutualInfo_nonneg _)
        rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub'] at hcmi_f
        simp only [InfoTheory.Bridge.map_comp_eq] at hcmi_f
        dsimp only [Function.comp_def] at hcmi_f
        linarith
      -- Now I(pref s; Z) = H(Z) - H(Z | pref s) = H(Z) - H(Z | (pref k.castSucc, U_s)) = H(Z) - H(Z | U_s) = I(U_s; Z)!
      have hce_pref : condEntropy (C.joint.map (fun t =>
            (f (t.2.1, t.2.2), fun i : {i : Fin (r + 1) // i.1 < s.1} => C.stageVal i.1.succ t))) =
          condEntropy (C.joint.map (fun t =>
            (f (t.2.1, t.2.2), ((fun i : {i : Fin (r + 1) // i.1 < k.castSucc.1} => C.stageVal i.1.succ t), C.stageVal s t)))) := by
        have h1 := condEntropy_map_prodCongr
          (C.joint.map (fun t => (f (t.2.1, t.2.2), fun i : {i : Fin (r + 1) // i.1 < s.1} => C.stageVal i.1.succ t)))
          (Equiv.refl _) eP
        rw [InfoTheory.Bridge.map_comp_eq] at h1
        rw [← h1]; congr 1; congr 1; funext t
        refine Prod.ext rfl (Prod.ext (funext fun ⟨i, hi⟩ => rfl) ?_)
        dsimp only [eP, Equiv.cast_apply]; exact cast_eq_iff_heq.mpr (hstage_heq hks t)
      have hI_eq : ∀ {α : Type} [Fintype α] (g : _ → α),
          mutualInfo (C.joint.map (fun t => (g t, f (t.2.1, t.2.2)))) =
          shannonEntropy (C.joint.map (fun t => f (t.2.1, t.2.2))) -
          condEntropy (C.joint.map (fun t => (f (t.2.1, t.2.2), g t))) := fun g => by
        rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond', InfoTheory.Bridge.map_comp_eq]
        have hfst : (C.joint.map (Prod.swap ∘ fun t => (g t, f (t.2.1, t.2.2)))).fst =
            C.joint.map (fun t => f (t.2.1, t.2.2)) := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hfst]; rfl
      rw [hI_eq, hI_eq, hce_pref, hHZ_le]
  exact ⟨hpart1, hpart2, hpart3⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 2(b) (`thm:parallel`)**: Exact subsumption `Rm P r ⊆ RparStoch P` for all `r : ℕ`. -/
theorem Rm_subset_RparStoch {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (r : ℕ) :
    Rm P r ⊆ RparStoch P := by
  rintro v ⟨C, c, ⟨hc0, hcf⟩, rfl⟩
  classical
  -- Extract reverse channel QU : Channel X (∀ s : Fin r, C.U s)
  have hmarkov_joint : IsMarkovChain C.joint := by
    have hm := C.markovY
    have hid : C.joint.map (fun t => (t.1, t.2.1, t.2.2)) = C.joint := by
      apply ProbDist.ext_pmf; funext ⟨u, x, y⟩; dsimp only [ProbDist.map]
      rw [Finset.sum_eq_single (u, x, y)]
      · simp
      · intro t _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hid] at hm
  obtain ⟨QU, hQU⟩ := exists_channel_of_markov P C.joint C.margXY hmarkov_joint
  -- Define d := r + 1 and V l := (U_1, ..., U_{l+1})
  let V : Fin (r + 1) → Type := fun l =>
    ∀ k : {k : Fin (r + 1) // k.1 ≤ l.1}, C.stageType k.1.succ
  haveI : ∀ l : Fin (r + 1), Fintype (V l) := fun _ => inferInstance
  -- Define reverse channel Q : Channel X (∀ l : Fin (r + 1), V l)
  let buildV : (∀ s : Fin r, C.U s) × X → (∀ l : Fin (r + 1), V l) := fun ux l k => by
    unfold NestedChain.stageType
    split_ifs with h0 h1
    · simp only [Fin.val_succ] at h0; omega
    · exact ux.1 ⟨k.1.1, by simp only [Fin.val_succ] at h1; omega⟩
    · exact ux.2
  let Q : Channel X (∀ l : Fin (r + 1), V l) := fun x =>
    (QU x).map (fun u => buildV (u, x))
  -- CoupleAux P Q is the image of C.joint under t ↦ (buildV (t.1, t.2.1), t.2)
  have hcouple : coupleAux P Q = C.joint.map (fun t => (buildV (t.1, t.2.1), t.2)) := by
    rw [← hQU]
    apply ProbDist.ext_pmf
    funext ⟨vvec, x, y⟩
    dsimp only [coupleAux, ProbDist.map, Q]
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (x, y)]
    · by_cases h : buildV (u, x) = vvec
      · simp [h]
      · simp [h]
    · intro xy _ hne
      have : (buildV (u, xy.1), xy) ≠ (vvec, x, y) := fun h => hne (Prod.mk.inj h).2
      rw [if_neg this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Define rates R l := H(U_{l+1} | U_l) - (c_{l+1} - c_l) ≥ 0
  let stepH : Fin (r + 1) → ℝ := fun l =>
    condEntropy (C.joint.map (fun t => (C.stageVal l.succ t, C.stageVal l.castSucc t)))
  let R : Fin (r + 1) → ℝ := fun l => stepH l - (c l.succ - c l.castSucc)
  obtain ⟨hstep_le, hprefH, hprefI⟩ := nestedChain_prefix_info C
  have hR_nn : ∀ l : Fin (r + 1), 0 ≤ R l := fun l => by
    dsimp only [R, stepH]
    linarith [hstep_le l, (hcf l).2]
  have hc_mono : ∀ s : Fin (r + 2), 0 ≤ c s := by
    intro ⟨s, hs⟩
    induction s with
    | zero => rw [show (⟨0, hs⟩ : Fin (r + 2)) = 0 from rfl, hc0]
    | succ s ih =>
      have h1 := (hcf ⟨s, by omega⟩).1
      have h2 := ih (by omega)
      change 0 ≤ c ⟨s, by omega⟩ at h2
      change 0 ≤ c ⟨s + 1, hs⟩ - c ⟨s, by omega⟩ at h1
      linarith
  have hbuild_eq : ∀ t (l : Fin (r + 1)) (k : {k : Fin (r + 1) // k.1 ≤ l.1}),
      buildV (t.1, t.2.1) l k = C.stageVal k.1.succ t := by
    intro t l ⟨k, hk⟩
    dsimp only [buildV, NestedChain.stageVal]
    split_ifs <;> rfl
  -- Prefix reduction for any observation Z = f(X, Y):
  -- Φ(Z) = min_{s : Fin (r + 2)} (H(prefix s | Z) + ∑_{l ≥ s} R l)
  have hPhi_prefix : ∀ {Ω : Type} [Fintype Ω] (f : X × (∀ j : Fin m, Y j) → Ω),
      parallelPhi ((coupleAux P Q).map (fun t => (t.1, f t.2))) R =
      Finset.univ.inf' Finset.univ_nonempty (fun s : Fin (r + 2) =>
        condEntropy (C.joint.map (fun t =>
          ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f t.2))) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => s.1 ≤ l.1), R l) := by
    intro Ω _ f
    unfold parallelPhi
    rw [hcouple, InfoTheory.Bridge.map_comp_eq]
    dsimp only [Function.comp_def]
    apply le_antisymm
    · -- ≤ : for each s : Fin (r + 2), choose S_s := {l | l < s}
      rw [Finset.le_inf'_iff]
      intro s _
      let Ss : Finset (Fin (r + 1)) := Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1)
      have hle := Finset.inf'_le (f := fun S : Finset (Fin (r + 1)) =>
        condEntropy ((C.joint.map (fun t => (buildV (t.1, t.2.1), f t.2))).map
          (fun t => ((fun l : S => t.1 l.1), t.2))) + ∑ l ∈ Sᶜ, R l) (Finset.mem_univ Ss)
      refine le_trans hle (le_of_eq ?_)
      have hcompl : Ssᶜ = Finset.univ.filter (fun l : Fin (r + 1) => s.1 ≤ l.1) := by
        ext l; simp [Ss]
      rw [hcompl]
      congr 1
      -- Show condEntropy of V_{Ss} | Z equals condEntropy of prefix_s | Z (bijection on first arg!)
      rw [InfoTheory.Bridge.map_comp_eq]
      -- V_{Ss} and prefix_s determine each other deterministically on support of buildV!
      -- Specifically, map prefix_s ↦ V_{Ss} via a deterministic injective function
      let projToV : (∀ k : {k : Fin (r + 1) // k.1 < s.1}, C.stageType k.1.succ) →
          (∀ l : Ss, V l.1) := fun p l k => p ⟨k.1, lt_of_le_of_lt k.2 (Finset.mem_filter.mp l.2).2⟩
      have hproj_inj : Function.Injective projToV := by
        intro p₁ p₂ h
        funext ⟨k, hk⟩
        have hl : k ∈ Ss := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        have h1 := congrFun (congrFun h ⟨k, hl⟩) ⟨k, le_rfl⟩
        exact h1
      have hproj_eq : ∀ t, projToV (fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t) =
          (fun l : Ss => buildV (t.1, t.2.1) l.1) := by
        intro t; funext l k
        exact (hbuild_eq t l.1 k).symm
      unfold condEntropy
      have h1 := InfoTheory.Bridge.shannonEntropy_map_injective
        (C.joint.map (fun t => ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f t.2)))
        (f := fun p => (projToV p.1, p.2))
        (fun a b h => Prod.ext (hproj_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      rw [InfoTheory.Bridge.map_comp_eq] at h1
      simp only [Function.comp_def, hproj_eq] at h1
      have h2 : (C.joint.map (fun t => ((fun l : Ss => buildV (t.1, t.2.1) l.1), f t.2))).snd =
          (C.joint.map (fun t => ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f t.2))).snd := by
        rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      dsimp only [Function.comp_def]; rw [h1, h2]
    · -- ≥ : for each S : Finset (Fin (r + 1)), let s = 0 if S = ∅ else (S.max' hS).1 + 1
      rw [Finset.le_inf'_iff]
      intro S _
      by_cases hS : S.Nonempty
      · let lmax := S.max' hS
        let s : Fin (r + 2) := ⟨lmax.1 + 1, by omega⟩
        have hle := Finset.inf'_le (f := fun s : Fin (r + 2) =>
          condEntropy (C.joint.map (fun t =>
            ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f t.2))) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => s.1 ≤ l.1), R l) (Finset.mem_univ s)
        refine le_trans hle ?_
        -- First: {l | s ≤ l} ⊆ Sᶜ so sum R is ≤
        have hsum_le : ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => s.1 ≤ l.1), R l ≤
            ∑ l ∈ Sᶜ, R l := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => hR_nn l)
          intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, s] at hl
          rw [Finset.mem_compl]
          intro hlS
          have hlm : l ≤ lmax := Finset.le_max' S l hlS
          exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self lmax.1) hl) (not_lt.mpr hlm)
        -- Second: prefix_s is a deterministic function of V_S (via lmax ∈ S)!
        have hce_le : condEntropy (C.joint.map (fun t =>
              ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f t.2))) ≤
            condEntropy ((C.joint.map (fun t => (buildV (t.1, t.2.1), f t.2))).map
              (fun t => ((fun l : S => t.1 l.1), t.2))) := by
          rw [InfoTheory.Bridge.map_comp_eq]
          let extFromS : (∀ l : S, V l.1) → (∀ k : {k : Fin (r + 1) // k.1 < s.1}, C.stageType k.1.succ) :=
            fun p k => p ⟨lmax, Finset.max'_mem S hS⟩ ⟨k.1, Nat.le_of_lt_succ k.2⟩
          have hextS : ∀ t, extFromS (fun l : S => buildV (t.1, t.2.1) l.1) =
              (fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t) := by
            intro t; funext k; exact hbuild_eq t lmax _
          have hpair := condEntropy_pair_det_left
            (C.joint.map (fun t => ((fun l : S => buildV (t.1, t.2.1) l.1), f t.2))) extFromS
          rw [InfoTheory.Bridge.map_comp_eq] at hpair
          have hsub : condEntropy (C.joint.map (fun t => (extFromS (fun l : S => buildV (t.1, t.2.1) l.1), f t.2))) ≤
              condEntropy (C.joint.map (fun t => (((fun l : S => buildV (t.1, t.2.1) l.1), extFromS (fun l : S => buildV (t.1, t.2.1) l.1)), f t.2))) := by
            have hcr2 := InfoTheory.PaperProofs.FourSourceEntropyBinning.condEntropy_chain_rule C.joint
              (fun t => extFromS (fun l : S => buildV (t.1, t.2.1) l.1))
              (fun t => (fun l : S => buildV (t.1, t.2.1) l.1))
              (fun t => f t.2)
            have hsw := condEntropy_map_prodCongr (C.joint.map (fun t =>
              ((extFromS (fun l : S => buildV (t.1, t.2.1) l.1), (fun l : S => buildV (t.1, t.2.1) l.1)), f t.2)))
              (Equiv.prodComm _ _) (Equiv.refl _)
            rw [InfoTheory.Bridge.map_comp_eq] at hsw
            have hsw' : condEntropy (C.joint.map (fun t => (((fun l : S => buildV (t.1, t.2.1) l.1), extFromS (fun l : S => buildV (t.1, t.2.1) l.1)), f t.2))) =
                condEntropy (C.joint.map (fun t => ((extFromS (fun l : S => buildV (t.1, t.2.1) l.1), (fun l : S => buildV (t.1, t.2.1) l.1)), f t.2))) := hsw
            rw [hsw', hcr2]
            exact le_add_of_nonneg_right (condEntropy_nonneg _)
          have hpair' : condEntropy (C.joint.map (fun t => (((fun l : S => buildV (t.1, t.2.1) l.1), extFromS (fun l : S => buildV (t.1, t.2.1) l.1)), f t.2))) =
              condEntropy (C.joint.map (fun t => ((fun l : S => buildV (t.1, t.2.1) l.1), f t.2))) := hpair
          simp only [hextS] at hsub
          exact le_trans hsub hpair'.le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        have hle := Finset.inf'_le (f := fun s : Fin (r + 2) =>
          condEntropy (C.joint.map (fun t =>
            ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f t.2))) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => s.1 ≤ l.1), R l) (Finset.mem_univ (0 : Fin (r + 2)))
        refine le_trans hle ?_
        have hfilt0 : Finset.univ.filter (fun l : Fin (r + 1) => (0 : Fin (r + 2)).1 ≤ l.1) = ∅ᶜ := by
          ext l; simp
        rw [hfilt0]
        have hce0 : condEntropy (C.joint.map (fun t =>
            ((fun k : {k : Fin (r + 1) // k.1 < (0 : Fin (r + 2)).1} => C.stageVal k.1.succ t), f t.2))) = 0 := by
          apply le_antisymm _ (condEntropy_nonneg _)
          haveI : Unique (∀ k : {k : Fin (r + 1) // k.1 < (0 : Fin (r + 2)).1}, C.stageType k.1.succ) :=
            ⟨⟨fun k => absurd k.2 (Nat.not_lt_zero _)⟩, fun g => funext fun k => absurd k.2 (Nat.not_lt_zero _)⟩
          calc condEntropy _ ≤ shannonEntropy ((C.joint.map (fun t =>
                ((fun k : {k : Fin (r + 1) // k.1 < (0 : Fin (r + 2)).1} => C.stageVal k.1.succ t), f t.2))).fst) :=
                condEntropy_le_shannonEntropy _
            _ ≤ log2 (Fintype.card (∀ k : {k : Fin (r + 1) // k.1 < (0 : Fin (r + 2)).1}, C.stageType k.1.succ) : ℝ) :=
                shannonEntropy_le_log2_card _
            _ = 0 := by rw [Fintype.card_unique]; simp [log2]
        have hnn := condEntropy_nonneg ((C.joint.map (fun t => (buildV (t.1, t.2.1), f t.2))).map
          (fun t => ((fun l : (∅ : Finset (Fin (r + 1))) => t.1 l.1), t.2)))
        rw [hce0, zero_add]; linarith
  -- Compute Φ(const) = ∑_{l : Fin (r + 1)} R l
  have hPhi_const : parallelPhiConst ((coupleAux P Q).map fun t => t.1) R = ∑ l : Fin (r + 1), R l := by
    have h1 := hPhi_prefix (fun _ => ())
    have h2 : parallelPhi ((coupleAux P Q).map (fun t => (t.1, ()))) R =
        parallelPhiConst ((coupleAux P Q).map fun t => t.1) R := by
      rw [parallelPhi_unit_eq_const]; congr 1
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [h2] at h1; rw [h1]
    -- For each s, H(prefix s | ()) + ∑_{l ≥ s} R l = (∑_{l < s} stepH l) + (∑_{l ≥ s} (stepH l - (c_{l+1} - c_l)))
    -- = (∑_l stepH l) - (c_{r+1} - c_s) = (∑_l R l) + c_s ≥ ∑_l R l (equality at s = 0)!
    have htel : ∀ s : Fin (r + 2),
        ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1), (c l.succ - c l.castSucc) = c s := by
      intro ⟨s, hs⟩
      induction s with
      | zero =>
        dsimp only
        have h0 : Finset.univ.filter (fun l : Fin (r + 1) => l.1 < 0) = ∅ := by ext l; simp
        rw [h0, Finset.sum_empty, show (⟨0, hs⟩ : Fin (r + 2)) = 0 from rfl, hc0]
      | succ s ih =>
        let l₀ : Fin (r + 1) := ⟨s, by omega⟩
        have hfilt : Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s + 1) =
            insert l₀ (Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s)) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, l₀]; omega
        rw [hfilt, Finset.sum_insert (by simp [l₀]), ih (by omega)]
        change (c ⟨s + 1, hs⟩ - c ⟨s, by omega⟩) + c ⟨s, by omega⟩ = c ⟨s + 1, hs⟩
        ring
    have hterm : ∀ s : Fin (r + 2),
        condEntropy (C.joint.map (fun t =>
          ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), ()))) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => s.1 ≤ l.1), R l =
        (∑ l : Fin (r + 1), R l) + c s := by
      intro s
      rw [condEntropy_unit]
      have hfst : (C.joint.map (fun t =>
          ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), ()))).fst =
          C.joint.map (fun t => (fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t)) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hfst, hprefH s]
      have hsplit : ∑ l : Fin (r + 1), R l =
          (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1), R l) +
          (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => s.1 ≤ l.1), R l) := by
        rw [← Finset.sum_union]
        · congr 1; ext l; simp; omega
        · rw [Finset.disjoint_filter]; intro l _ h1 h2; omega
      have hdiff : ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1), R l =
          (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1), stepH l) - c s := by
        dsimp only [R]; rw [Finset.sum_sub_distrib, htel s]
      linarith
    apply le_antisymm
    · have := Finset.inf'_le (f := fun s : Fin (r + 2) =>
        condEntropy (C.joint.map (fun t =>
          ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), ()))) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => s.1 ≤ l.1), R l) (Finset.mem_univ (0 : Fin (r + 2)))
      rw [hterm 0, hc0, add_zero] at this; exact this
    · rw [Finset.le_inf'_iff]; intro s _; rw [hterm s]; linarith [hc_mono s]
  -- General formula for any Z = f(X, Y):
  -- H(Z) - Φ(const) + Φ(Z) = min_s (H(Z | U_s) + c_s)
  have hcoord : ∀ {Ω : Type} [Fintype Ω] (f : X × (∀ j : Fin m, Y j) → Ω),
      shannonEntropy (P.map f) - parallelPhiConst ((coupleAux P Q).map fun t => t.1) R +
        parallelPhi ((coupleAux P Q).map (fun t => (t.1, f t.2))) R =
      Finset.univ.inf' Finset.univ_nonempty (fun s : Fin (r + 2) =>
        condEntropy (C.joint.map (fun t => (f t.2, C.stageVal s t))) + c s) := by
    intro Ω _ f
    rw [hPhi_prefix f, hPhi_const]
    have hHZ : shannonEntropy (P.map f) = shannonEntropy (C.joint.map (fun t => f t.2)) := by
      have hm : P.map f = C.joint.map (fun t => f t.2) := by
        calc P.map f = (C.joint.map (fun t => (t.2.1, t.2.2))).map f := by rw [C.margXY]
          _ = C.joint.map (fun t => f t.2) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hm]
    rw [hHZ]
    -- Pull constant inside inf'
    have hshift : ∀ (g : Fin (r + 2) → ℝ) (a : ℝ),
        a + Finset.univ.inf' Finset.univ_nonempty g =
        Finset.univ.inf' Finset.univ_nonempty (fun s => a + g s) := by
      intro g a
      apply le_antisymm
      · rw [Finset.le_inf'_iff]; intro s _; linarith [Finset.inf'_le g (Finset.mem_univ s)]
      · obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
        rw [hs]; exact Finset.inf'_le (fun s => a + g s) (Finset.mem_univ s)
    rw [hshift]
    refine Finset.inf'_congr (Finset.univ_nonempty) rfl fun s _ => ?_
    -- H(Z) - ∑ R + H(prefix s | Z) + ∑_{l ≥ s} R = H(Z | U_s) + c_s
    -- Since H(prefix s) - H(prefix s | Z) = I(prefix s; Z) = I(U_s; Z) = H(Z) - H(Z | U_s)
    -- and H(prefix s) + ∑_{l ≥ s} R - ∑ R = c_s!
    have htel : ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1), (c l.succ - c l.castSucc) = c s := by
      rcases s with ⟨s, hs⟩
      induction s with
      | zero =>
        dsimp only
        have h0 : Finset.univ.filter (fun l : Fin (r + 1) => l.1 < 0) = ∅ := by ext l; simp
        rw [h0, Finset.sum_empty, show (⟨0, hs⟩ : Fin (r + 2)) = 0 from rfl, hc0]
      | succ s ih =>
        let l₀ : Fin (r + 1) := ⟨s, by omega⟩
        have hfilt : Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s + 1) =
            insert l₀ (Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s)) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, l₀]; omega
        rw [hfilt, Finset.sum_insert (by simp [l₀]), ih (by omega) (Finset.mem_univ _)]
        change (c ⟨s + 1, hs⟩ - c ⟨s, by omega⟩) + c ⟨s, by omega⟩ = c ⟨s + 1, hs⟩
        ring
    have hcs : shannonEntropy (C.joint.map (fun t =>
          (fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t))) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => s.1 ≤ l.1), R l -
        ∑ l : Fin (r + 1), R l = c s := by
      rw [hprefH s]
      have hsplit : ∑ l : Fin (r + 1), R l =
          (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1), R l) +
          (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => s.1 ≤ l.1), R l) := by
        rw [← Finset.sum_union]
        · congr 1; ext l; simp; omega
        · rw [Finset.disjoint_filter]; intro l _ h1 h2; omega
      have hdiff : ∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1), R l =
          (∑ l ∈ Finset.univ.filter (fun l : Fin (r + 1) => l.1 < s.1), stepH l) - c s := by
        dsimp only [R]; rw [Finset.sum_sub_distrib, htel]
      linarith
    have hI := hprefI f s
    have hI1 : mutualInfo (C.joint.map (fun t =>
        ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f t.2))) =
        shannonEntropy (C.joint.map (fun t =>
          (fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t))) -
        condEntropy (C.joint.map (fun t =>
          ((fun k : {k : Fin (r + 1) // k.1 < s.1} => C.stageVal k.1.succ t), f t.2))) := by
      rw [mutualInfo_eq_shannon_sub_cond', fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hI2 : mutualInfo (C.joint.map (fun t => (C.stageVal s t, f t.2))) =
        shannonEntropy (C.joint.map (fun t => f t.2)) -
        condEntropy (C.joint.map (fun t => (f t.2, C.stageVal s t))) := by
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (C.joint.map (fun t => (C.stageVal s t, f t.2))).map Prod.swap =
          C.joint.map (fun t => (f t.2, C.stageVal s t)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsw, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    linarith
  -- Conclude: parallelTuple P Q R = C.tuple c
  refine ⟨r + 1, by omega, V, inferInstance, Q, R, hR_nn, ?_⟩
  funext i
  refine Fin.cases ?_ ?_ i
  · -- Coordinate 0: c (Fin.last (r + 1)) = min_s (H(X | U_s) + c_s)
    simp only [NestedChain.tuple, parallelTuple, Fin.cases_zero]
    have h0 := hcoord Prod.fst
    change c (Fin.last (r + 1)) = _
    have hHX : sourceHX P = shannonEntropy (P.map Prod.fst) := by
      unfold sourceHX; rw [fst_eq_map]
    rw [hHX, h0]
    -- Show H(X | U_s) + c_s is nonincreasing in s, and at s = last it is 0 + c_{last}
    have hHX_last : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal (Fin.last (r + 1)) t))) = 0 := by
      apply le_antisymm _ (condEntropy_nonneg _)
      -- t.2.1 is a deterministic function of stageVal (last) t = X!
      let eX : C.stageType (Fin.last (r + 1)) → X := fun x =>
        (show C.stageType (Fin.last (r + 1)) = X by
          unfold NestedChain.stageType; rw [dif_neg (by simp), dif_neg (by simp)]) ▸ x
      have heX : ∀ t, eX (C.stageVal (Fin.last (r + 1)) t) = t.2.1 := by
        intro t; dsimp only [eX, NestedChain.stageVal]
        simp only [Fin.val_last, Nat.succ_ne_zero, Nat.not_succ_le_self, ↓reduceDIte]
        exact cast_eq_iff_heq.mpr ((heq_of_mpr _ _).trans (heq_of_mpr _ _))
      unfold condEntropy
      have h1 := InfoTheory.Bridge.shannonEntropy_map_injective
        (C.joint.map (fun t => C.stageVal (Fin.last (r + 1)) t))
        (f := fun u => (eX u, u)) (fun a b h => (Prod.mk.inj h).2)
      rw [InfoTheory.Bridge.map_comp_eq] at h1
      simp only [Function.comp_def, heX] at h1
      have hsnd : (C.joint.map (fun t => (t.2.1, C.stageVal (Fin.last (r + 1)) t))).snd =
          C.joint.map (fun t => C.stageVal (Fin.last (r + 1)) t) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [h1, hsnd, sub_self]
    have hanti : ∀ l : Fin (r + 1),
        condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal l.succ t))) + c l.succ ≤
        condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal l.castSucc t))) + c l.castSucc := by
      intro l
      -- H(X | U_l) - H(X | U_{l+1}) = H(X | U_l) - H(X | U_{l+1}, U_l) = I(X; U_{l+1} | U_l) = stageStepInfo l ≥ c_{l+1} - c_l!
      have h1 := (hcf l).2
      unfold NestedChain.stageStepInfo at h1
      rw [condMutualInfo_eq_condEntropy_sub',
        InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h1
      -- Need H(X | U_{l+1}, U_l) = H(X | U_{l+1}), i.e., I(X; U_l | U_{l+1}) = 0!
      have hX_ul : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal l.succ t, C.stageVal l.castSucc t)))) =
          condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal l.succ t))) := by
        -- From hprefI Prod.fst l.succ: I(prefix_{l+1}; X) = I(U_{l+1}; X), so H(X | prefix_{l+1}) = H(X | U_{l+1}).
        -- Since U_l and U_{l+1} are both functions of prefix_{l+1}, H(X | prefix_{l+1}) ≤ H(X | U_{l+1}, U_l) ≤ H(X | U_{l+1})!
        have hI := hprefI Prod.fst l.succ
        have hI_eq : ∀ {α : Type} [Fintype α] (g : _ → α),
            mutualInfo (C.joint.map (fun t => (g t, t.2.1))) =
            shannonEntropy (C.joint.map (fun t => t.2.1)) -
            condEntropy (C.joint.map (fun t => (t.2.1, g t))) := by
          intro α _ g
          rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
          have hsw : (C.joint.map (fun t => (g t, t.2.1))).map Prod.swap =
              C.joint.map (fun t => (t.2.1, g t)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hsw, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hI_eq, hI_eq] at hI
        have hle1 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal l.succ t, C.stageVal l.castSucc t)))) ≤
            condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal l.succ t))) := by
          have := InfoTheory.Bridge.condEntropy_le_map_right
            (C.joint.map (fun t => (t.2.1, (C.stageVal l.succ t, C.stageVal l.castSucc t)))) Prod.fst
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
        let extPair : (∀ k : {k : Fin (r + 1) // k.1 < l.succ.1}, C.stageType k.1.succ) →
            (C.stageType l.succ × C.stageType l.castSucc) := fun p =>
          (p ⟨l, by simp⟩,
           if hl0 : l.1 = 0 then
             cast (by unfold NestedChain.stageType; simp [hl0]) ()
           else
             cast (by congr 1; apply Fin.ext; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
               (p ⟨⟨l.1 - 1, by omega⟩, by simp only [Fin.val_succ]; omega⟩))
        have hextP : ∀ t, extPair (fun k : {k : Fin (r + 1) // k.1 < l.succ.1} => C.stageVal k.1.succ t) =
            (C.stageVal l.succ t, C.stageVal l.castSucc t) := by
          intro t; refine Prod.ext rfl ?_
          dsimp only [extPair]
          by_cases hl0 : l.1 = 0
          · rw [dif_pos hl0]
            let eU : C.stageType l.castSucc ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp [hl0])
            exact eU.injective (Subsingleton.elim _ _)
          · rw [dif_neg hl0]
            have heq : (⟨l.1 - 1, by have := l.2; omega⟩ : Fin (r + 1)).succ = l.castSucc := by
              apply Fin.ext; simp only [Fin.val_succ, Fin.val_castSucc]; omega
            have hheq : ∀ {s₁ s₂ : Fin (r + 2)}, s₁ = s₂ → HEq (C.stageVal s₁ t) (C.stageVal s₂ t) := fun h => by subst h; rfl
            exact cast_eq_iff_heq.mpr (hheq heq)
        have hle2 := InfoTheory.Bridge.condEntropy_le_map_right
          (C.joint.map (fun t => (t.2.1, fun k : {k : Fin (r + 1) // k.1 < l.succ.1} => C.stageVal k.1.succ t))) extPair
        rw [InfoTheory.Bridge.map_comp_eq] at hle2
        simp only [Function.comp_def, Prod.map_apply, id_eq, hextP] at hle2
        linarith
      dsimp only [Function.comp_def] at h1
      linarith
    have hle_last : ∀ s : Fin (r + 2),
        c (Fin.last (r + 1)) ≤ condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal s t))) + c s := by
      intro s
      have hmono : ∀ k : ℕ, (hk : s.1 + k ≤ r + 1) →
          condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal ⟨s.1 + k, by omega⟩ t))) + c ⟨s.1 + k, by omega⟩ ≤
          condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal s t))) + c s := by
        intro k
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ih =>
          intro hk
          have hstep := hanti ⟨s.1 + k, by omega⟩
          have hprev := ih (by omega)
          exact le_trans hstep hprev
      have hfin := hmono (r + 1 - s.1) (by omega)
      have heq : (⟨s.1 + (r + 1 - s.1), by omega⟩ : Fin (r + 2)) = Fin.last (r + 1) := by
        ext; simp; omega
      rw [heq, hHX_last, zero_add] at hfin
      exact hfin
    apply le_antisymm
    · rw [Finset.le_inf'_iff]; intro s _; exact hle_last s
    · have := Finset.inf'_le (f := fun s : Fin (r + 2) =>
        condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal s t))) + c s) (Finset.mem_univ (Fin.last (r + 1)))
      rw [hHX_last, zero_add] at this; exact this
  · -- Coordinate j.succ (Y_j)
    intro j
    simp only [NestedChain.tuple, parallelTuple, Fin.cases_succ]
    exact (hcoord (fun xy => xy.2 j)).symm

/-- The convex-hull consequence of Theorem 2(b). -/
theorem convexHull_Rm_subset_kSourceRegion {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (r : ℕ) :
    convexHull ℝ (Rm P r) ⊆ kSourceRegion P :=
  (convexHull_mono (Rm_subset_RparStoch P r)).trans
    (subset_closure.trans (RparStoch_clconv_subset_kSourceRegion P))

/-! ### Part (c): Minkowski superadditivity over independent products (Theorem 2(c)) -/

/-- **Theorem 2(c) (`thm:parallel`)**: `kSourceRegion P + kSourceRegion Q ⊆ kSourceRegion (prodSource P Q)`. -/
theorem kSourceRegion_prod_superadd {m : ℕ} {X₁ X₂ : Type} {Y₁ Y₂ : Fin m → Type}
    [Fintype X₁] [Fintype X₂] [∀ j, Fintype (Y₁ j)] [∀ j, Fintype (Y₂ j)]
    (P : ProbDist (X₁ × (∀ j : Fin m, Y₁ j)))
    (Q : ProbDist (X₂ × (∀ j : Fin m, Y₂ j))) :
    kSourceRegion P + kSourceRegion Q ⊆ kSourceRegion (prodSource P Q) := by
  -- First show kSourceSet P + kSourceSet Q ⊆ kSourceSet (prodSource P Q)
  have hset : kSourceSet P + kSourceSet Q ⊆ kSourceSet (prodSource P Q) := by
    rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rcases hv₁ with ⟨n₁, K₁, f₁, hn₁, hK₁, rfl⟩
    rcases hv₂ with ⟨n₂, K₂, f₂, hn₂, hK₂, rfl⟩
    -- Directly construct f₁' on n₁ * n₂ and f₂' on n₁ * n₂
    let e₁ : (Fin n₂ × Fin n₁) ≃ Fin (n₁ * n₂) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm n₂ n₁))
    let e₂ : (Fin n₁ × Fin n₂) ≃ Fin (n₁ * n₂) := finProdFinEquiv
    let f₁' : (Fin (n₁ * n₂) → X₁) → (Fin n₂ → Fin K₁) :=
      fun x a => f₁ (fun b => x (e₁ (a, b)))
    let f₂' : (Fin (n₁ * n₂) → X₂) → (Fin n₁ → Fin K₂) :=
      fun x a => f₂ (fun b => x (e₂ (a, b)))
    let eOut : ((Fin n₂ → Fin K₁) × (Fin n₁ → Fin K₂)) ≃ Fin (K₁ ^ n₂ * K₂ ^ n₁) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
    let fProd : (Fin (n₁ * n₂) → X₁ × X₂) → Fin (K₁ ^ n₂ * K₂ ^ n₁) :=
      fun xy => eOut (f₁' (fun t => (xy t).1), f₂' (fun t => (xy t).2))
    refine ⟨n₁ * n₂, K₁ ^ n₂ * K₂ ^ n₁, fProd, Nat.mul_pos hn₁ hn₂,
      Nat.mul_pos (Nat.pow_pos hK₁) (Nat.pow_pos hK₂), ?_⟩
    -- prodDist (prodSource P Q) (n₁ * n₂) is equivalent to (prodDist P (n₁*n₂)).prod (prodDist Q (n₁*n₂))
    have hprod_eq : prodDist (prodSource P Q) (n₁ * n₂) =
        ((prodDist P (n₁ * n₂)).prod (prodDist Q (n₁ * n₂))).map
          (fun pq t => (((pq.1 t).1, (pq.2 t).1), fun j => ((pq.1 t).2 j, (pq.2 t).2 j))) := by
      let eAll : ((Fin (n₁ * n₂) → X₁ × (∀ j, Y₁ j)) × (Fin (n₁ * n₂) → X₂ × (∀ j, Y₂ j))) ≃
          (Fin (n₁ * n₂) → (X₁ × X₂) × (∀ j, Y₁ j × Y₂ j)) :=
        { toFun := fun pq t => (((pq.1 t).1, (pq.2 t).1), fun j => ((pq.1 t).2 j, (pq.2 t).2 j))
          invFun := fun z => (fun t => ((z t).1.1, fun j => ((z t).2 j).1),
                              fun t => ((z t).1.2, fun j => ((z t).2 j).2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      classical
      apply ProbDist.ext_pmf
      funext z
      dsimp only [ProbDist.map, ProbDist.prod]
      rw [Finset.sum_eq_single (eAll.symm z)]
      · rw [if_pos (by simp [eAll])]
        simp only [prodDist, eAll, Equiv.coe_fn_symm_mk]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        -- prodSource P Q pmf at z t equals P.pmf * Q.pmf
        let eOne : ((X₁ × (∀ j, Y₁ j)) × (X₂ × (∀ j, Y₂ j))) ≃ ((X₁ × X₂) × (∀ j, Y₁ j × Y₂ j)) :=
          { toFun := fun pq => ((pq.1.1, pq.2.1), fun j => (pq.1.2 j, pq.2.2 j))
            invFun := fun w => ((w.1.1, fun j => (w.2 j).1), (w.1.2, fun j => (w.2 j).2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        dsimp only [prodSource, ProbDist.map]
        rw [Finset.sum_eq_single (eOne.symm (z t))]
        · rw [if_pos (by simp [eOne])]; rfl
        · intro pq _ hne
          have hne' : ((pq.1.1, pq.2.1), fun j => (pq.1.2 j, pq.2.2 j)) ≠ z t := fun h =>
            hne (by rw [← h]; exact (eOne.symm_apply_apply pq).symm)
          rw [if_neg hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro pq _ hne
        have hne' : (fun t => (((pq.1 t).1, (pq.2 t).1), fun j => ((pq.1 t).2 j, (pq.2 t).2 j))) ≠ z := fun h =>
          hne (by rw [← h]; exact (eAll.symm_apply_apply pq).symm)
        rw [if_neg hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Helper: conditional entropy of independent product splits additively
    have hsplit_ce : ∀ {α₁ α₂ : Type} [Fintype α₁] [Fintype α₂]
        (g₁ : X₁ × (∀ j, Y₁ j) → α₁) (g₂ : X₂ × (∀ j, Y₂ j) → α₂),
        condEntropy ((prodDist (prodSource P Q) (n₁ * n₂)).map (fun z =>
          (fun t => (g₁ ((z t).1.1, fun j => ((z t).2 j).1), g₂ ((z t).1.2, fun j => ((z t).2 j).2)),
           fProd (fun t => (z t).1)))) =
        (n₂ : ℝ) * condEntropy ((prodDist P n₁).map (fun z => (fun t => g₁ (z t), f₁ (fun t => (z t).1)))) +
        (n₁ : ℝ) * condEntropy ((prodDist Q n₂).map (fun z => (fun t => g₂ (z t), f₂ (fun t => (z t).1)))) := by
      intro α₁ α₂ _ _ g₁ g₂
      rw [hprod_eq, InfoTheory.Bridge.map_comp_eq]
      let eZ : (Fin (n₁ * n₂) → α₁ × α₂) ≃ ((Fin (n₁ * n₂) → α₁) × (Fin (n₁ * n₂) → α₂)) :=
        Equiv.arrowProdEquivProdArrow _ _ _
      have h1 := condEntropy_map_prodCongr
        (((prodDist P (n₁ * n₂)).prod (prodDist Q (n₁ * n₂))).map (fun pq =>
          ((fun t => g₁ (pq.1 t), fun t => g₂ (pq.2 t)), (f₁' (fun t => (pq.1 t).1), f₂' (fun t => (pq.2 t).1)))))
        eZ.symm eOut
      have hmap_eq : (((prodDist P (n₁ * n₂)).prod (prodDist Q (n₁ * n₂))).map (fun pq =>
            (fun t => (g₁ (pq.1 t), g₂ (pq.2 t)), fProd (fun t => ((pq.1 t).1, (pq.2 t).1))))) =
          (((prodDist P (n₁ * n₂)).prod (prodDist Q (n₁ * n₂))).map (fun pq =>
            ((fun t => g₁ (pq.1 t), fun t => g₂ (pq.2 t)), (f₁' (fun t => (pq.1 t).1), f₂' (fun t => (pq.2 t).1))))).map
            (fun ab => (eZ.symm ab.1, eOut ab.2)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [show ((prodDist P (n₁ * n₂)).prod (prodDist Q (n₁ * n₂))).map
            ((fun z => (fun t => (g₁ ((z t).1.1, fun j => ((z t).2 j).1), g₂ ((z t).1.2, fun j => ((z t).2 j).2)),
              fProd (fun t => (z t).1))) ∘
              (fun pq t => (((pq.1 t).1, (pq.2 t).1), fun j => ((pq.1 t).2 j, (pq.2 t).2 j)))) =
          ((prodDist P (n₁ * n₂)).prod (prodDist Q (n₁ * n₂))).map (fun pq =>
            (fun t => (g₁ (pq.1 t), g₂ (pq.2 t)), fProd (fun t => ((pq.1 t).1, (pq.2 t).1)))) from rfl]
      rw [hmap_eq, h1]
      -- Now apply condEntropy_prod!
      have hprod_map : ((prodDist P (n₁ * n₂)).prod (prodDist Q (n₁ * n₂))).map (fun pq =>
            ((fun t => g₁ (pq.1 t), fun t => g₂ (pq.2 t)), (f₁' (fun t => (pq.1 t).1), f₂' (fun t => (pq.2 t).1)))) =
          (((prodDist P (n₁ * n₂)).map (fun z => (fun t => g₁ (z t), f₁' (fun t => (z t).1)))).prod
           ((prodDist Q (n₁ * n₂)).map (fun z => (fun t => g₂ (z t), f₂' (fun t => (z t).1))))).map
            (fun ab => ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2))) := by
        rw [probDist_map_prod, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hprod_map, condEntropy_prod]
      -- Each factor is an i.i.d. n₂-fold / n₁-fold repetition!
      have hfac1 : condEntropy ((prodDist P (n₁ * n₂)).map (fun z => (fun t => g₁ (z t), f₁' (fun t => (z t).1)))) =
          (n₂ : ℝ) * condEntropy ((prodDist P n₁).map (fun z => (fun t => g₁ (z t), f₁ (fun t => (z t).1)))) := by
        have hP_rep : prodDist P (n₁ * n₂) =
            (prodDist (prodDist P n₁) n₂).map (fun z t => z (e₁.symm t).1 (e₁.symm t).2) := by
          let eW : (Fin n₂ → Fin n₁ → X₁ × (∀ j, Y₁ j)) ≃ (Fin (n₁ * n₂) → X₁ × (∀ j, Y₁ j)) :=
            { toFun := fun z t => z (e₁.symm t).1 (e₁.symm t).2
              invFun := fun w a b => w (e₁ (a, b))
              left_inv := fun _ => by funext a b; simp
              right_inv := fun _ => by funext t; simp }
          apply ProbDist.ext_pmf; funext w
          dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single (eW.symm w)]
          · rw [if_pos (by funext t; exact congrFun (eW.apply_symm_apply w) t)]
            simp only [prodDist, eW, Equiv.coe_fn_symm_mk]
            rw [← Fintype.prod_prod_type']
            exact (Fintype.prod_equiv e₁ _ _ (fun _ => rfl)).symm
          · intro z _ hne
            have : (fun t => z (e₁.symm t).1 (e₁.symm t).2) ≠ w := fun h => hne (by rw [← h]; exact (eW.symm_apply_apply z).symm)
            rw [if_neg this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hP_rep, InfoTheory.Bridge.map_comp_eq]
        let eA : (Fin n₂ → Fin n₁ → α₁) ≃ (Fin (n₁ * n₂) → α₁) :=
          { toFun := fun w t => w (e₁.symm t).1 (e₁.symm t).2
            invFun := fun z a b => z (e₁ (a, b))
            left_inv := fun _ => by funext a b; simp
            right_inv := fun _ => by funext t; simp }
        have hcomp : (prodDist (prodDist P n₁) n₂).map ((fun z => (fun t => g₁ (z t), f₁' (fun t => (z t).1))) ∘
              (fun z t => z (e₁.symm t).1 (e₁.symm t).2)) =
            ((prodDist (prodDist P n₁) n₂).map (fun z =>
              (fun a b => g₁ (z a b), fun a => f₁ (fun b => (z a b).1)))).map
              (fun ab => (eA ab.1, ab.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; congr 1; funext z
          exact Prod.ext rfl (funext fun a => by simp [f₁'])
        have hceA := condEntropy_map_prodCongr ((prodDist (prodDist P n₁) n₂).map (fun z =>
              (fun a b => g₁ (z a b), fun a => f₁ (fun b => (z a b).1)))) eA (Equiv.refl _)
        have hceA' : condEntropy (((prodDist (prodDist P n₁) n₂).map (fun z =>
              (fun a b => g₁ (z a b), fun a => f₁ (fun b => (z a b).1)))).map (fun ab => (eA ab.1, ab.2))) =
            condEntropy ((prodDist (prodDist P n₁) n₂).map (fun z =>
              (fun a b => g₁ (z a b), fun a => f₁ (fun b => (z a b).1)))) := hceA
        rw [hcomp, hceA']
        have hpair : (prodDist (prodDist P n₁) n₂).map (fun z =>
              (fun a b => g₁ (z a b), fun a => f₁ (fun b => (z a b).1))) =
            (prodDist ((prodDist P n₁).map (fun z => (fun b => g₁ (z b), f₁ (fun b => (z b).1)))) n₂).map
              (fun w => (fun a => (w a).1, fun a => (w a).2)) := by
          rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hpair, condEntropy_prodDist_pair]
      have hfac2 : condEntropy ((prodDist Q (n₁ * n₂)).map (fun z => (fun t => g₂ (z t), f₂' (fun t => (z t).1)))) =
          (n₁ : ℝ) * condEntropy ((prodDist Q n₂).map (fun z => (fun t => g₂ (z t), f₂ (fun t => (z t).1)))) := by
        have hQ_rep : prodDist Q (n₁ * n₂) =
            (prodDist (prodDist Q n₂) n₁).map (fun z t => z (e₂.symm t).1 (e₂.symm t).2) := by
          let eW : (Fin n₁ → Fin n₂ → X₂ × (∀ j, Y₂ j)) ≃ (Fin (n₁ * n₂) → X₂ × (∀ j, Y₂ j)) :=
            { toFun := fun z t => z (e₂.symm t).1 (e₂.symm t).2
              invFun := fun w a b => w (e₂ (a, b))
              left_inv := fun _ => by funext a b; simp
              right_inv := fun _ => by funext t; simp }
          apply ProbDist.ext_pmf; funext w
          dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single (eW.symm w)]
          · rw [if_pos (by funext t; exact congrFun (eW.apply_symm_apply w) t)]
            simp only [prodDist, eW, Equiv.coe_fn_symm_mk]
            rw [← Fintype.prod_prod_type']
            exact (Fintype.prod_equiv e₂ _ _ (fun _ => rfl)).symm
          · intro z _ hne
            have : (fun t => z (e₂.symm t).1 (e₂.symm t).2) ≠ w := fun h => hne (by rw [← h]; exact (eW.symm_apply_apply z).symm)
            rw [if_neg this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hQ_rep, InfoTheory.Bridge.map_comp_eq]
        let eA : (Fin n₁ → Fin n₂ → α₂) ≃ (Fin (n₁ * n₂) → α₂) :=
          { toFun := fun w t => w (e₂.symm t).1 (e₂.symm t).2
            invFun := fun z a b => z (e₂ (a, b))
            left_inv := fun _ => by funext a b; simp
            right_inv := fun _ => by funext t; simp }
        have hcomp : (prodDist (prodDist Q n₂) n₁).map ((fun z => (fun t => g₂ (z t), f₂' (fun t => (z t).1))) ∘
              (fun z t => z (e₂.symm t).1 (e₂.symm t).2)) =
            ((prodDist (prodDist Q n₂) n₁).map (fun z =>
              (fun a b => g₂ (z a b), fun a => f₂ (fun b => (z a b).1)))).map
              (fun ab => (eA ab.1, ab.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; congr 1; funext z
          exact Prod.ext rfl (funext fun a => by simp [f₂'])
        have hceA := condEntropy_map_prodCongr ((prodDist (prodDist Q n₂) n₁).map (fun z =>
              (fun a b => g₂ (z a b), fun a => f₂ (fun b => (z a b).1)))) eA (Equiv.refl _)
        have hceA' : condEntropy (((prodDist (prodDist Q n₂) n₁).map (fun z =>
              (fun a b => g₂ (z a b), fun a => f₂ (fun b => (z a b).1)))).map (fun ab => (eA ab.1, ab.2))) =
            condEntropy ((prodDist (prodDist Q n₂) n₁).map (fun z =>
              (fun a b => g₂ (z a b), fun a => f₂ (fun b => (z a b).1)))) := hceA
        rw [hcomp, hceA']
        have hpair : (prodDist (prodDist Q n₂) n₁).map (fun z =>
              (fun a b => g₂ (z a b), fun a => f₂ (fun b => (z a b).1))) =
            (prodDist ((prodDist Q n₂).map (fun z => (fun b => g₂ (z b), f₂ (fun b => (z b).1)))) n₁).map
              (fun w => (fun a => (w a).1, fun a => (w a).2)) := by
          rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hpair, condEntropy_prodDist_pair]
      rw [hfac1, hfac2]
    have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
    have hn2_pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Pi.add_apply, kSourceTuple, Fin.cases_zero]
      have hce := hsplit_ce Prod.fst Prod.fst
      push_cast; rw [hce]; field_simp [hn1_pos.ne', hn2_pos.ne']
    · intro j
      simp only [Pi.add_apply, kSourceTuple, Fin.cases_succ]
      have hce := hsplit_ce (fun t => t.2 j) (fun t => t.2 j)
      push_cast; rw [hce]; field_simp [hn1_pos.ne', hn2_pos.ne']
  -- Pass from kSourceSet to closure = kSourceRegion via continuity of addition
  rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  have hmem : (v₁, v₂) ∈ closure (kSourceSet P ×ˢ kSourceSet Q) := by
    rw [closure_prod_eq]; exact ⟨hv₁, hv₂⟩
  have hcont : Continuous (fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => p.1 + p.2) :=
    continuous_add
  have himg := image_closure_subset_closure_image hcont ⟨(v₁, v₂), hmem, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
  exact hset ⟨a, ha, b, hb, rfl⟩

/-- Helper: disjoint union of two `Fin`-indexed families for product parallel binning. -/
def finAppendType {d₁ d₂ : ℕ} (V₁ : Fin d₁ → Type) (V₂ : Fin d₂ → Type) (l : Fin (d₁ + d₂)) : Type :=
  Fin.addCases V₁ V₂ l

instance instFintypeFinAppend {d₁ d₂ : ℕ} {V₁ : Fin d₁ → Type} {V₂ : Fin d₂ → Type}
    [∀ l, Fintype (V₁ l)] [∀ l, Fintype (V₂ l)] (l : Fin (d₁ + d₂)) :
    Fintype (finAppendType V₁ V₂ l) :=
  Fin.addCases (motive := fun l => Fintype (finAppendType V₁ V₂ l))
    (fun l => by dsimp only [finAppendType]; rw [Fin.addCases_left]; infer_instance)
    (fun l => by dsimp only [finAppendType]; rw [Fin.addCases_right]; infer_instance) l

instance instDecEqFinAppend {d₁ d₂ : ℕ} {V₁ : Fin d₁ → Type} {V₂ : Fin d₂ → Type}
    [∀ l, DecidableEq (V₁ l)] [∀ l, DecidableEq (V₂ l)] (l : Fin (d₁ + d₂)) :
    DecidableEq (finAppendType V₁ V₂ l) :=
  Fin.addCases (motive := fun l => DecidableEq (finAppendType V₁ V₂ l))
    (fun l => by dsimp only [finAppendType]; rw [Fin.addCases_left]; infer_instance)
    (fun l => by dsimp only [finAppendType]; rw [Fin.addCases_right]; infer_instance) l

/-- Split a dependent tuple on `Fin (d₁ + d₂)` into its left `Fin d₁` and right `Fin d₂` parts. -/
def finAppendEquiv {d₁ d₂ : ℕ} (V₁ : Fin d₁ → Type) (V₂ : Fin d₂ → Type) :
    ((∀ l : Fin d₁, V₁ l) × (∀ l : Fin d₂, V₂ l)) ≃ (∀ l : Fin (d₁ + d₂), finAppendType V₁ V₂ l) where
  toFun p l :=
    Fin.addCases (motive := fun l => finAppendType V₁ V₂ l)
      (fun i => (show V₁ i = finAppendType V₁ V₂ (Fin.castAdd d₂ i) by unfold finAppendType; rw [Fin.addCases_left]) ▸ p.1 i)
      (fun j => (show V₂ j = finAppendType V₁ V₂ (Fin.natAdd d₁ j) by unfold finAppendType; rw [Fin.addCases_right]) ▸ p.2 j) l
  invFun f :=
    (fun i => (show finAppendType V₁ V₂ (Fin.castAdd d₂ i) = V₁ i by unfold finAppendType; rw [Fin.addCases_left]) ▸ f (Fin.castAdd d₂ i),
     fun j => (show finAppendType V₁ V₂ (Fin.natAdd d₁ j) = V₂ j by unfold finAppendType; rw [Fin.addCases_right]) ▸ f (Fin.natAdd d₁ j))
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp only [Fin.addCases_left, eqRec_eq_cast, cast_cast, cast_eq]
    · simp only [Fin.addCases_right, eqRec_eq_cast, cast_cast, cast_eq]
  right_inv f := by
    funext l
    refine Fin.addCases (motive := fun l =>
      Fin.addCases (motive := fun l => finAppendType V₁ V₂ l)
        (fun i => (show V₁ i = finAppendType V₁ V₂ (Fin.castAdd d₂ i) by unfold finAppendType; rw [Fin.addCases_left]) ▸
          ((show finAppendType V₁ V₂ (Fin.castAdd d₂ i) = V₁ i by unfold finAppendType; rw [Fin.addCases_left]) ▸ f (Fin.castAdd d₂ i)))
        (fun j => (show V₂ j = finAppendType V₁ V₂ (Fin.natAdd d₁ j) by unfold finAppendType; rw [Fin.addCases_right]) ▸
          ((show finAppendType V₁ V₂ (Fin.natAdd d₁ j) = V₂ j by unfold finAppendType; rw [Fin.addCases_right]) ▸ f (Fin.natAdd d₁ j))) l = f l)
      (fun i => by simp only [Fin.addCases_left, eqRec_eq_cast, cast_cast, cast_eq])
      (fun j => by simp only [Fin.addCases_right, eqRec_eq_cast, cast_cast, cast_eq]) l

/-- Product `parallelPhi` splits additively over independent factors. -/
lemma parallelPhi_prod {d₁ d₂ : ℕ} {V₁ : Fin d₁ → Type} {V₂ : Fin d₂ → Type} {Ω₁ Ω₂ : Type}
    [∀ l, Fintype (V₁ l)] [∀ l, Fintype (V₂ l)] [Fintype Ω₁] [Fintype Ω₂]
    (J₁ : ProbDist ((∀ l : Fin d₁, V₁ l) × Ω₁))
    (J₂ : ProbDist ((∀ l : Fin d₂, V₂ l) × Ω₂))
    (R₁ : Fin d₁ → ℝ) (R₂ : Fin d₂ → ℝ) :
    parallelPhi ((J₁.prod J₂).map (fun p => (finAppendEquiv V₁ V₂ (p.1.1, p.2.1), (p.1.2, p.2.2))))
      (Fin.append R₁ R₂) =
    parallelPhi J₁ R₁ + parallelPhi J₂ R₂ := by
  unfold parallelPhi
  -- Bijection between S : Finset (Fin (d₁ + d₂)) and (S₁ : Finset (Fin d₁), S₂ : Finset (Fin d₂))
  let splitS : Finset (Fin (d₁ + d₂)) → Finset (Fin d₁) × Finset (Fin d₂) := fun S =>
    (Finset.univ.filter (fun l => Fin.castAdd d₂ l ∈ S),
     Finset.univ.filter (fun l => Fin.natAdd d₁ l ∈ S))
  let joinS : Finset (Fin d₁) × Finset (Fin d₂) → Finset (Fin (d₁ + d₂)) := fun S12 =>
    S12.1.map ⟨Fin.castAdd d₂, Fin.castAdd_injective d₁ d₂⟩ ∪
    S12.2.map ⟨Fin.natAdd d₁, Fin.natAdd_injective d₂ d₁⟩
  have hterm : ∀ S : Finset (Fin (d₁ + d₂)),
      let (S₁, S₂) := splitS S
      condEntropy (((J₁.prod J₂).map (fun p =>
        (finAppendEquiv V₁ V₂ (p.1.1, p.2.1), (p.1.2, p.2.2)))).map
        (fun t => ((fun l : S => t.1 l.1), t.2))) + ∑ l ∈ Sᶜ, Fin.append R₁ R₂ l =
      (condEntropy (J₁.map (fun t => ((fun l : S₁ => t.1 l.1), t.2))) + ∑ l ∈ S₁ᶜ, R₁ l) +
      (condEntropy (J₂.map (fun t => ((fun l : S₂ => t.1 l.1), t.2))) + ∑ l ∈ S₂ᶜ, R₂ l) := by
    intro S
    dsimp only [splitS]
    set S₁ := Finset.univ.filter (fun l : Fin d₁ => Fin.castAdd d₂ l ∈ S)
    set S₂ := Finset.univ.filter (fun l : Fin d₂ => Fin.natAdd d₁ l ∈ S)
    -- Sum of R over Sᶜ splits as sum over S₁ᶜ + sum over S₂ᶜ
    have hRsplit : ∑ l ∈ Sᶜ, Fin.append R₁ R₂ l = (∑ l ∈ S₁ᶜ, R₁ l) + (∑ l ∈ S₂ᶜ, R₂ l) := by
      have h1 : ∀ {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) (g : α → ℝ),
          ∑ a ∈ A, g a = ∑ a : α, if a ∈ A then g a else 0 := fun A g => by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1 Sᶜ, h1 S₁ᶜ, h1 S₂ᶜ, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        simp [S₁, Fin.append_left]
      · refine Finset.sum_congr rfl fun l _ => ?_
        simp [S₂, Fin.append_right]
    -- condEntropy splits via condEntropy_prod!
    have hce_split : condEntropy (((J₁.prod J₂).map (fun p =>
          (finAppendEquiv V₁ V₂ (p.1.1, p.2.1), (p.1.2, p.2.2)))).map
          (fun t => ((fun l : S => t.1 l.1), t.2))) =
        condEntropy (J₁.map (fun t => ((fun l : S₁ => t.1 l.1), t.2))) +
        condEntropy (J₂.map (fun t => ((fun l : S₂ => t.1 l.1), t.2))) := by
      rw [InfoTheory.Bridge.map_comp_eq]
      let eSub : ((∀ l : S₁, V₁ l.1) × (∀ l : S₂, V₂ l.1)) ≃ (∀ l : S, finAppendType V₁ V₂ l.1) :=
        { toFun := fun p ⟨l, hl⟩ =>
            Fin.addCases (motive := fun l => l ∈ S → finAppendType V₁ V₂ l)
              (fun i hi => (show V₁ i = finAppendType V₁ V₂ (Fin.castAdd d₂ i) by unfold finAppendType; rw [Fin.addCases_left]) ▸
                p.1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
              (fun j hj => (show V₂ j = finAppendType V₁ V₂ (Fin.natAdd d₁ j) by unfold finAppendType; rw [Fin.addCases_right]) ▸
                p.2 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩) l hl
          invFun := fun f =>
            (fun i => (show finAppendType V₁ V₂ (Fin.castAdd d₂ i.1) = V₁ i.1 by unfold finAppendType; rw [Fin.addCases_left]) ▸
              f ⟨Fin.castAdd d₂ i.1, (Finset.mem_filter.mp i.2).2⟩,
             fun j => (show finAppendType V₁ V₂ (Fin.natAdd d₁ j.1) = V₂ j.1 by unfold finAppendType; rw [Fin.addCases_right]) ▸
              f ⟨Fin.natAdd d₁ j.1, (Finset.mem_filter.mp j.2).2⟩)
          left_inv := fun p => by
            refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨j, hj⟩ => ?_)
            · simp only [Fin.addCases_left, eqRec_eq_cast, cast_cast, cast_eq]
            · simp only [Fin.addCases_right, eqRec_eq_cast, cast_cast, cast_eq]
          right_inv := fun f => by
            funext ⟨l, hl⟩
            refine Fin.addCases (motive := fun l => ∀ hl : l ∈ S,
              Fin.addCases (motive := fun l => l ∈ S → finAppendType V₁ V₂ l)
                (fun i hi => (show V₁ i = finAppendType V₁ V₂ (Fin.castAdd d₂ i) by unfold finAppendType; rw [Fin.addCases_left]) ▸
                  ((show finAppendType V₁ V₂ (Fin.castAdd d₂ i) = V₁ i by unfold finAppendType; rw [Fin.addCases_left]) ▸ f ⟨Fin.castAdd d₂ i, hi⟩))
                (fun j hj => (show V₂ j = finAppendType V₁ V₂ (Fin.natAdd d₁ j) by unfold finAppendType; rw [Fin.addCases_right]) ▸
                  ((show finAppendType V₁ V₂ (Fin.natAdd d₁ j) = V₂ j by unfold finAppendType; rw [Fin.addCases_right]) ▸ f ⟨Fin.natAdd d₁ j, hj⟩)) l hl = f ⟨l, hl⟩)
              (fun i hi => by simp only [Fin.addCases_left, eqRec_eq_cast, cast_cast, cast_eq])
              (fun j hj => by simp only [Fin.addCases_right, eqRec_eq_cast, cast_cast, cast_eq]) l hl }
      have hmap_eq : (J₁.prod J₂).map ((fun t : (∀ l : Fin (d₁ + d₂), finAppendType V₁ V₂ l) × (Ω₁ × Ω₂) => ((fun l : S => t.1 l.1), t.2)) ∘
            (fun p => (finAppendEquiv V₁ V₂ (p.1.1, p.2.1), (p.1.2, p.2.2)))) =
          (((J₁.map (fun t => ((fun l : S₁ => t.1 l.1), t.2))).prod
            (J₂.map (fun t => ((fun l : S₂ => t.1 l.1), t.2)))).map
            (fun ab => ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2)))).map
            (fun ab => (eSub ab.1, ab.2)) := by
        rw [probDist_map_prod, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        congr 1; funext ⟨p₁, p₂⟩
        refine Prod.ext (funext fun ⟨l, hl⟩ => ?_) rfl
        dsimp only [Function.comp_def, finAppendEquiv, eSub]
        revert hl
        refine Fin.addCases (motive := fun l => ∀ hl : l ∈ S,
          Fin.addCases (motive := fun l => finAppendType V₁ V₂ l)
            (fun i => (show V₁ i = finAppendType V₁ V₂ (Fin.castAdd d₂ i) by unfold finAppendType; rw [Fin.addCases_left]) ▸ p₁.1 i)
            (fun j => (show V₂ j = finAppendType V₁ V₂ (Fin.natAdd d₁ j) by unfold finAppendType; rw [Fin.addCases_right]) ▸ p₂.1 j) l =
          Fin.addCases (motive := fun l => l ∈ S → finAppendType V₁ V₂ l)
            (fun i hi => (show V₁ i = finAppendType V₁ V₂ (Fin.castAdd d₂ i) by unfold finAppendType; rw [Fin.addCases_left]) ▸ p₁.1 i)
            (fun j hj => (show V₂ j = finAppendType V₁ V₂ (Fin.natAdd d₁ j) by unfold finAppendType; rw [Fin.addCases_right]) ▸ p₂.1 j) l hl)
          (fun i hi => by simp only [Fin.addCases_left])
          (fun j hj => by simp only [Fin.addCases_right]) l
      have hce_sub := condEntropy_map_prodCongr
        (((J₁.map (fun t => ((fun l : S₁ => t.1 l.1), t.2))).prod
          (J₂.map (fun t => ((fun l : S₂ => t.1 l.1), t.2)))).map
          (fun ab => ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2)))) eSub (Equiv.refl _)
      have hce_sub' : condEntropy ((((J₁.map (fun t => ((fun l : S₁ => t.1 l.1), t.2))).prod
          (J₂.map (fun t => ((fun l : S₂ => t.1 l.1), t.2)))).map
          (fun ab => ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2)))).map (fun ab => (eSub ab.1, ab.2))) = _ := hce_sub
      rw [hmap_eq, hce_sub', condEntropy_prod]
    linarith
  apply le_antisymm
  · obtain ⟨S₁, _, hS₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun S : Finset (Fin d₁) =>
      condEntropy (J₁.map (fun t => ((fun l : S => t.1 l.1), t.2))) + ∑ l ∈ Sᶜ, R₁ l)
    obtain ⟨S₂, _, hS₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun S : Finset (Fin d₂) =>
      condEntropy (J₂.map (fun t => ((fun l : S => t.1 l.1), t.2))) + ∑ l ∈ Sᶜ, R₂ l)
    rw [hS₁, hS₂]
    let S := joinS (S₁, S₂)
    have hsp : splitS S = (S₁, S₂) := by
      refine Prod.ext (by ext l; simp [splitS, joinS, S, Fin.ext_iff]; omega)
        (by ext l; simp [splitS, joinS, S, Fin.ext_iff]; omega)
    have hle := Finset.inf'_le (f := fun S : Finset (Fin (d₁ + d₂)) =>
      condEntropy (((J₁.prod J₂).map (fun p =>
        (finAppendEquiv V₁ V₂ (p.1.1, p.2.1), (p.1.2, p.2.2)))).map
        (fun t => ((fun l : S => t.1 l.1), t.2))) + ∑ l ∈ Sᶜ, Fin.append R₁ R₂ l) (Finset.mem_univ S)
    have ht := hterm S
    rw [hsp] at ht
    linarith
  · rw [Finset.le_inf'_iff]
    intro S _
    have ht := hterm S
    dsimp only [splitS] at ht
    have h1 := Finset.inf'_le (f := fun S₁ : Finset (Fin d₁) =>
      condEntropy (J₁.map (fun t => ((fun l : S₁ => t.1 l.1), t.2))) + ∑ l ∈ S₁ᶜ, R₁ l)
      (Finset.mem_univ (Finset.univ.filter (fun l : Fin d₁ => Fin.castAdd d₂ l ∈ S)))
    have h2 := Finset.inf'_le (f := fun S₂ : Finset (Fin d₂) =>
      condEntropy (J₂.map (fun t => ((fun l : S₂ => t.1 l.1), t.2))) + ∑ l ∈ S₂ᶜ, R₂ l)
      (Finset.mem_univ (Finset.univ.filter (fun l : Fin d₂ => Fin.natAdd d₁ l ∈ S)))
    linarith

/-- Helper: `parallelTuple` of a product channel on `prodSource P Q` equals the sum of `parallelTuple`s. -/
lemma parallelTuple_prod {m : ℕ} {X₁ X₂ : Type} {Y₁ Y₂ : Fin m → Type}
    [Fintype X₁] [Fintype X₂] [∀ j, Fintype (Y₁ j)] [∀ j, Fintype (Y₂ j)]
    (P : ProbDist (X₁ × (∀ j : Fin m, Y₁ j)))
    (Q : ProbDist (X₂ × (∀ j : Fin m, Y₂ j)))
    {d₁ d₂ : ℕ} {V₁ : Fin d₁ → Type} {V₂ : Fin d₂ → Type}
    [∀ l, Fintype (V₁ l)] [∀ l, Fintype (V₂ l)]
    (K₁ : Channel X₁ (∀ l : Fin d₁, V₁ l)) (K₂ : Channel X₂ (∀ l : Fin d₂, V₂ l))
    (R₁ : Fin d₁ → ℝ) (R₂ : Fin d₂ → ℝ) :
    let Kprod : Channel (X₁ × X₂) (∀ l : Fin (d₁ + d₂), finAppendType V₁ V₂ l) :=
      fun x => ((K₁ x.1).prod (K₂ x.2)).map (finAppendEquiv V₁ V₂)
    parallelTuple (prodSource P Q) Kprod (Fin.append R₁ R₂) =
      parallelTuple P K₁ R₁ + parallelTuple Q K₂ R₂ := by
  intro Kprod
  -- Relate coupleAux (prodSource P Q) Kprod to (coupleAux P K₁).prod (coupleAux Q K₂)
  have hcouple : coupleAux (prodSource P Q) Kprod =
      ((coupleAux P K₁).prod (coupleAux Q K₂)).map (fun pq =>
        (finAppendEquiv V₁ V₂ (pq.1.1, pq.2.1),
         ((pq.1.2.1, pq.2.2.1), fun j => (pq.1.2.2 j, pq.2.2.2 j)))) := by
    let eAll : (((∀ l, V₁ l) × X₁ × (∀ j, Y₁ j)) × ((∀ l, V₂ l) × X₂ × (∀ j, Y₂ j))) ≃
        ((∀ l, finAppendType V₁ V₂ l) × (X₁ × X₂) × (∀ j, Y₁ j × Y₂ j)) :=
      { toFun := fun pq => (finAppendEquiv V₁ V₂ (pq.1.1, pq.2.1),
          ((pq.1.2.1, pq.2.2.1), fun j => (pq.1.2.2 j, pq.2.2.2 j)))
        invFun := fun z =>
          ((((finAppendEquiv V₁ V₂).symm z.1).1, (z.2.1.1, fun j => (z.2.2 j).1)),
           (((finAppendEquiv V₁ V₂).symm z.1).2, (z.2.1.2, fun j => (z.2.2 j).2)))
        left_inv := fun ⟨⟨v₁, x₁, y₁⟩, ⟨v₂, x₂, y₂⟩⟩ => by
          dsimp only
          have h := (finAppendEquiv V₁ V₂).symm_apply_apply (v₁, v₂)
          rw [Prod.ext_iff] at h; rcases h with ⟨h1, h2⟩
          exact Prod.ext (Prod.ext h1 rfl) (Prod.ext h2 rfl)
        right_inv := fun ⟨v, ⟨x₁, x₂⟩, y⟩ => by
          dsimp only
          exact Prod.ext ((finAppendEquiv V₁ V₂).apply_symm_apply v) rfl }
    classical
    apply ProbDist.ext_pmf
    funext ⟨v, ⟨x₁, x₂⟩, y⟩
    dsimp only [coupleAux, ProbDist.map, ProbDist.prod]
    rw [Finset.sum_eq_single (eAll.symm (v, (x₁, x₂), y))]
    · rw [if_pos (by simp [eAll])]
      have hPQ : (prodSource P Q).pmf ((x₁, x₂), y) =
          P.pmf (x₁, fun j => (y j).1) * Q.pmf (x₂, fun j => (y j).2) := by
        let eOne : ((X₁ × (∀ j, Y₁ j)) × (X₂ × (∀ j, Y₂ j))) ≃ ((X₁ × X₂) × (∀ j, Y₁ j × Y₂ j)) :=
          { toFun := fun pq => ((pq.1.1, pq.2.1), fun j => (pq.1.2 j, pq.2.2 j))
            invFun := fun w => ((w.1.1, fun j => (w.2 j).1), (w.1.2, fun j => (w.2 j).2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        dsimp only [prodSource, ProbDist.map]
        rw [Finset.sum_eq_single (eOne.symm ((x₁, x₂), y))]
        · rw [if_pos (by simp [eOne])]; rfl
        · intro pq _ hne
          have hne' : ((pq.1.1, pq.2.1), fun j => (pq.1.2 j, pq.2.2 j)) ≠ ((x₁, x₂), y) := fun h =>
            hne (by rw [← h]; exact (eOne.symm_apply_apply pq).symm)
          rw [if_neg hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hKp : (Kprod (x₁, x₂)).pmf v =
          (K₁ x₁).pmf ((finAppendEquiv V₁ V₂).symm v).1 * (K₂ x₂).pmf ((finAppendEquiv V₁ V₂).symm v).2 := by
        dsimp only [Kprod, ProbDist.map]
        rw [Finset.sum_eq_single ((finAppendEquiv V₁ V₂).symm v)]
        · rw [if_pos ((finAppendEquiv V₁ V₂).apply_symm_apply v)]; rfl
        · intro vv _ hne
          have : finAppendEquiv V₁ V₂ vv ≠ v := fun h =>
            hne (by rw [← h]; exact ((finAppendEquiv V₁ V₂).symm_apply_apply vv).symm)
          rw [if_neg this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hPQ, hKp]
      dsimp only [coupleAux, eAll, Equiv.coe_fn_symm_mk]
      ring
    · intro pq _ hne
      have hne' : ((finAppendEquiv V₁ V₂) (pq.1.1, pq.2.1), (pq.1.2.1, pq.2.2.1), fun j => (pq.1.2.2 j, pq.2.2.2 j)) ≠
          (v, (x₁, x₂), y) := fun h => hne (by rw [← h]; exact (eAll.symm_apply_apply pq).symm)
      rw [if_neg hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  -- PhiConst splits
  have hphiC : parallelPhiConst ((coupleAux (prodSource P Q) Kprod).map fun t => t.1) (Fin.append R₁ R₂) =
      parallelPhiConst ((coupleAux P K₁).map fun t => t.1) R₁ +
      parallelPhiConst ((coupleAux Q K₂).map fun t => t.1) R₂ := by
    have h1 := parallelPhi_prod
      ((coupleAux P K₁).map (fun t => (t.1, ())))
      ((coupleAux Q K₂).map (fun t => (t.1, ()))) R₁ R₂
    rw [parallelPhi_unit_eq_const, parallelPhi_unit_eq_const] at h1
    have hfst1 : ((coupleAux P K₁).map (fun t => (t.1, ()))).fst = (coupleAux P K₁).map fun t => t.1 := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst2 : ((coupleAux Q K₂).map (fun t => (t.1, ()))).fst = (coupleAux Q K₂).map fun t => t.1 := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hfst1, hfst2] at h1
    rw [← h1]
    have hlhs : parallelPhiConst ((coupleAux (prodSource P Q) Kprod).map fun t => t.1) (Fin.append R₁ R₂) =
        parallelPhi (((coupleAux P K₁).map (fun t => (t.1, ()))).prod ((coupleAux Q K₂).map (fun t => (t.1, ()))) |>.map
          (fun p => (finAppendEquiv V₁ V₂ (p.1.1, p.2.1), (p.1.2, p.2.2)))) (Fin.append R₁ R₂) := by
      have heUnit : (Unit × Unit) ≃ Unit :=
        { toFun := fun _ => (), invFun := fun _ => ((), ()), left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
      have hfst0 : ((coupleAux (prodSource P Q) Kprod).map (fun t => (t.1, ()))).fst =
          (coupleAux (prodSource P Q) Kprod).map fun t => t.1 := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [← hfst0, ← parallelPhi_unit_eq_const]
      unfold parallelPhi
      refine Finset.inf'_congr (Finset.univ_nonempty) rfl fun S _ => ?_
      congr 1
      rw [hcouple, probDist_map_prod, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
        InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      have := condEntropy_map_prodCongr
        (((coupleAux P K₁).prod (coupleAux Q K₂)).map (fun pq =>
          ((fun l : S => finAppendEquiv V₁ V₂ (pq.1.1, pq.2.1) l.1), ((), ()))))
        (Equiv.refl _) heUnit
      rw [InfoTheory.Bridge.map_comp_eq] at this
      exact this
    exact hlhs
  -- Coordinate-wise equality
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [Pi.add_apply, parallelTuple, Fin.cases_zero, hphiC]
    have hHX : sourceHX (prodSource P Q) = sourceHX P + sourceHX Q := by
      unfold sourceHX
      have hm : (prodSource P Q).fst = P.fst.prod Q.fst := by
        rw [fst_eq_map, fst_eq_map, fst_eq_map, probDist_map_prod]
        dsimp only [prodSource]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hm, InfoTheory.Bridge.shannonEntropy_prod]
    have hphiX : parallelPhi ((coupleAux (prodSource P Q) Kprod).map (fun t => (t.1, t.2.1))) (Fin.append R₁ R₂) =
        parallelPhi ((coupleAux P K₁).map (fun t => (t.1, t.2.1))) R₁ +
        parallelPhi ((coupleAux Q K₂).map (fun t => (t.1, t.2.1))) R₂ := by
      rw [← parallelPhi_prod, probDist_map_prod, hcouple,
        InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      rfl
    rw [hHX, hphiX]; ring
  · intro j
    simp only [Pi.add_apply, parallelTuple, Fin.cases_succ, hphiC]
    have hHY : sourceHY (prodSource P Q) j = sourceHY P j + sourceHY Q j := by
      unfold sourceHY
      have hm : (prodSource P Q).map (fun t => t.2 j) =
          (P.map (fun t => t.2 j)).prod (Q.map (fun t => t.2 j)) := by
        rw [probDist_map_prod]; dsimp only [prodSource]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hm, InfoTheory.Bridge.shannonEntropy_prod]
    have hphiY : parallelPhi ((coupleAux (prodSource P Q) Kprod).map (fun t => (t.1, t.2.2 j))) (Fin.append R₁ R₂) =
        parallelPhi ((coupleAux P K₁).map (fun t => (t.1, t.2.2 j))) R₁ +
        parallelPhi ((coupleAux Q K₂).map (fun t => (t.1, t.2.2 j))) R₂ := by
      rw [← parallelPhi_prod, probDist_map_prod, hcouple,
        InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      rfl
    rw [hHY, hphiY]; ring

/-- **Theorem 2(c) (`thm:parallel`)**: `RparStoch P + RparStoch Q ⊆ RparStoch (prodSource P Q)`. -/
theorem RparStoch_prod_superadd {m : ℕ} {X₁ X₂ : Type} {Y₁ Y₂ : Fin m → Type}
    [Fintype X₁] [Fintype X₂] [∀ j, Fintype (Y₁ j)] [∀ j, Fintype (Y₂ j)]
    (P : ProbDist (X₁ × (∀ j : Fin m, Y₁ j)))
    (Q : ProbDist (X₂ × (∀ j : Fin m, Y₂ j))) :
    RparStoch P + RparStoch Q ⊆ RparStoch (prodSource P Q) := by
  rintro _ ⟨_, ⟨d₁, hd₁, V₁, _, K₁, R₁, hR₁, rfl⟩, _, ⟨d₂, hd₂, V₂, _, K₂, R₂, hR₂, rfl⟩, rfl⟩
  refine ⟨d₁ + d₂, by omega, finAppendType V₁ V₂, inferInstance,
    fun x => ((K₁ x.1).prod (K₂ x.2)).map (finAppendEquiv V₁ V₂),
    Fin.append R₁ R₂, ?_, (parallelTuple_prod P Q K₁ K₂ R₁ R₂).symm⟩
  intro l
  refine Fin.addCases (fun l₁ => ?_) (fun l₂ => ?_) l
  · rw [Fin.append_left]; exact hR₁ l₁
  · rw [Fin.append_right]; exact hR₂ l₂

/-- **Theorem 2(c) (`thm:parallel`)**: `RparDet P + RparDet Q ⊆ RparDet (prodSource P Q)`. -/
theorem RparDet_prod_superadd {m : ℕ} {X₁ X₂ : Type} {Y₁ Y₂ : Fin m → Type}
    [Fintype X₁] [Fintype X₂] [∀ j, Fintype (Y₁ j)] [∀ j, Fintype (Y₂ j)]
    (P : ProbDist (X₁ × (∀ j : Fin m, Y₁ j)))
    (Q : ProbDist (X₂ × (∀ j : Fin m, Y₂ j))) :
    RparDet P + RparDet Q ⊆ RparDet (prodSource P Q) := by
  rintro _ ⟨_, ⟨d₁, hd₁, V₁, _, _, g₁, R₁, hR₁, rfl⟩, _, ⟨d₂, hd₂, V₂, _, _, g₂, R₂, hR₂, rfl⟩, rfl⟩
  let gProd : ∀ l : Fin (d₁ + d₂), X₁ × X₂ → finAppendType V₁ V₂ l :=
    fun l x => finAppendEquiv V₁ V₂ (fun l₁ => g₁ l₁ x.1, fun l₂ => g₂ l₂ x.2) l
  have hdet_eq : (fun x : X₁ × X₂ =>
        ((detChannel (fun x₁ l₁ => g₁ l₁ x₁) x.1).prod
         (detChannel (fun x₂ l₂ => g₂ l₂ x₂) x.2)).map (finAppendEquiv V₁ V₂)) =
      detChannel (fun x l => gProd l x) := by
    funext ⟨x₁, x₂⟩
    apply ProbDist.ext_pmf
    funext v
    dsimp only [detChannel, pointMass, ProbDist.map, ProbDist.prod, gProd]
    rw [Finset.sum_eq_single ((fun l₁ => g₁ l₁ x₁), (fun l₂ => g₂ l₂ x₂))]
    · by_cases h : finAppendEquiv V₁ V₂ (fun l₁ => g₁ l₁ x₁, fun l₂ => g₂ l₂ x₂) = v
      · simp [h]
      · have h' : v ≠ finAppendEquiv V₁ V₂ (fun l₁ => g₁ l₁ x₁, fun l₂ => g₂ l₂ x₂) := Ne.symm h
        simp [h, h']
    · intro p _ hne
      have : (if p.1 = fun l₁ => g₁ l₁ x₁ then (1 : ℝ) else 0) *
          (if p.2 = fun l₂ => g₂ l₂ x₂ then 1 else 0) = 0 := by
        by_cases h1 : p.1 = fun l₁ => g₁ l₁ x₁
        · have h2 : p.2 ≠ fun l₂ => g₂ l₂ x₂ := fun h2 => hne (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1]
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨d₁ + d₂, by omega, finAppendType V₁ V₂, inferInstance, inferInstance, gProd,
    Fin.append R₁ R₂, ?_, ?_⟩
  · intro l
    refine Fin.addCases (fun l₁ => ?_) (fun l₂ => ?_) l
    · rw [Fin.append_left]; exact hR₁ l₁
    · rw [Fin.append_right]; exact hR₂ l₂
  · rw [← hdet_eq]
    exact (parallelTuple_prod P Q _ _ R₁ R₂).symm

end InfoTheory.PaperProofs.FourSourceEntropyBinning
