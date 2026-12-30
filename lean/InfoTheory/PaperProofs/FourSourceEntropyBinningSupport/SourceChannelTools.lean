import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConverseTools

/-!
# Source Channel & Posterior Decomposition Helpers

Provides:
- `sourceChannel P j : Channel X (Y j)`: the conditional distribution `P(Y_j | X)` extracted from
  a joint source `P : ProbDist (X × (∀ j, Y j))` (falling back to the marginal `P_{Y_j}` on zero-mass `x`).
- `sourceChannel_joint P j`: `P.map (fun t => (t.1, t.2 j)) = jointOfChannel P.fst (sourceChannel P j)`.
- `source_posterior_decomp` and `exists_source_channel_of_convex_decomp`: exact posterior
  decomposition of `H(X | U)` and `H(Y_j | U)` under `coupleAux P Q`.
-/

open InfoTheory InfoTheory.Bridge

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- Conditional channel `P(Y_j | X)` extracted from `P : ProbDist (X × (∀ j, Y j))`. -/
def sourceChannel {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) (j : Fin m) : Channel X (Y j) := by
  classical
  exact fun x =>
    if hx : 0 < P.fst.pmf x then
      { pmf := fun y => (P.map (fun t => (t.1, t.2 j))).pmf (x, y) / P.fst.pmf x
        nonneg := fun y => div_nonneg (ProbDist.nonneg _ _) hx.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hx.ne']
          have h1 : (P.map (fun t => (t.1, t.2 j))).fst = P.fst := by
            rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          exact congrArg (fun D => D.pmf x) h1 }
    else P.map (fun t => t.2 j)

/-- Marginal joint distribution `(X, Y_j)` equals `jointOfChannel P.fst (sourceChannel P j)`. -/
lemma sourceChannel_joint {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) (j : Fin m) :
    P.map (fun t => (t.1, t.2 j)) = jointOfChannel P.fst (sourceChannel P j) := by
  classical
  apply ProbDist.ext_pmf; funext ⟨x, y⟩
  change (P.map (fun t => (t.1, t.2 j))).pmf (x, y) = P.fst.pmf x * (sourceChannel P j x).pmf y
  by_cases hx : 0 < P.fst.pmf x
  · unfold sourceChannel; rw [dif_pos hx]; dsimp only
    rw [mul_div_cancel₀ _ hx.ne']
  · have hx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx) (P.fst.nonneg x)
    rw [hx0, zero_mul]
    have hfst : (P.map (fun t => (t.1, t.2 j))).fst.pmf x = 0 := by
      have h1 : (P.map (fun t => (t.1, t.2 j))).fst = P.fst := by
        rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [h1, hx0]
    have hle : (P.map (fun t => (t.1, t.2 j))).pmf (x, y) ≤ (P.map (fun t => (t.1, t.2 j))).fst.pmf x :=
      Finset.single_le_sum (fun y' _ => ProbDist.nonneg _ (x, y')) (Finset.mem_univ y)
    linarith [ProbDist.nonneg (P.map (fun t => (t.1, t.2 j))) (x, y)]

/-- Posterior decomposition for `coupleAux P Q`: expresses `H(X | U)` and `H(Y_j | U)` as
    averages over the posterior laws `P(X | U = u)` with weights `μ = P_U`. -/
lemma source_posterior_decomp {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] {U : Type} [Fintype U]
    (P : ProbDist (X × (∀ j, Y j))) (Q : Channel X U) :
    ∃ (μ : ProbDist U) (post : U → ProbDist X),
      (∀ x, ∑ u, μ.pmf u * (post u).pmf x = P.fst.pmf x) ∧
      condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))) = ∑ u, μ.pmf u * shannonEntropy (post u) ∧
      ∀ j, condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))) =
        ∑ u, μ.pmf u * shannonEntropy (pushforward (post u) (sourceChannel P j)) := by
  classical
  let J := jointOfChannel P.fst Q
  let μ := J.snd
  obtain ⟨post, hpost, havg⟩ := channel_posterior_decomp P.fst Q
  have hPX_pmf : ∀ x u, ((coupleAux P Q).map (fun t => (t.2.1, t.1))).pmf (x, u) = J.pmf (x, u) := fun x u => by
    dsimp only [ProbDist.map, coupleAux, J, jointOfChannel, ProbDist.fst]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPX_eq : (coupleAux P Q).map (fun t => (t.2.1, t.1)) = J :=
    ProbDist.ext_pmf (funext fun ⟨x, u⟩ => hPX_pmf x u)
  refine ⟨μ, post, havg, ?_, ?_⟩
  · rw [hPX_eq]
    obtain ⟨sl, hsl, hsum⟩ := condEntropy_eq_sum_slice_joint J
    rw [hsum]; refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : 0 < μ.pmf u
    · congr 2; apply ProbDist.ext_pmf; funext x
      rw [hsl u x hu, hpost u x hu]
    · have hu0 : μ.pmf u = 0 := le_antisymm (not_lt.mp hu) (μ.nonneg u)
      change μ.pmf u * _ = μ.pmf u * _; rw [hu0, zero_mul, zero_mul]
  · intro j
    let PY := (coupleAux P Q).map (fun t => (t.2.2 j, t.1))
    have hPY_pmf : ∀ y u, PY.pmf (y, u) = ∑ x : X, J.pmf (x, u) * (sourceChannel P j x).pmf y := fun y u => by
      dsimp only [PY, ProbDist.map, coupleAux, J, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · dsimp only; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hj := congrArg (fun D => D.pmf (x, y)) (sourceChannel_joint P j)
        change (P.map (fun t => (t.1, t.2 j))).pmf (x, y) = P.fst.pmf x * (sourceChannel P j x).pmf y at hj
        have hmap : (P.map (fun t => (t.1, t.2 j))).pmf (x, y) = ∑ ys : ∀ k, Y k, if ys j = y then P.pmf (x, ys) else 0 := by
          dsimp only [ProbDist.map]; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · dsimp only; refine Finset.sum_congr rfl fun ys _ => by by_cases h : ys j = y <;> simp [h]
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hmul : P.fst.pmf x * (Q x).pmf u * (sourceChannel P j x).pmf y =
            (Q x).pmf u * (P.fst.pmf x * (sourceChannel P j x).pmf y) := by ring
        rw [hmul, ← hj, hmap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ys _ => by by_cases h : ys j = y <;> simp [h]; ring
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPY_snd : PY.snd = μ := by
      apply ProbDist.ext_pmf; funext u
      dsimp only [ProbDist.snd]; simp_rw [hPY_pmf]
      rw [Finset.sum_comm]
      trans ∑ x : X, J.pmf (x, u)
      · refine Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, (sourceChannel P j x).sum_one, mul_one]
      · rfl
    obtain ⟨sl, hsl, hsum⟩ := condEntropy_eq_sum_slice_joint PY
    rw [hsum, hPY_snd]; refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : 0 < μ.pmf u
    · congr 2; apply ProbDist.ext_pmf; funext y
      rw [hsl u y (by rwa [hPY_snd]), hPY_snd, hPY_pmf]
      dsimp only [pushforward, ProbDist.snd, jointOfChannel]
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [hpost u x hu, div_mul_eq_mul_div]
    · have hu0 : μ.pmf u = 0 := le_antisymm (not_lt.mp hu) (μ.nonneg u)
      rw [hu0, zero_mul, zero_mul]

/-- Converse to `source_posterior_decomp`: any finite convex decomposition of `P.fst` produces a
    channel `Q : Channel X U` whose `coupleAux P Q` conditional entropies match the posterior averages. -/
lemma exists_source_channel_of_convex_decomp {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] {U : Type} [Fintype U] [Nonempty U]
    (P : ProbDist (X × (∀ j, Y j))) (w : U → ℝ) (hw_nn : ∀ u, 0 ≤ w u) (hw_sum : ∑ u, w u = 1)
    (post : U → ProbDist X) (havg : ∀ x, ∑ u, w u * (post u).pmf x = P.fst.pmf x) :
    ∃ Q : Channel X U,
      condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))) = ∑ u, w u * shannonEntropy (post u) ∧
      ∀ j, condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))) =
        ∑ u, w u * shannonEntropy (pushforward (post u) (sourceChannel P j)) := by
  classical
  obtain ⟨Q, hQ⟩ := exists_channel_of_convex_decomp P.fst w hw_nn hw_sum post havg
  have hJ_snd : ∀ u, (jointOfChannel P.fst Q).snd.pmf u = w u := fun u => by
    change ∑ x : X, (jointOfChannel P.fst Q).pmf (x, u) = w u
    simp_rw [hQ, ← Finset.mul_sum, (post u).sum_one, mul_one]
  refine ⟨Q, ?_, ?_⟩
  · have hPX_eq : (coupleAux P Q).map (fun t => (t.2.1, t.1)) = jointOfChannel P.fst Q := by
      apply ProbDist.ext_pmf; funext ⟨x, u⟩
      dsimp only [ProbDist.map, coupleAux, jointOfChannel, ProbDist.fst]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · dsimp only; simp only [↓reduceIte, ← Finset.sum_mul]
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hPX_eq]
    obtain ⟨sl, hsl, hsum⟩ := condEntropy_eq_sum_slice_joint (jointOfChannel P.fst Q)
    rw [hsum]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [hJ_snd u]
    by_cases hu : 0 < w u
    · congr 2; apply ProbDist.ext_pmf; funext x
      rw [hsl u x (by rwa [hJ_snd u]), hJ_snd u, hQ, mul_div_cancel_left₀ _ hu.ne']
    · have hu0 : w u = 0 := le_antisymm (not_lt.mp hu) (hw_nn u)
      rw [hu0, zero_mul, zero_mul]
  · intro j
    let PY := (coupleAux P Q).map (fun t => (t.2.2 j, t.1))
    have hPY_pmf : ∀ y u, PY.pmf (y, u) = w u * (pushforward (post u) (sourceChannel P j)).pmf y := fun y u => by
      dsimp only [PY, ProbDist.map, coupleAux, pushforward, ProbDist.snd, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · dsimp only; rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hQx : P.fst.pmf x * (Q x).pmf u = w u * (post u).pmf x := hQ u x
        have hj := congrArg (fun D => D.pmf (x, y)) (sourceChannel_joint P j)
        change (P.map (fun t => (t.1, t.2 j))).pmf (x, y) = P.fst.pmf x * (sourceChannel P j x).pmf y at hj
        have hmap : (P.map (fun t => (t.1, t.2 j))).pmf (x, y) = ∑ ys : ∀ k, Y k, if ys j = y then P.pmf (x, ys) else 0 := by
          dsimp only [ProbDist.map]; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · dsimp only; refine Finset.sum_congr rfl fun ys _ => by by_cases h : ys j = y <;> simp [h]
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← mul_assoc, ← hQx]
        have hmul : P.fst.pmf x * (Q x).pmf u * (sourceChannel P j x).pmf y =
            (Q x).pmf u * (P.fst.pmf x * (sourceChannel P j x).pmf y) := by ring
        rw [hmul, ← hj, hmap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ys _ => by by_cases h : ys j = y <;> simp [h]; ring
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPY_snd : ∀ u, PY.snd.pmf u = w u := fun u => by
      dsimp only [ProbDist.snd]; simp_rw [hPY_pmf, ← Finset.mul_sum, ProbDist.sum_one, mul_one]
    obtain ⟨sl, hsl, hsum⟩ := condEntropy_eq_sum_slice_joint PY
    rw [hsum]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [hPY_snd u]
    by_cases hu : 0 < w u
    · congr 2; apply ProbDist.ext_pmf; funext y
      rw [hsl u y (by rwa [hPY_snd u]), hPY_snd u, hPY_pmf, mul_div_cancel_left₀ _ hu.ne']
    · have hu0 : w u = 0 := le_antisymm (not_lt.mp hu) (hw_nn u)
      rw [hu0, zero_mul, zero_mul]

end InfoTheory.PaperProofs.FourSourceEntropyBinning
