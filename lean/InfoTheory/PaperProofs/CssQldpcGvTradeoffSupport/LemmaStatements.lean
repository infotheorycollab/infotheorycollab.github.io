import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogAsymptotics

/-!
# Lemmas 6, 7 and 9 in the form printed in the paper

The working versions of these lemmas are `IncidenceMoore.lem_graph_moore` (stated for a general
incidence matrix), `WeightedDeletion.lem_quantum_deletion` (stated for a `StabState`), and
`CssQldpcGvTradeoff.css_graph_edge_projection` (stated with natural-number subtraction). Here they
are instantiated for actual codes with site costs and written with integer or real subtraction.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.LemmaStatements

open InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.PaperProofs.CssQldpcGvTradeoff
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses

private theorem params {w T n : ℕ} {d : ℝ} (hw : 3 ≤ w) (hT : 1 ≤ T) (hn : 1 ≤ n)
    (hdist : 8 * (((w : ℝ) + 1) ^ T) ^ 4 * Real.log (2 * (n : ℝ)) ≤ d) :
    4 ≤ ((w : ℝ) + 1) ^ T ∧
      0 ≤ 8 * ((w : ℝ) + 1) ^ T * Real.log (2 * (n : ℝ)) ∧
      8 * ((w : ℝ) + 1) ^ T * Real.log (2 * (n : ℝ)) * (((w : ℝ) + 1) ^ T) ^ 3 ≤ d := by
  have hw' : (4 : ℝ) ≤ (w : ℝ) + 1 := by
    have : (3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith
  have hB : (4 : ℝ) ≤ ((w : ℝ) + 1) ^ T :=
    hw'.trans (le_self_pow₀ (by linarith) (by omega))
  have hlog : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith)
  refine ⟨hB, by positivity, le_trans (le_of_eq ?_) hdist⟩
  ring

/-- **Lemma 6 (`lem:graph-moore`), stabilizer case.** `R` are the check rows, `c` the site costs,
`B = (w+1)^T`, `M = B³`, `E = n / B`. The errors `ε e` are independent, have cost at most `M`, and
have syndromes of weight exactly `2`. -/
theorem lem_graph_moore_stabilizer {w T n m s l : ℕ} {d : ℝ}
    (hw : 3 ≤ w) (hT : 1 ≤ T) (hn : 1 ≤ n) (hsn : s ≤ n)
    (hdist : 8 * (((w : ℝ) + 1) ^ T) ^ 4 * Real.log (2 * (n : ℝ)) ≤ d)
    (R : Fin s → Pauli m) (hcomm : ∀ a b, symp (R a) (R b) = 0)
    (c : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (hlogical : ∀ v : Pauli m, syndrome R v = 0 →
      v ∉ Submodule.span (ZMod 2) (Set.range R) → d ≤ pauliCost c v)
    (ε : Fin l → Pauli m) (hli : LinearIndependent (ZMod 2) ε)
    (hlight : ∀ e, pauliCost c (ε e) ≤ (((w : ℝ) + 1) ^ T) ^ 3)
    (htwo : ∀ e, binWeight (syndrome R (ε e)) = 2) :
    let a := (syndromeMatrix R ε).rank
    let t := Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (Set.range R) ⊓
      Submodule.span (ZMod 2) (Set.range ε))
    (0 : ℝ) ≤ (l : ℝ) - a - t ∧ (l : ℝ) - a - t ≤ (n : ℝ) / ((w : ℝ) + 1) ^ T := by
  classical
  obtain ⟨hB, hg0, hgM⟩ := params hw hT hn hdist
  set B : ℝ := ((w : ℝ) + 1) ^ T
  set g : ℝ := 8 * B * Real.log (2 * (n : ℝ))
  have hM : 0 < B ^ 3 := by positivity
  have hker : ∀ v ∈ Submodule.span (ZMod 2) (Set.range R), ∀ a, symp (R a) v = 0 := by
    intro v hv a
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨b, rfl⟩; exact hcomm a b
    · simp [symp]
    · intro u₁ u₂ _ _ h1 h2; rw [symp_add_right, h1, h2, add_zero]
    · intro α u _ hu; rw [symp_smul_right, hu, mul_zero]
  have hcost_sum : ∀ C : Finset (Fin l), pauliCost c (∑ e ∈ C, ε e) ≤ (C.card : ℝ) * B ^ 3 := by
    intro C
    induction C using Finset.induction_on with
    | empty => simp [pauliCost, pauliSupp]
    | insert e C he ih =>
      rw [Finset.sum_insert he, Finset.card_insert_of_notMem he]
      have h1 := pauliCost_add_le (fun i => (hc i).le) (ε e) (∑ e ∈ C, ε e)
      have h2 := hlight e
      push_cast
      linarith
  have h := lem_graph_moore hn (Or.inl hsn) (syndromeMatrix R ε) htwo
    (Submodule.span (ZMod 2) (Set.range R)) ε hli
    (fun x hx => by
      funext a
      have h0 := hker _ hx a
      rw [symp_sum_right] at h0
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, syndromeMatrix]
      rw [← h0]
      exact Finset.sum_congr rfl fun e _ => by rw [symp_smul_right, mul_comm])
    hB (le_refl g)
    (fun C _ hlt hcyc => by
      by_contra hnot
      have hsyn : syndrome R (∑ e ∈ C, ε e) = 0 := by
        funext a
        change symp (R a) (∑ e ∈ C, ε e) = 0
        rw [symp_sum_right]; exact hcyc a
      have h1 := hlogical _ hsyn hnot
      have h2 := hcost_sum C
      have h3 : (C.card : ℝ) < g :=
        (Nat.cast_lt.mpr hlt).trans_le (Nat.floor_le hg0)
      have h4 := mul_lt_mul_of_pos_right h3 hM
      linarith)
  obtain ⟨h1, h2⟩ := h
  dsimp only
  have h1R := (Nat.cast_le (α := ℝ)).mpr h1
  rw [Nat.sub_sub, Nat.cast_sub h1] at h2
  push_cast at h1R h2
  constructor <;> linarith

/-- **Lemma 6 (`lem:graph-moore`), classical case (`t = 0`).** `A` is a set of light columns of
weight `2` of a parity-check matrix `H` whose nonzero codewords have cost at least `d`. The number of
rows of `H` is arbitrary. -/
theorem lem_graph_moore_code {w T n p l : ℕ} {d : ℝ}
    (hw : 3 ≤ w) (hT : 1 ≤ T) (hn : 1 ≤ n) (hln : l ≤ n)
    (hdist : 8 * (((w : ℝ) + 1) ^ T) ^ 4 * Real.log (2 * (n : ℝ)) ≤ d)
    (H : Matrix (Fin p) (Fin l) (ZMod 2)) (c : Fin l → ℝ) (hc : ∀ i, 0 < c i)
    (hcode : ∀ v : Fin l → ZMod 2, v ≠ 0 → H *ᵥ v = 0 →
      d ≤ ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), c j)
    (A : Finset (Fin l))
    (hA : ∀ j ∈ A, c j ≤ (((w : ℝ) + 1) ^ T) ^ 3 ∧ binWeight (fun i => H i j) = 2) :
    let a := (restrictColumns H A).rank
    (0 : ℝ) ≤ (A.card : ℝ) - a ∧ (A.card : ℝ) - a ≤ (n : ℝ) / ((w : ℝ) + 1) ^ T := by
  classical
  obtain ⟨hB, hg0, hgM⟩ := params hw hT hn hdist
  set B : ℝ := ((w : ℝ) + 1) ^ T
  set g : ℝ := 8 * B * Real.log (2 * (n : ℝ))
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let HA : Matrix (Fin p) (Fin A.card) (ZMod 2) := fun i j => H i (e j).val
  have hrank : HA.rank = (restrictColumns H A).rank := by
    have : HA = (restrictColumns H A).submatrix (Equiv.refl _) e := rfl
    rw [this, Matrix.rank_submatrix]
  have hAn : A.card ≤ n := (by simpa using Finset.card_le_univ A : A.card ≤ l).trans hln
  have h := lem_graph_moore_classical hn (Or.inr hAn) HA (fun j => (hA _ (e j).property).2) hB (le_refl g)
    (fun x hx hker => by
      by_contra! hlt
      let y : A → ZMod 2 := fun i => x (e.symm i)
      let v := extendWord A y
      have hve : ∀ j, v (e j).val = x j := fun j => by
        change (if h : (e j).val ∈ A then y ⟨_, h⟩ else 0) = x j
        simp [y]
      have hv0 : ∀ j ∉ A, v j = 0 := fun j hj => dif_neg hj
      have hsum : ∀ f : Fin l → ZMod 2, ∑ j, f j * v j = ∑ j, f (e j).val * x j := by
        intro f
        calc ∑ j, f j * v j = ∑ j ∈ A, f j * v j :=
              (Finset.sum_subset (Finset.subset_univ A) fun j _ hj => by rw [hv0 j hj, mul_zero]).symm
          _ = ∑ j : A, f j.val * v j.val := (Finset.sum_coe_sort A fun j => f j * v j).symm
          _ = ∑ j, f (e j).val * v (e j).val := (e.sum_comp fun j : A => f j.val * v j.val).symm
          _ = _ := Finset.sum_congr rfl fun j _ => by rw [hve]
      have hvne : v ≠ 0 := by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
        exact fun h0 => hj (by rw [← hve j, h0]; rfl)
      have hvker : H *ᵥ v = 0 := by
        funext i
        have := congrFun hker i
        simp only [Matrix.mulVec, dotProduct, HA, Pi.zero_apply] at this ⊢
        rw [hsum]; exact this
      have h1 := hcode v hvne hvker
      have hsub : (Finset.univ.filter fun j => v j ≠ 0) =
          (Finset.univ.filter fun j => x j ≠ 0).image fun j => (e j).val := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj
          have hjA : j ∈ A := by by_contra hn; exact hj (hv0 j hn)
          refine ⟨e.symm ⟨j, hjA⟩, ?_, by simp⟩
          rw [← hve]; simpa using hj
        · rintro ⟨i, hi, rfl⟩; rwa [hve]
      have h2 : ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), c j ≤ (binWeight x : ℝ) * B ^ 3 := by
        rw [hsub]
        calc _ ≤ ∑ j ∈ (Finset.univ.filter fun j => x j ≠ 0).image fun j => (e j).val, B ^ 3 :=
              Finset.sum_le_sum fun j hj => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
                exact (hA _ (e i).property).1
          _ = (((Finset.univ.filter fun j => x j ≠ 0).image fun j => (e j).val).card : ℝ) * B ^ 3 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (by positivity)
      have h3 : (binWeight x : ℝ) < g := (Nat.cast_lt.mpr hlt).trans_le (Nat.floor_le hg0)
      have h4 := mul_lt_mul_of_pos_right h3 (show (0 : ℝ) < B ^ 3 by positivity)
      linarith)
  rw [hrank] at h
  obtain ⟨h1, h2⟩ := h
  dsimp only
  have h1R := (Nat.cast_le (α := ℝ)).mpr h1
  rw [Nat.cast_sub h1] at h2
  constructor <;> linarith

open scoped Classical in
/-- **Lemma 7 (`lem:quantum-deletion`), stabilizer case,** starting from any stabilizer code with
generators of weight at most `w`. The fields of `StabState` record that the reduced code has
independent commuting checks of weight at most `w`, positive costs, and logical cost at least `d`. -/
theorem lem_quantum_deletion_stabilizer {w T n k : ℕ} {d : ℝ}
    (hw : 3 ≤ w) (hT : 1 ≤ T) (hn : 1 ≤ n)
    (hdist : 8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ d)
    (hcode : ExistsStabilizerCode n k d w) :
    let B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
    ∃ st : StabState w d false,
      st.m ≤ n ∧ st.m = k + st.s ∧ k + st.s ≤ n ∧ st.totalCost ≤ B * (n : ℝ) ∧
      ((Finset.univ.filter fun i : Fin st.m => ¬ st.IsLightGood (B ^ 3) i).card : ℝ) ≤
        (n : ℝ) / B + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ) := by
  obtain ⟨r, R, hkr, hli, hcomm, hwt, hd⟩ := existsBinaryStabilizerCode_iff.mpr hcode
  let st0 : StabState w d false :=
    { m := n, s := r, R := R, c := fun _ => 1, c_pos := fun _ => one_pos,
      li := hli, comm := hcomm, row_wt := hwt, pure_ok := (fun h => by cases h),
      dist_ok := fun v hv hnot => by
        simpa [pauliCost, pauliWeight] using hd v hv hnot }
  obtain ⟨st, hm, hs, hdim, hcost, hbad⟩ :=
    lem_quantum_deletion hw hT hn hdist st0 rfl (by simp [StabState.totalCost, st0])
  have h1 : st0.m = n := rfl
  have h2 : st0.s = r := rfl
  exact ⟨st, hm, by omega, by omega, hcost, hbad⟩

open scoped Classical in
/-- **Lemma 7 (`lem:quantum-deletion`), CSS case,** starting from any CSS pair with rows of weight at
most `w`. The checks of the reduced code are pure (`StabState w d true`). -/
theorem lem_quantum_deletion_css {w T n k d mX mZ : ℕ}
    (hw : 3 ≤ w) (hT : 1 ≤ T) (hn : 1 ≤ n)
    (hdist : 8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ (d : ℝ))
    (Hx : Matrix (Fin mX) (Fin n) (ZMod 2)) (Hz : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (hcomm : ∀ (i : Fin mX) (j : Fin mZ), ∑ t : Fin n, Hx i t * Hz j t = 0)
    (hxr : ∀ i : Fin mX, binWeight (fun t : Fin n => Hx i t) ≤ w)
    (hzr : ∀ j : Fin mZ, binWeight (fun t : Fin n => Hz j t) ≤ w)
    (hk : k + Module.finrank (ZMod 2) (rowSpace Hx) + Module.finrank (ZMod 2) (rowSpace Hz) = n)
    (hdZ : ∀ v : Fin n → ZMod 2, (∀ i : Fin mX, ∑ t : Fin n, Hx i t * v t = 0) →
      v ∉ rowSpace Hz → d ≤ binWeight v)
    (hdX : ∀ v : Fin n → ZMod 2, (∀ j : Fin mZ, ∑ t : Fin n, Hz j t * v t = 0) →
      v ∉ rowSpace Hx → d ≤ binWeight v) :
    let B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
    ∃ st : StabState w (d : ℝ) true,
      st.m ≤ n ∧ st.m = k + st.s ∧ k + st.s ≤ n ∧ st.totalCost ≤ B * (n : ℝ) ∧
      ((Finset.univ.filter fun i : Fin st.m => ¬ st.IsLightGood (B ^ 3) i).card : ℝ) ≤
        (n : ℝ) / B + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ) := by
  obtain ⟨st0, hm0, hs0, hc0⟩ := css_initial_state Hx Hz hcomm hxr hzr hdZ hdX
  obtain ⟨st, hm, hs, hdim, hcost, hbad⟩ :=
    lem_quantum_deletion hw hT hn hdist st0 hm0 (by simp [StabState.totalCost, hc0, hm0])
  exact ⟨st, hm, by omega, by omega, hcost, hbad⟩

/-- **Lemma 9 (`lem:css-projection`), with integer subtraction:** `rank (Hz)_J = z - t_Z` and
`dim ker (Hz)_J = k - h` for `k = m - x - z` and `h = |A| - a - t_Z` as integers. -/
theorem css_graph_edge_projection_int {x z m : ℕ} (Hx : Matrix (Fin x) (Fin m) (ZMod 2))
    (Hz : Matrix (Fin z) (Fin m) (ZMod 2))
    (hcss : Hx * Hzᵀ = 0) (hx : Hx.rank = x) (hz : Hz.rank = z)
    (A P : Finset (Fin m)) (hdisj : Disjoint A P)
    (hP : P.card = x - (restrictColumns Hx A).rank)
    (hfull : (restrictColumns Hx (A ∪ P)).rank = x) :
    let J := (A ∪ P)ᶜ
    let a : ℤ := (restrictColumns Hx A).rank
    let tZ : ℤ := Module.finrank (ZMod 2) ↥(rowSpace Hz ⊓ supportedWords A)
    let h : ℤ := A.card - a - tZ
    let k : ℤ := (m : ℤ) - x - z
    ((restrictColumns Hz J).rank : ℤ) = z - tZ ∧
      (Module.finrank (ZMod 2) (LinearMap.ker (restrictColumns Hz J).mulVecLin) : ℤ) = k - h ∧
      ∀ u : J → ZMod 2, u ≠ 0 → restrictColumns Hz J *ᵥ u = 0 →
        Hz *ᵥ extendWord J u = 0 ∧ extendWord J u ∉ rowSpace Hx := by
  classical
  obtain ⟨h1, _, h3⟩ := css_graph_edge_projection Hx Hz hcss hx hz A P hdisj hP hfull
  dsimp only at h1 h3 ⊢
  have h1' : (restrictColumns Hz (A ∪ P)ᶜ).rank =
      z - Module.finrank (ZMod 2) ↥(rowSpace Hz ⊓ supportedWords A) := h1
  have hrs : rowSpace Hz = Submodule.span (ZMod 2) (Set.range Hz.row) := by
    unfold rowSpace
    congr 1
    ext v
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  have hrowz : Module.finrank (ZMod 2) (rowSpace Hz) = z := by
    rw [hrs, ← Matrix.rank_eq_finrank_span_row]; exact hz
  have htZ : Module.finrank (ZMod 2) ↥(rowSpace Hz ⊓ supportedWords A) ≤ z :=
    (Submodule.finrank_mono inf_le_left).trans_eq hrowz
  have ha : (restrictColumns Hx A).rank ≤ x := by
    simpa using Matrix.rank_le_card_height (restrictColumns Hx A)
  have hrn : (restrictColumns Hz (A ∪ P)ᶜ).rank +
      Module.finrank (ZMod 2) (LinearMap.ker (restrictColumns Hz (A ∪ P)ᶜ).mulVecLin) =
      m - (A.card + P.card) := by
    have h := LinearMap.finrank_range_add_finrank_ker (restrictColumns Hz (A ∪ P)ᶜ).mulVecLin
    have hdim : Module.finrank (ZMod 2) (↥(A ∪ P)ᶜ → ZMod 2) = m - (A.card + P.card) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_compl,
        Fintype.card_fin, Finset.card_union_of_disjoint hdisj]
    exact h.trans hdim
  have hle : A.card + P.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (A ∪ P)
  clear h1
  refine ⟨by omega, by omega, h3⟩

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.LemmaStatements
