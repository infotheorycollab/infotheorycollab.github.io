import InfoTheory.Problems.QuantumLdpcRateDistance
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RowWeightCodes
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.CssProjection
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.ErrorBounds
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.ClassicalEst

/-!
# Superlogarithmic-distance fixed-weight converses: finite bounds

Assembles `WeightedDeletion.lem_quantum_deletion`, `IncidenceMoore.lem_graph_moore`,
`CssQldpcGvTradeoff.css_graph_edge_projection`, `ClassicalEst.lem_classical_est`, and
`ErrorBounds` into the finite-length bounds of Theorems 5 and 6, with strict inequality:

1. `css_superlog_finite`: binary CSS codes with all *rows* of weight at most `w`
   (`RowWeightCodes.ExistsRowWeightCSSCode`; no column-weight hypothesis).
2. `stab_superlog_finite`: binary stabilizer codes with independent checks of weight at most `w`.

The full printed statements, including the asymptotic consequences, are in `SuperlogAsymptotics`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses

open InfoTheory InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.PaperProofs.CssQldpcGvTradeoff
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.RowWeightCodes
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.ErrorBounds
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.ClassicalEst

/-- Characterization of `rowSpace H` as the image of `vecMul` (or `Hᵀ.mulVecLin`). -/
private theorem rowSpace_eq_range {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    v ∈ rowSpace H ↔ ∃ α : Fin m → ZMod 2, α ᵥ* H = v := by
  have hset : { r : Fin n → ZMod 2 | ∃ i : Fin m, r = fun t : Fin n => H i t } =
      Set.range (fun i : Fin m => H i) := by
    ext r; simp [eq_comm]
  rw [rowSpace, hset, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨α, rfl⟩; exact ⟨α, funext fun t => by simp [Matrix.vecMul, dotProduct]⟩
  · rintro ⟨α, rfl⟩; exact ⟨α, funext fun t => by simp [Matrix.vecMul, dotProduct]⟩

private theorem finrank_rowSpace_eq_rank {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Module.finrank (ZMod 2) (rowSpace H) = H.rank := by
  have heq : rowSpace H = LinearMap.range Hᵀ.mulVecLin := by
    ext v; rw [rowSpace_eq_range]
    constructor
    · rintro ⟨α, rfl⟩; exact ⟨α, funext fun t => by simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]⟩
    · rintro ⟨α, rfl⟩; exact ⟨α, funext fun t => by simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]⟩
  rw [heq, ← Matrix.rank_transpose H, Matrix.rank]

private theorem mem_supportedWords {n : ℕ} (A : Finset (Fin n)) (u : Fin n → ZMod 2) :
    u ∈ supportedWords A ↔ ∀ q ∉ A, u q = 0 := by
  simp only [supportedWords, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩ q hq; simp [extendWord, hq]
  · intro h; refine ⟨fun q => u q.val, funext fun q => ?_⟩
    by_cases hq : q ∈ A
    · simp [extendWord, hq]
    · simp [extendWord, hq, h q hq]

private theorem rank_submatrix_col_equiv {m n k : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (e : Fin k ≃ Fin n) : (H.submatrix id e).rank = H.rank := by
  let p : (Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := LinearEquiv.piCongrLeft' (ZMod 2) (fun _ => ZMod 2) e
  have hcomp : (H.submatrix id e).mulVecLin = H.mulVecLin.comp p.toLinearMap := by
    ext v i
    simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [p]
  rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp_of_range_eq_top _ p.range]

/-- Definition of an `n`-qubit binary stabilizer code with check weight `≤ w`, dimension `k`,
and distance `≥ d` (with independent checks `R : Fin r → Pauli n`, `r = n - k`). -/
def ExistsBinaryStabilizerCode (n k : ℕ) (d : ℝ) (w : ℕ) : Prop :=
  ∃ (r : ℕ) (R : Fin r → Pauli n),
    k + r = n ∧
    LinearIndependent (ZMod 2) R ∧
    (∀ a b : Fin r, symp (R a) (R b) = 0) ∧
    (∀ a : Fin r, pauliWeight (R a) ≤ w) ∧
    (∀ v : Pauli n, syndrome R v = 0 →
      v ∉ Submodule.span (ZMod 2) (Set.range R) → d ≤ (pauliWeight v : ℝ))

/-- Extract a linearly independent subset of rows spanning `rowSpace H`. -/
theorem exists_indep_row_basis {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ (r : ℕ) (B : Matrix (Fin r) (Fin n) (ZMod 2)),
      r = Module.finrank (ZMod 2) (rowSpace H) ∧
      B.rank = r ∧
      rowSpace B = rowSpace H ∧
      (∀ i : Fin r, ∃ a : Fin m, B i = H a) := by
  classical
  have hspan : Submodule.span (ZMod 2) (Set.range (fun i : Fin m => H i)) = rowSpace H := by
    ext v
    rw [rowSpace_eq_range, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, funext fun j => by simp [Matrix.vecMul, dotProduct]⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, funext fun j => by simp [Matrix.vecMul, dotProduct]⟩
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent (ZMod 2) (Set.range (fun i : Fin m => H i))
  let _ : Fintype s := Fintype.ofFinite s
  let r := Fintype.card s
  let eS : Fin r ≃ s := (Fintype.equivFin s).symm
  let B : Matrix (Fin r) (Fin n) (ZMod 2) := fun i => (eS i).val
  have hB_li : LinearIndependent (ZMod 2) (fun i : Fin r => B i) :=
    hs_li.comp eS eS.injective
  have hB_span : rowSpace B = rowSpace H := by
    rw [← hspan]
    have h1 : Set.range (fun i : Fin r => B i) = s := by
      ext v; constructor
      · rintro ⟨i, rfl⟩; exact (eS i).property
      · intro hv; exact ⟨eS.symm ⟨v, hv⟩, by simp [B]⟩
    have h2 : Submodule.span (ZMod 2) (Set.range (fun i : Fin r => B i)) = rowSpace B := by
      ext v
      rw [rowSpace_eq_range, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨c, funext fun j => by simp [Matrix.vecMul, dotProduct, B]⟩
      · rintro ⟨c, rfl⟩; exact ⟨c, funext fun j => by simp [Matrix.vecMul, dotProduct, B]⟩
    rw [← h2, h1, hs_span]
  have hB_rank : B.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    have := linearIndependent_iff_card_eq_finrank_span.mp hB_li
    rw [Fintype.card_fin] at this
    exact this.symm
  have hr_eq : r = Module.finrank (ZMod 2) (rowSpace H) := by
    rw [← hB_span, finrank_rowSpace_eq_rank, hB_rank]
  refine ⟨r, B, hr_eq, hB_rank, hB_span, fun i => ?_⟩
  obtain ⟨a, ha⟩ := hs_sub (eS i).property
  exact ⟨a, ha.symm⟩

/-- Split a pure CSS `StabState` into full-row-rank check matrices `Hx, Hz`. -/
theorem split_pure_css_state {w : ℕ} {d : ℝ} (st : StabState w d true) :
    ∃ (x z : ℕ) (Hx : Matrix (Fin x) (Fin st.m) (ZMod 2))
      (Hz : Matrix (Fin z) (Fin st.m) (ZMod 2))
      (rowMap : Fin x ⊕ Fin z ≃ Fin st.s),
      x + z = st.s ∧
      Hx * Hzᵀ = 0 ∧
      Hx.rank = x ∧
      Hz.rank = z ∧
      (∀ i : Fin x, st.R (rowMap (Sum.inl i)) = (Hx i, 0)) ∧
      (∀ j : Fin z, st.R (rowMap (Sum.inr j)) = (0, Hz j)) ∧
      (∀ i : Fin x, binWeight (fun q => Hx i q) ≤ w) ∧
      (∀ j : Fin z, binWeight (fun q => Hz j q) ≤ w) := by
  classical
  let Xidx : Finset (Fin st.s) := Finset.univ.filter fun a => (st.R a).2 = 0
  let Zidx : Finset (Fin st.s) := Xidxᶜ
  have hZ_zero : ∀ a ∈ Zidx, (st.R a).1 = 0 := by
    intro a ha
    have hnot : (st.R a).2 ≠ 0 := fun h =>
      (Finset.mem_compl.mp ha) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact (st.pure_ok rfl a).resolve_right hnot
  let x := Xidx.card
  let z := Zidx.card
  have hxz : x + z = st.s := by
    change Xidx.card + Xidxᶜ.card = st.s
    rw [add_comm, Finset.card_compl_add_card Xidx, Fintype.card_fin]
  let eX : Fin x ≃ Xidx := (Fintype.equivFinOfCardEq (Fintype.card_coe Xidx)).symm
  let eZ : Fin z ≃ Zidx := (Fintype.equivFinOfCardEq (Fintype.card_coe Zidx)).symm
  let rowMap : Fin x ⊕ Fin z ≃ Fin st.s :=
    { toFun := fun
        | Sum.inl i => (eX i).val
        | Sum.inr j => (eZ j).val
      invFun := fun a =>
        if ha : a ∈ Xidx then Sum.inl (eX.symm ⟨a, ha⟩)
        else Sum.inr (eZ.symm ⟨a, Finset.mem_compl.mpr ha⟩)
      left_inv := fun
        | Sum.inl i => by simp [(eX i).property]
        | Sum.inr j => by
          have hnot : (eZ j).val ∉ Xidx := Finset.mem_compl.mp (eZ j).property
          simp [hnot]
      right_inv := fun a => by
        by_cases ha : a ∈ Xidx <;> simp [ha] }
  let Hx : Matrix (Fin x) (Fin st.m) (ZMod 2) := fun i q => (st.R (eX i).val).1 q
  let Hz : Matrix (Fin z) (Fin st.m) (ZMod 2) := fun j q => (st.R (eZ j).val).2 q
  have hRX : ∀ i : Fin x, st.R (rowMap (Sum.inl i)) = (Hx i, 0) := fun i =>
    Prod.ext rfl (Finset.mem_filter.mp (eX i).property).2
  have hRZ : ∀ j : Fin z, st.R (rowMap (Sum.inr j)) = (0, Hz j) := fun j =>
    Prod.ext (hZ_zero _ (eZ j).property) rfl
  have hcomm : Hx * Hzᵀ = 0 := by
    ext i j
    have hc := st.comm (rowMap (Sum.inl i)) (rowMap (Sum.inr j))
    rw [hRX i, hRZ j] at hc
    simpa [symp, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using hc
  have hHx_li : LinearIndependent (ZMod 2) Hx := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let d : Fin st.s → ZMod 2 := fun a =>
      match rowMap.symm a with
      | Sum.inl i => c i
      | Sum.inr _ => 0
    have hd : ∑ a : Fin st.s, d a • st.R a = 0 := by
      rw [← rowMap.sum_comp, Fintype.sum_sum_type]
      simp only [d, Equiv.symm_apply_apply, zero_smul, Finset.sum_const_zero, add_zero]
      refine Prod.ext ?_ ?_
      · funext q
        have hq := congrFun hc q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq
        simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          hRX, Prod.fst_zero, Pi.zero_apply]
        exact hq
      · simp only [Prod.snd_sum, Prod.smul_snd, hRX, smul_zero, Finset.sum_const_zero,
          Prod.snd_zero]
    intro i
    have := Fintype.linearIndependent_iff.mp st.li d hd (rowMap (Sum.inl i))
    simpa [d] using this
  have hHz_li : LinearIndependent (ZMod 2) Hz := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let d : Fin st.s → ZMod 2 := fun a =>
      match rowMap.symm a with
      | Sum.inl _ => 0
      | Sum.inr j => c j
    have hd : ∑ a : Fin st.s, d a • st.R a = 0 := by
      rw [← rowMap.sum_comp, Fintype.sum_sum_type]
      simp only [d, Equiv.symm_apply_apply, zero_smul, Finset.sum_const_zero, zero_add]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sum, Prod.smul_fst, hRZ, smul_zero, Finset.sum_const_zero,
          Prod.fst_zero]
      · funext q
        have hq := congrFun hc q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hq
        simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          hRZ, Prod.snd_zero, Pi.zero_apply]
        exact hq
    intro j
    have := Fintype.linearIndependent_iff.mp st.li d hd (rowMap (Sum.inr j))
    simpa [d] using this
  have hHx_rk : Hx.rank = x := by
    rw [Matrix.rank_eq_finrank_span_row]
    have := linearIndependent_iff_card_eq_finrank_span.mp hHx_li
    rw [Fintype.card_fin] at this
    exact this.symm
  have hHz_rk : Hz.rank = z := by
    rw [Matrix.rank_eq_finrank_span_row]
    have := linearIndependent_iff_card_eq_finrank_span.mp hHz_li
    rw [Fintype.card_fin] at this
    exact this.symm
  refine ⟨x, z, Hx, Hz, rowMap, hxz, hcomm, hHx_rk, hHz_rk, hRX, hRZ, ?_, ?_⟩
  · intro i
    have hle := st.row_wt (rowMap (Sum.inl i))
    rw [hRX i] at hle
    have : binWeight (Hx i) = pauliWeight (Hx i, 0) := by
      unfold binWeight pauliWeight pauliSupp; congr 1; ext q; simp
    exact this ▸ hle
  · intro j
    have hle := st.row_wt (rowMap (Sum.inr j))
    rw [hRZ j] at hle
    have : binWeight (Hz j) = pauliWeight (0, Hz j) :=
      Finset.card_bij (fun q _ => q)
        (fun q hq => by
          have := (Finset.mem_filter.mp hq).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr this⟩)
        (fun _ _ _ _ h => h)
        (fun q hq => by
          rcases (Finset.mem_filter.mp hq).2 with h0 | h1
          · exact absurd rfl h0
          · exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
    exact this ▸ hle

/-- Any commuting linearly independent Pauli family on `m` qubits has size `s ≤ m`
(isotropic subspace of the `2m`-dimensional binary symplectic space). -/
theorem stab_s_le_m {w : ℕ} {d : ℝ} {css : Bool} (st : StabState w d css) : st.s ≤ st.m := by
  classical
  let φ : Pauli st.m →ₗ[ZMod 2] (Fin st.s → ZMod 2) :=
    { toFun := fun v a => symp (st.R a) v
      map_add' := fun u v => funext fun a => symp_add_right _ u v
      map_smul' := fun c u => funext fun a => symp_smul_right c _ u }
  have hsurj : Function.Surjective φ := by
    by_contra hnot
    have hlt : LinearMap.range φ < ⊤ := lt_top_iff_ne_top.mpr fun h => hnot (LinearMap.range_eq_top.mp h)
    -- Nonzero linear functional vanishing on `range φ` gives a nontrivial combination of `st.R`
    -- orthogonal to all of `Pauli st.m`, contradicting `st.li`.
    obtain ⟨f, hf_ne, hf_zero⟩ : ∃ f : (Fin st.s → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        f ≠ 0 ∧ ∀ y ∈ LinearMap.range φ, f y = 0 := by
      let q := (Fin st.s → ZMod 2) ⧸ LinearMap.range φ
      have hnt : Nontrivial q := by
        obtain ⟨y, hy⟩ : ∃ y, y ∉ LinearMap.range φ := by
          by_contra hall; push Not at hall
          exact hlt.ne (top_unique fun y _ => hall y)
        exact ⟨⟨Submodule.Quotient.mk y, 0, fun h => hy ((Submodule.Quotient.mk_eq_zero _).mp h)⟩⟩
      let eB := Module.finBasis (ZMod 2) q
      have hpos : 0 < Module.finrank (ZMod 2) q := Module.finrank_pos_iff.mpr hnt
      let i0 : Fin (Module.finrank (ZMod 2) q) := ⟨0, hpos⟩
      refine ⟨(eB.coord i0).comp (Submodule.mkQ _), ?_, ?_⟩
      · intro h0
        obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (LinearMap.range φ) (eB i0)
        have := LinearMap.ext_iff.mp h0 y
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hy, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_eq_same, LinearMap.zero_apply] at this
        exact one_ne_zero this
      · intro y hy
        change eB.repr (Submodule.Quotient.mk y) i0 = 0
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hy, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    let c : Fin st.s → ZMod 2 := fun a => f (Pi.single a 1)
    have hc_ne : c ≠ 0 := by
      intro h0; apply hf_ne; apply LinearMap.ext; intro y
      have hy : y = ∑ a : Fin st.s, y a • Pi.single a 1 := by
        funext a; simp [Pi.single_apply]
      rw [hy, map_sum, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun a _ => by
        rw [map_smul, show f (Pi.single a 1) = 0 from congrFun h0 a, smul_zero]
    let u : Pauli st.m := ∑ a : Fin st.s, c a • st.R a
    have hu_symp : ∀ v : Pauli st.m, symp u v = 0 := fun v => by
      have hfv : f (φ v) = 0 := hf_zero _ ⟨v, rfl⟩
      have hφv : φ v = ∑ a : Fin st.s, symp (st.R a) v • Pi.single a 1 := by
        funext a; simp [φ, Pi.single_apply]
      rw [hφv, map_sum] at hfv
      simpa [u, symp_sum_left, symp_smul_left, c, map_smul, mul_comm] using hfv
    have hu0 : u = 0 := by
      refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
      · simpa [symp_single] using hu_symp (singlePauli q (0, 1))
      · simpa [symp_single] using hu_symp (singlePauli q (1, 0))
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp st.li c hu0))
  have hdim := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  have hs_le_ker : st.s ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    have hsub : Submodule.span (ZMod 2) (Set.range st.R) ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨b, rfl⟩
      exact funext fun a => st.comm a b
    calc st.s = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range st.R)) := by
            have := linearIndependent_iff_card_eq_finrank_span.mp st.li
            rw [Fintype.card_fin] at this; simpa [Set.finrank] using this
      _ ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := Submodule.finrank_mono hsub
  have hfin_p : Module.finrank (ZMod 2) (Pauli st.m) = 2 * st.m := by
    change Module.finrank (ZMod 2) ((Fin st.m → ZMod 2) × (Fin st.m → ZMod 2)) = 2 * st.m
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]; omega
  have hfin_s : Module.finrank (ZMod 2) (Fin st.s → ZMod 2) = st.s := by
    rw [Module.finrank_pi, Fintype.card_fin]
  omega

open scoped Classical in
/-- Helper: single-sector weight-2 column bound for a pure CSS `StabState` using
`lem_graph_moore`, `css_graph_edge_projection`, and `lem_classical_est`. -/
theorem css_sector_bound {w T n : ℕ} {d : ℝ}
    (hw : 4 ≤ w) (hT : 1 ≤ T) (hn : 1 ≤ n)
    (hdist : 8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ d)
    (st : StabState w d true) (hm : st.m ≤ n)
    (hc : st.totalCost ≤ ((w + 1 : ℕ) : ℝ) ^ T * (n : ℝ))
    {x z : ℕ} (Hx : Matrix (Fin x) (Fin st.m) (ZMod 2))
    (Hz : Matrix (Fin z) (Fin st.m) (ZMod 2))
    (rowMap : Fin x ⊕ Fin z ≃ Fin st.s)
    (hxz : x + z = st.s)
    (hcomm : Hx * Hzᵀ = 0) (hx : Hx.rank = x) (hz : Hz.rank = z)
    (hRX : ∀ i : Fin x, st.R (rowMap (Sum.inl i)) = (Hx i, 0))
    (hRZ : ∀ j : Fin z, st.R (rowMap (Sum.inr j)) = (0, Hz j))
    (hHz_wt : ∀ j : Fin z, binWeight (fun q => Hz j q) ≤ w) :
    let B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
    let M : ℝ := B ^ 3
    let E : ℝ := (n : ℝ) / B
    let F : ℝ := 4 * E + 2 * (n : ℝ) / (T : ℝ)
    let A : Finset (Fin st.m) := Finset.univ.filter fun q =>
      st.IsLightGood M q ∧ binWeight (fun i : Fin x => Hx i q) = 2
    let k' := st.m - x - z
    (A.card : ℝ) ≤ (st.s : ℝ) - 3 * (k' : ℝ) / ((w - 2 : ℕ) : ℝ) + E +
      (3 * E + F) / ((w - 2 : ℕ) : ℝ) := by
  classical
  dsimp only
  set B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
  set M : ℝ := B ^ 3
  set E : ℝ := (n : ℝ) / B
  set F : ℝ := 4 * E + 2 * (n : ℝ) / (T : ℝ)
  set g : ℝ := 8 * B * Real.log (2 * (n : ℝ))
  set A : Finset (Fin st.m) := Finset.univ.filter fun q =>
    st.IsLightGood M q ∧ binWeight (fun i : Fin x => Hx i q) = 2
  set k' := st.m - x - z
  have hB_ge4 : 4 ≤ B := by
    calc (4 : ℝ) = ((4 : ℕ) : ℝ) ^ 1 := by norm_num
      _ ≤ ((w + 1 : ℕ) : ℝ) ^ T := by
          have : (4 : ℕ) ^ 1 ≤ (w + 1) ^ T :=
            (Nat.pow_le_pow_left (by omega : 4 ≤ w + 1) 1).trans
              (Nat.pow_le_pow_right (by omega : 1 ≤ w + 1) hT)
          exact_mod_cast this
  have hB_pos : 0 < B := by linarith
  have hM_pos : 0 < M := pow_pos hB_pos 3
  have hgM_le : g * M ≤ d := by
    have hB4 : ((w + 1 : ℕ) : ℝ) ^ (4 * T) = B ^ 4 := by
      rw [show B = ((w + 1 : ℕ) : ℝ) ^ T from rfl, ← pow_mul, mul_comm]
    rw [hB4] at hdist
    simpa [g, M, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hdist
  have hxn : x ≤ n := by
    have hsm : st.s ≤ st.m := stab_s_le_m st
    omega
  -- Apply `lem_graph_moore` to `restrictColumns Hx A` with `ε_e = (0, e_q)`
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let HA : Matrix (Fin x) (Fin A.card) (ZMod 2) := fun i e => Hx i (eA e).val
  let ε : Fin A.card → Pauli st.m := fun e => singlePauli (eA e).val (0, 1)
  let S : Submodule (ZMod 2) (Pauli st.m) := Submodule.span (ZMod 2) (Set.range st.R)
  have hli_ε : LinearIndependent (ZMod 2) ε := by
    rw [Fintype.linearIndependent_iff]
    intro c hc e
    have hq := congrFun (congrArg Prod.snd hc) (eA e).val
    simp only [Prod.snd_sum, Prod.smul_snd, ε, singlePauli, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, Prod.snd_zero, Pi.zero_apply] at hq
    rw [Finset.sum_eq_single e] at hq
    · simpa using hq
    · intro e' _ hne
      have : (eA e).val ≠ (eA e').val := fun h => hne (eA.injective (Subtype.ext h)).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hS_ker : ∀ c : Fin A.card → ZMod 2, (∑ e : Fin A.card, c e • ε e) ∈ S → HA *ᵥ c = 0 := by
    intro c hc
    have hmem_span : ∀ v ∈ S, ∀ a : Fin st.s, symp (st.R a) v = 0 := by
      intro v hv a
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, rfl⟩; exact st.comm a b
      · simp [symp]
      · intro u₁ u₂ _ _ h1 h2; rw [symp_add_right, h1, h2, add_zero]
      · intro α u _ hu; rw [symp_smul_right, hu, mul_zero]
    funext i
    have h0 := hmem_span _ hc (rowMap (Sum.inl i))
    rw [symp_sum_right, hRX i] at h0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, HA]
    rw [← h0]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [symp_smul_right, ε, symp_single, mul_comm]
  have hshort : ∀ C : Finset (Fin A.card), C.Nonempty → C.card < Nat.floor g →
      (∀ i : Fin x, ∑ e ∈ C, HA i e = 0) → (∑ e ∈ C, ε e) ∈ S := by
    intro C _ hClt hCcyc
    let v : Pauli st.m := ∑ e ∈ C, ε e
    have hv_syn : syndrome st.R v = 0 := by
      funext a
      rw [syndrome, symp_sum_right]
      obtain ⟨s, rfl⟩ := rowMap.surjective a
      cases s with
      | inl i =>
        rw [hRX i]
        simpa [ε, symp_single, HA] using hCcyc i
      | inr j =>
        rw [hRZ j]
        apply Finset.sum_eq_zero; intro e _; simp [ε, symp_single]
    have hv_cost : pauliCost st.c v < d := by
      have hsub : pauliSupp v ⊆ C.image (fun e => (eA e).val) := by
        intro q hq
        simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, v,
          Prod.fst_sum, Prod.snd_sum, ε, singlePauli, Finset.sum_apply, Pi.single_apply] at hq
        rcases hq with h1 | h2
        · simp at h1
        · by_contra hnot
          apply h2
          apply Finset.sum_eq_zero; intro e he
          have : q ≠ (eA e).val := fun h => hnot (Finset.mem_image.mpr ⟨e, he, h.symm⟩)
          simp [this]
      calc pauliCost st.c v
          ≤ ∑ q ∈ C.image (fun e => (eA e).val), st.c q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => (st.c_pos q).le
        _ = ∑ e ∈ C, st.c (eA e).val :=
            Finset.sum_image fun _ _ _ _ h => eA.injective (Subtype.ext h)
        _ ≤ ∑ _e ∈ C, M := Finset.sum_le_sum fun e _ => (Finset.mem_filter.mp (eA e).property).2.1.1
        _ = (C.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < (Nat.floor g : ℝ) * M := mul_lt_mul_of_pos_right (by exact_mod_cast hClt) hM_pos
        _ ≤ g * M := mul_le_mul_of_nonneg_right (Nat.floor_le (by
            have : (0 : ℝ) < Real.log (2 * (n : ℝ)) := Real.log_pos (by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              linarith)
            positivity)) hM_pos.le
        _ ≤ d := hgM_le
    by_contra hnot
    linarith [st.dist_ok v hv_syn hnot]
  have hgm := lem_graph_moore hn (Or.inl hxn) HA
    (fun e => (Finset.mem_filter.mp (eA e).property).2.2)
    S ε hli_ε hS_ker hB_ge4 (le_refl g) hshort
  -- Show `HA.rank = (restrictColumns Hx A).rank` and `t = tZ`
  have hrank_eq : HA.rank = (restrictColumns Hx A).rank := by
    let eA_fin : Fin A.card ≃ A := eA
    let p : (Fin A.card → ZMod 2) ≃ₗ[ZMod 2] (A → ZMod 2) :=
      LinearEquiv.piCongrLeft' (ZMod 2) (fun _ => ZMod 2) eA_fin
    have hcomp : HA.mulVecLin = (restrictColumns Hx A).mulVecLin.comp p.toLinearMap := by
      apply LinearMap.ext; intro v; funext i
      simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, Matrix.mulVec, dotProduct]
      rw [← eA_fin.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpv : (p.toLinearMap v) (eA_fin j) = v j := by
        change (LinearEquiv.piCongrLeft' (ZMod 2) (fun _ => ZMod 2) eA_fin v) (eA_fin j) = v j
        rw [LinearEquiv.piCongrLeft'_apply, Equiv.symm_apply_apply]
      rw [hpv]; rfl
    rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp_of_range_eq_top _ p.range]
  set a := (restrictColumns Hx A).rank
  set tZ := Module.finrank (ZMod 2) ↥(rowSpace Hz ⊓ supportedWords A)
  have ht_eq : Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) = tZ := by
    have hmem_S_iff : ∀ u : Fin st.m → ZMod 2, ((0 : Fin st.m → ZMod 2), u) ∈ S ↔ u ∈ rowSpace Hz := by
      intro u; constructor
      · intro hu
        rw [Submodule.mem_span_range_iff_exists_fun] at hu
        obtain ⟨c, hc⟩ := hu
        rw [rowSpace_eq_range]
        refine ⟨fun j => c (rowMap (Sum.inr j)), ?_⟩
        have h2 := congrArg Prod.snd hc
        rw [← rowMap.sum_comp, Fintype.sum_sum_type] at h2
        simp only [hRX, hRZ, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero,
          Finset.sum_const_zero, zero_add] at h2
        funext q
        have hq := congrFun h2 q
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hq
        simpa [Matrix.vecMul, dotProduct] using hq
      · intro hu
        rw [rowSpace_eq_range] at hu
        obtain ⟨c, hc⟩ := hu
        let d : Fin st.s → ZMod 2 := fun r =>
          match rowMap.symm r with
          | Sum.inl _ => 0
          | Sum.inr j => c j
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨d, ?_⟩
        rw [← rowMap.sum_comp, Fintype.sum_sum_type]
        simp only [d, Equiv.symm_apply_apply, zero_smul, Finset.sum_const_zero, zero_add, hRZ]
        refine Prod.ext (by simp [Prod.fst_sum]) ?_
        funext q
        have hq := congrFun hc q
        simp only [Matrix.vecMul, dotProduct] at hq
        simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact hq
    have hmem_span_iff : ∀ v : Pauli st.m, v ∈ Submodule.span (ZMod 2) (Set.range ε) ↔
        v.1 = 0 ∧ (∀ q ∉ A, v.2 q = 0) := by
      intro v; constructor
      · intro hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨e, rfl⟩
          refine ⟨by simp [ε, singlePauli], fun q hq => ?_⟩
          have : q ≠ (eA e).val := fun h => hq (h ▸ (eA e).property)
          simp [ε, singlePauli, this]
        · exact ⟨rfl, fun _ _ => rfl⟩
        · intro u₁ u₂ _ _ h1 h2
          exact ⟨by simp [h1.1, h2.1], fun q hq => by simp [h1.2 q hq, h2.2 q hq]⟩
        · intro α u _ hu
          exact ⟨by simp [hu.1], fun q hq => by simp [hu.2 q hq]⟩
      · rintro ⟨h1, h2⟩
        have hv_eq : v = ∑ e : Fin A.card, v.2 (eA e).val • ε e := by
          refine Prod.ext (by simp [h1, ε, singlePauli, Prod.fst_sum]) ?_
          funext q
          simp only [Prod.snd_sum, Prod.smul_snd, ε, singlePauli, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
          by_cases hq : q ∈ A
          · rw [Finset.sum_eq_single (eA.symm ⟨q, hq⟩)]
            · simp
            · intro e _ hne
              have : q ≠ (eA e).val := fun h => hne (eA.symm_apply_eq.mpr (Subtype.ext h)).symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [h2 q hq]
            symm; apply Finset.sum_eq_zero; intro e _
            have : q ≠ (eA e).val := fun h => hq (h ▸ (eA e).property)
            simp [this]
        rw [hv_eq]
        exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self e))
    let eIso : ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) ≃ₗ[ZMod 2]
        ↥(rowSpace Hz ⊓ supportedWords A) :=
      { toFun := fun v => ⟨v.val.2, by
          have ⟨h1, h2⟩ := (hmem_span_iff v.val).mp v.property.2
          have hv : v.val = (0, v.val.2) := Prod.ext h1 rfl
          refine ⟨(hmem_S_iff v.val.2).mp (hv ▸ v.property.1), ?_⟩
          exact (mem_supportedWords A v.val.2).mpr h2⟩
        invFun := fun u => ⟨(0, u.val),
          ⟨(hmem_S_iff u.val).mpr u.property.1,
           (hmem_span_iff (0, u.val)).mpr ⟨rfl, (mem_supportedWords A u.val).mp u.property.2⟩⟩⟩
        left_inv := fun v => Subtype.ext (Prod.ext ((hmem_span_iff v.val).mp v.property.2).1.symm rfl)
        right_inv := fun u => Subtype.ext rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eIso.finrank_eq
  set h := A.card - a - tZ
  have hh_le_E : (h : ℝ) < E := by
    have := hgm.2
    rw [hrank_eq, ht_eq] at this
    exact this
  have hbound_nat : a + tZ ≤ A.card := by
    have := hgm.1
    rw [hrank_eq, ht_eq] at this
    exact this
  -- Apply `css_graph_edge_projection` and `lem_classical_est`
  obtain ⟨P, hdisj, hP, hfull⟩ := exists_projection_columns Hx hx A
  have hproj := css_graph_edge_projection Hx Hz hcomm hx hz A P hdisj hP hfull
  set J := (A ∪ P)ᶜ
  let HzJ := restrictColumns Hz J
  have hHzJ_rk : HzJ.rank = z - tZ := hproj.1
  have hHzJ_ker : Module.finrank (ZMod 2) (LinearMap.ker HzJ.mulVecLin) = k' - h := hproj.2.1
  let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let HzJfin : Matrix (Fin z) (Fin J.card) (ZMod 2) := fun i j => HzJ i (eJ j)
  have hHzJfin_rk : HzJfin.rank = z - tZ := by
    let pE : (Fin J.card → ZMod 2) ≃ₗ[ZMod 2] (J → ZMod 2) :=
      LinearEquiv.piCongrLeft' (ZMod 2) (fun _ => ZMod 2) eJ
    have hcomp : HzJfin.mulVecLin = HzJ.mulVecLin.comp pE.toLinearMap := by
      ext v i
      simp only [Matrix.mulVecLin_apply, LinearMap.comp_apply, Matrix.mulVec, dotProduct]
      rw [← eJ.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [HzJfin, pE]
    rw [Matrix.rank, hcomp, LinearMap.range_comp_of_range_eq_top _ pE.range, ← Matrix.rank, hHzJ_rk]
  obtain ⟨p, H'fin, hp_eq, hH'fin_rk, hH'fin_span, hH'fin_row⟩ := exists_indep_row_basis HzJfin
  have hp_val : p = z - tZ := by
    rw [hp_eq, finrank_rowSpace_eq_rank, hHzJfin_rk]
  have hH'fin_wt : ∀ i : Fin p, binWeight (fun j => H'fin i j) ≤ w := fun i => by
    obtain ⟨a, ha⟩ := hH'fin_row i
    refine (Finset.card_le_card_of_injOn (fun j => (eJ j).val)
      (fun j hj => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ha] at hj ⊢
        exact hj)
      (fun _ _ _ _ h => eJ.injective (Subtype.ext h))).trans (hHz_wt a)
  have hH'fin_dist : ∀ v : Fin J.card → ZMod 2, v ≠ 0 → H'fin *ᵥ v = 0 →
      d ≤ ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), st.c (eJ j).val := by
    intro v hv hker
    let u : J → ZMod 2 := fun j => v (eJ.symm j)
    have hu_ne : u ≠ 0 := fun h0 => hv (funext fun j => by
      have := congrFun h0 (eJ j); simpa [u] using this)
    have hu_ker : HzJ *ᵥ u = 0 := by
      have horth : ∀ r ∈ rowSpace H'fin, ∑ j : Fin J.card, r j * v j = 0 := by
        intro r hr
        rw [rowSpace_eq_range] at hr
        obtain ⟨c, rfl⟩ := hr
        calc ∑ j : Fin J.card, (c ᵥ* H'fin) j * v j
            = ∑ i : Fin p, c i * ∑ j : Fin J.card, H'fin i j * v j := by
                simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := Finset.sum_eq_zero fun i _ => by
                have hi := congrFun hker i
                simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
                rw [hi, mul_zero]
      funext a
      have ha_mem : HzJfin a ∈ rowSpace H'fin := by
        rw [hH'fin_span, rowSpace_eq_range]
        exact ⟨Pi.single a 1, funext fun j => by simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
      have h0 := horth (HzJfin a) ha_mem
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← eJ.sum_comp]
      simpa [HzJfin, u] using h0
    obtain ⟨hHz_ext, hnot_Hx⟩ := hproj.2.2 u hu_ne hu_ker
    let extP : Pauli st.m := (extendWord J u, 0)
    have hext_syn : syndrome st.R extP = 0 := by
      funext r
      obtain ⟨s, rfl⟩ := rowMap.surjective r
      cases s with
      | inl i => dsimp only [syndrome]; rw [hRX i]; simp [symp, extP]
      | inr j =>
        dsimp only [syndrome]; rw [hRZ j]
        have := congrFun hHz_ext j
        simpa [symp, extP, Matrix.mulVec, dotProduct, mul_comm] using this
    have hext_notS : extP ∉ S := by
      intro hmem
      apply hnot_Hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      rw [rowSpace_eq_range]
      refine ⟨fun i => c (rowMap (Sum.inl i)), ?_⟩
      have h1 := congrArg Prod.fst hc
      rw [← rowMap.sum_comp, Fintype.sum_sum_type] at h1
      simp only [hRX, hRZ, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero,
        Finset.sum_const_zero, add_zero] at h1
      funext q
      have hq := congrFun h1 q
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hq
      simpa [Matrix.vecMul, dotProduct] using hq
    have hcost_ext : pauliCost st.c extP =
        ∑ j ∈ Finset.univ.filter (fun j => v j ≠ 0), st.c (eJ j).val := by
      unfold pauliCost
      symm
      refine Finset.sum_bij (fun j _ => (eJ j).val) ?_ ?_ ?_ ?_
      · intro j hj
        have hnz : v j ≠ 0 := (Finset.mem_filter.mp hj).2
        simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, extP,
          extendWord, LinearMap.coe_mk, AddHom.coe_mk, (eJ j).property, dite_true,
          Pi.zero_apply, ne_eq, not_true_eq_false, or_false]
        simpa [u] using hnz
      · intro _ _ _ _ h; exact eJ.injective (Subtype.ext h)
      · intro q hq
        simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, extP,
          extendWord, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ne_eq,
          not_true_eq_false, or_false] at hq
        have hqJ : q ∈ J := by by_contra hnot; simp [hnot] at hq
        refine ⟨eJ.symm ⟨q, hqJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simpa [hqJ, u] using hq
      · intro _ _; rfl
    exact hcost_ext ▸ st.dist_ok extP hext_syn hext_notS
  let clSt : ClassState w d :=
    { l := J.card
      p := p
      H := H'fin
      c := fun j => st.c (eJ j).val
      c_pos := fun _ => st.c_pos _
      full_rank := hH'fin_rk
      row_wt := hH'fin_wt
      dist_ok := hH'fin_dist }
  have hcl_cost : clSt.totalCost ≤ B * (n : ℝ) :=
    calc clSt.totalCost
        = ∑ j ∈ J, st.c j := by
            simp only [ClassState.totalCost, clSt]
            rw [eJ.sum_comp (fun x : J => st.c x.val), Finset.sum_coe_sort J]
      _ ≤ st.totalCost := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
            fun _ _ _ => (st.c_pos _).le
      _ ≤ B * (n : ℝ) := hc
  have hcl_est := lem_classical_est (by omega : 3 ≤ w) hT hn hdist clSt
    ((Finset.card_le_univ J).trans (by rw [Fintype.card_fin]; exact hm)) hcl_cost
  have hJp : clSt.l - clSt.p = k' - h := by
    have hker_dim := H'fin.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, hH'fin_rk, Module.finrank_pi, Fintype.card_fin] at hker_dim
    have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker H'fin.mulVecLin) =
        Module.finrank (ZMod 2) (LinearMap.ker HzJ.mulVecLin) := by
      have hsub : LinearMap.ker HzJfin.mulVecLin = LinearMap.ker H'fin.mulVecLin := by
        ext u
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        constructor
        · intro hu; funext i
          obtain ⟨a, ha⟩ := hH'fin_row i
          simpa [Matrix.mulVec, dotProduct, ha] using congrFun hu a
        · intro hu; funext a
          have ha : HzJfin a ∈ rowSpace H'fin := by
            rw [hH'fin_span, rowSpace_eq_range]
            exact ⟨Pi.single a 1, funext fun j => by simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
          rw [rowSpace_eq_range] at ha
          obtain ⟨c, hc⟩ := ha
          calc (HzJfin *ᵥ u) a = ∑ j : Fin J.card, (c ᵥ* H'fin) j * u j := by
                simp only [Matrix.mulVec, dotProduct, hc]
            _ = ∑ i : Fin p, c i * (H'fin *ᵥ u) i := by
                simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Matrix.mulVec]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by simp [hu]
      rw [← hsub]
      let eLin : (Fin J.card → ZMod 2) ≃ₗ[ZMod 2] (J → ZMod 2) :=
        LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eJ.symm
      let eSub : ↥(LinearMap.ker HzJfin.mulVecLin) ≃ₗ[ZMod 2] ↥(LinearMap.ker HzJ.mulVecLin) :=
        { toFun := fun v => ⟨eLin v.val, by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            funext i
            have hi : ∑ x : Fin J.card, HzJ i (eJ x) * v.val x = 0 := by
              have h0 := congrFun (LinearMap.mem_ker.mp v.property) i
              exact h0
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
            rw [← eJ.sum_comp]
            have heLin : ∀ x : Fin J.card, eLin v.val (eJ x) = v.val x := fun x => by
              change v.val (eJ.symm (eJ x)) = v.val x; rw [Equiv.symm_apply_apply]
            simp_rw [heLin]
            exact hi⟩
          invFun := fun u => ⟨fun j => u.val (eJ j), by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            funext i
            have hi := congrFun (LinearMap.mem_ker.mp u.property) i
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, HzJfin] at hi ⊢
            rw [← hi, ← eJ.sum_comp]⟩
          left_inv := fun v => Subtype.ext (funext fun j => by simp [eLin])
          right_inv := fun u => Subtype.ext (funext fun j => by simp [eLin])
          map_add' := fun _ _ => Subtype.ext rfl
          map_smul' := fun _ _ => Subtype.ext rfl }
      exact eSub.finrank_eq
    change J.card - p = k' - h
    rw [hHzJ_ker] at hker_eq
    omega
  -- Combine `3(k' - h) ≤ (w - 2)(z - tZ) + F`, `A.card = a + tZ + h`, `a ≤ x`, `x + z = s`, `h ≤ E`
  have hw2_pos : (0 : ℝ) < ((w - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_eq : (A.card : ℝ) = (a : ℝ) + (tZ : ℝ) + (h : ℝ) := by
    have : a + tZ + h = A.card := by omega
    exact_mod_cast this.symm
  have ha_le_x : (a : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast (show a ≤ x by
      simpa [a, hx, restrictColumns] using Hx.rank_submatrix_le id (fun i : A => i.val))
  have hxz_eq : (x : ℝ) + (z : ℝ) = (st.s : ℝ) := by exact_mod_cast hxz
  have hp_le_z : (p : ℝ) + (tZ : ℝ) ≤ (z : ℝ) := by
    have htz_le : tZ ≤ z := by
      have h1 : tZ ≤ Module.finrank (ZMod 2) (rowSpace Hz) := Submodule.finrank_mono inf_le_left
      rw [finrank_rowSpace_eq_rank, hz] at h1; exact h1
    have : p + tZ = z := by omega
    exact_mod_cast this.le
  have hk_h : (k' : ℝ) - (h : ℝ) ≤ ((k' - h : ℕ) : ℝ) := by
    by_cases hle : h ≤ k'
    · exact (Nat.cast_sub hle).ge
    · have : (k' : ℝ) - (h : ℝ) ≤ 0 := by
        have : (k' : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : k' < h)
        linarith
      exact this.trans (Nat.cast_nonneg _)
  have hcl_ineq : 3 * ((k' : ℝ) - (h : ℝ)) ≤ ((w - 2 : ℕ) : ℝ) * ((z : ℝ) - (tZ : ℝ)) + F := by
    have h1 : 3 * ((k' - h : ℕ) : ℝ) ≤ ((w - 2 : ℕ) : ℝ) * (p : ℝ) + F := by
      have h1' := hcl_est
      change 3 * ((clSt.l - clSt.p : ℕ) : ℝ) ≤ ((w - 2 : ℕ) : ℝ) * (clSt.p : ℝ) + F at h1'
      rw [hJp] at h1'; exact h1'
    have h2 : (p : ℝ) ≤ (z : ℝ) - (tZ : ℝ) := by linarith
    nlinarith
  have hdiv : 3 * (k' : ℝ) / ((w - 2 : ℕ) : ℝ) - 3 * (h : ℝ) / ((w - 2 : ℕ) : ℝ) ≤
      (z : ℝ) - (tZ : ℝ) + F / ((w - 2 : ℕ) : ℝ) := by
    rw [← sub_div, div_le_iff₀ hw2_pos]
    have := div_mul_cancel₀ F hw2_pos.ne'
    linarith
  rw [hA_eq]
  have h3h : 3 * (h : ℝ) / ((w - 2 : ℕ) : ℝ) ≤ 3 * E / ((w - 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hw2_pos.le
  have : (3 * E + F) / ((w - 2 : ℕ) : ℝ) = 3 * E / ((w - 2 : ℕ) : ℝ) + F / ((w - 2 : ℕ) : ℝ) :=
    add_div _ _ _
  linarith

/-- Helper: swap `X` and `Z` in `ExistsQLDPCCSSCode`? No, we just swap `Hx`/`Hz` in a `StabState`! -/
def swap_pure_css_state {w : ℕ} {d : ℝ} (st : StabState w d true) : StabState w d true :=
  let sw : Pauli st.m →ₗ[ZMod 2] Pauli st.m :=
    { toFun := fun u => (u.2, u.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsw_inj : Function.Injective sw := fun u v h =>
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hsw_symp : ∀ u v, symp (sw u) (sw v) = symp u v := fun u v => by
    simp [sw, symp, add_comm]
  have hsw_wt : ∀ u, pauliWeight (sw u) = pauliWeight u := fun u => by
    unfold pauliWeight pauliSupp; congr 1; ext i; simp [sw, or_comm]
  { m := st.m, s := st.s, R := fun a => sw (st.R a), c := st.c, c_pos := st.c_pos,
    li := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : ∑ a : Fin st.s, c a • st.R a = 0 := hsw_inj (by
        rw [map_sum, map_zero]
        simpa [map_smul] using hc)
      exact Fintype.linearIndependent_iff.mp st.li c h0,
    comm := fun a b => by rw [hsw_symp]; exact st.comm a b,
    row_wt := fun a => by rw [hsw_wt]; exact st.row_wt a,
    pure_ok := fun _ a => (st.pure_ok rfl a).symm,
    dist_ok := fun v hv hnot => by
      have hsw_v : syndrome st.R (sw v) = 0 := by
        funext a
        have := congrFun hv a
        have h2 : symp (st.R a) (sw v) = symp (sw (st.R a)) v := by
          rw [← hsw_symp (sw (st.R a)) v]; rfl
        rw [syndrome, h2]; exact this
      have hnot' : sw v ∉ Submodule.span (ZMod 2) (Set.range st.R) := by
        intro hmem; apply hnot
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
        obtain ⟨c, hc⟩ := hmem
        refine ⟨c, ?_⟩
        have := congrArg sw hc
        rw [map_sum] at this
        have hss : sw (sw v) = v := rfl
        rw [hss] at this
        simpa [map_smul] using this
      have hcost : pauliCost st.c (sw v) = pauliCost st.c v := by
        unfold pauliCost pauliSupp; congr 1; ext i; simp [sw, or_comm]
      exact hcost ▸ st.dist_ok (sw v) hsw_v hnot' }

set_option maxHeartbeats 800000 in
/-- The starting point of the deletion rounds for a CSS code: independent rows of `Hx` and `Hz`
as pure checks, and unit site costs. Only the row weights of `Hx` and `Hz` are used. -/
theorem css_initial_state {n d w mX mZ : ℕ}
    (Hx0 : Matrix (Fin mX) (Fin n) (ZMod 2)) (Hz0 : Matrix (Fin mZ) (Fin n) (ZMod 2))
    (hcomm0 : ∀ (i : Fin mX) (j : Fin mZ), ∑ t : Fin n, Hx0 i t * Hz0 j t = 0)
    (hxr0 : ∀ i : Fin mX, binWeight (fun t : Fin n => Hx0 i t) ≤ w)
    (hzr0 : ∀ j : Fin mZ, binWeight (fun t : Fin n => Hz0 j t) ≤ w)
    (hdZ0 : ∀ v : Fin n → ZMod 2, (∀ i : Fin mX, ∑ t : Fin n, Hx0 i t * v t = 0) →
      v ∉ rowSpace Hz0 → d ≤ binWeight v)
    (hdX0 : ∀ v : Fin n → ZMod 2, (∀ j : Fin mZ, ∑ t : Fin n, Hz0 j t * v t = 0) →
      v ∉ rowSpace Hx0 → d ≤ binWeight v) :
    ∃ st0 : StabState w (d : ℝ) true, st0.m = n ∧
      st0.s = Module.finrank (ZMod 2) (rowSpace Hx0) + Module.finrank (ZMod 2) (rowSpace Hz0) ∧
      ∀ q, st0.c q = 1 := by
  classical
  obtain ⟨rX, Bx, hrX_eq, hBx_rk, hBx_span, hBx_row⟩ := exists_indep_row_basis Hx0
  obtain ⟨rZ, Bz, hrZ_eq, hBz_rk, hBz_span, hBz_row⟩ := exists_indep_row_basis Hz0
  have hcommB : Bx * Bzᵀ = 0 := by
    ext i j
    obtain ⟨a, ha⟩ := hBx_row i
    obtain ⟨b, hb⟩ := hBz_row j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, ha, hb] using hcomm0 a b
  let R0 : Fin (rX + rZ) → Pauli n := fun t =>
    match finSumFinEquiv.symm t with
    | Sum.inl i => (Bx i, 0)
    | Sum.inr j => (0, Bz j)
  have hBx_li : LinearIndependent (ZMod 2) (fun i : Fin rX => Bx i) := by
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun i : Fin rX => Bx i))) = rX := by
      have := Matrix.rank_eq_finrank_span_row Bx
      rw [hBx_rk] at this; exact this.symm
    exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Fintype.card_fin]; exact h1.symm)
  have hBz_li : LinearIndependent (ZMod 2) (fun j : Fin rZ => Bz j) := by
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun j : Fin rZ => Bz j))) = rZ := by
      have := Matrix.rank_eq_finrank_span_row Bz
      rw [hBz_rk] at this; exact this.symm
    exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Fintype.card_fin]; exact h1.symm)
  have hR0_li : LinearIndependent (ZMod 2) R0 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hX : ∑ i : Fin rX, c (finSumFinEquiv (Sum.inl i)) • Bx i = 0 := by
      have h1 := congrArg Prod.fst hc
      simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero] at h1
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at h1
      simpa [R0] using h1
    have hZ : ∑ j : Fin rZ, c (finSumFinEquiv (Sum.inr j)) • Bz j = 0 := by
      have h2 := congrArg Prod.snd hc
      simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero] at h2
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at h2
      simpa [R0] using h2
    intro t
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective t
    cases s with
    | inl i => exact Fintype.linearIndependent_iff.mp hBx_li _ hX i
    | inr j => exact Fintype.linearIndependent_iff.mp hBz_li _ hZ j
  refine ⟨{
      m := n
      s := rX + rZ
      R := R0
      c := fun _ => 1
      c_pos := fun _ => one_pos
      li := hR0_li
      comm := fun a b => by
        obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
        obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective b
        cases sa with
        | inl i =>
          cases sb with
          | inl i' => simp [R0, symp]
          | inr j =>
            simp only [R0, Equiv.symm_apply_apply, symp, Prod.fst_zero, Prod.snd_zero,
              dotProduct_zero, zero_dotProduct, zero_add]
            have := congrFun (congrFun hcommB i) j
            simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using this
        | inr j =>
          cases sb with
          | inl i =>
            simp only [R0, Equiv.symm_apply_apply, symp, Prod.fst_zero, Prod.snd_zero,
              dotProduct_zero, zero_dotProduct, add_zero]
            have := congrFun (congrFun hcommB i) j
            simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mul_comm] using this
          | inr j' => simp [R0, symp]
      row_wt := fun a => by
        obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
        cases sa with
        | inl i =>
          obtain ⟨r, hr⟩ := hBx_row i
          have : pauliWeight (Bx i, 0) = binWeight (Hx0 r) := by
            unfold pauliWeight binWeight pauliSupp; congr 1; ext q; simp [hr]
          simpa [R0, this] using hxr0 r
        | inr j =>
          obtain ⟨r, hr⟩ := hBz_row j
          have : pauliWeight (0, Bz j) = binWeight (Hz0 r) := by
            unfold pauliWeight binWeight pauliSupp; congr 1; ext q; simp [hr]
          simpa [R0, this] using hzr0 r
      pure_ok := fun _ a => by
        obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective a
        cases sa with
        | inl i => exact Or.inr (by simp [R0])
        | inr j => exact Or.inl (by simp [R0])
      dist_ok := fun v hv hnot => by
        have hcost : pauliCost (fun _ => (1 : ℝ)) v = (pauliWeight v : ℝ) := by
          simp [pauliCost, pauliWeight]
        rw [hcost]
        have hkerZ : ∀ j : Fin mZ, ∑ q : Fin n, Hz0 j q * v.1 q = 0 := by
          intro j
          have hmem : (fun q => Hz0 j q) ∈ rowSpace Bz := by
            rw [hBz_span, rowSpace_eq_range]
            exact ⟨Pi.single j 1, funext fun q => by simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
          rw [rowSpace_eq_range] at hmem; obtain ⟨c, hc⟩ := hmem
          calc ∑ q, Hz0 j q * v.1 q
              = ∑ i : Fin rZ, c i * ∑ q, Bz i q * v.1 q := by
                  simp_rw [← hc, Matrix.vecMul, dotProduct, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun i _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
            _ = 0 := Finset.sum_eq_zero fun i _ => by
                  have := congrFun hv (finSumFinEquiv (Sum.inr i))
                  have h0 : ∑ q, Bz i q * v.1 q = 0 := by
                    simpa [syndrome, R0, symp, dotProduct] using this
                  rw [h0, mul_zero]
        have hkerX : ∀ i : Fin mX, ∑ q : Fin n, Hx0 i q * v.2 q = 0 := by
          intro i
          have hmem : (fun q => Hx0 i q) ∈ rowSpace Bx := by
            rw [hBx_span, rowSpace_eq_range]
            exact ⟨Pi.single i 1, funext fun q => by simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
          rw [rowSpace_eq_range] at hmem; obtain ⟨c, hc⟩ := hmem
          calc ∑ q, Hx0 i q * v.2 q
              = ∑ r : Fin rX, c r * ∑ q, Bx r q * v.2 q := by
                  simp_rw [← hc, Matrix.vecMul, dotProduct, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun r _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
            _ = 0 := Finset.sum_eq_zero fun r _ => by
                  have := congrFun hv (finSumFinEquiv (Sum.inl r))
                  have h0 : ∑ q, Bx r q * v.2 q = 0 := by
                    simpa [syndrome, R0, symp, dotProduct] using this
                  rw [h0, mul_zero]
        have hnot_or : v.1 ∉ rowSpace Hx0 ∨ v.2 ∉ rowSpace Hz0 := by
          by_contra hall; push Not at hall; apply hnot
          have h1 : v.1 ∈ rowSpace Bx := hBx_span.symm ▸ hall.1
          have h2 : v.2 ∈ rowSpace Bz := hBz_span.symm ▸ hall.2
          rw [rowSpace_eq_range] at h1 h2
          obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
          rw [Submodule.mem_span_range_iff_exists_fun]
          refine ⟨fun t => match finSumFinEquiv.symm t with
            | Sum.inl i => c1 i | Sum.inr j => c2 j, ?_⟩
          rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
          refine Prod.ext ?_ ?_
          · funext q
            have hq1 := congrFun hc1 q
            simp only [R0, Equiv.symm_apply_apply, Prod.fst_add, Prod.fst_sum, Prod.smul_fst,
              smul_zero, Finset.sum_const_zero, add_zero, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul]
            simpa [Matrix.vecMul, dotProduct] using hq1
          · funext q
            have hq2 := congrFun hc2 q
            simp only [R0, Equiv.symm_apply_apply, Prod.snd_add, Prod.snd_sum, Prod.smul_snd,
              smul_zero, Finset.sum_const_zero, zero_add, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul]
            simpa [Matrix.vecMul, dotProduct] using hq2
        rcases hnot_or with hx_not | hz_not
        · have hd_le := hdX0 v.1 hkerZ hx_not
          have hwt_le : binWeight v.1 ≤ pauliWeight v :=
            Finset.card_le_card fun q hq => by
              simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              exact Or.inl hq
          exact_mod_cast hd_le.trans hwt_le
        · have hd_le := hdZ0 v.2 hkerX hz_not
          have hwt_le : binWeight v.2 ≤ pauliWeight v :=
            Finset.card_le_card fun q hq => by
              simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              exact Or.inr hq
          exact_mod_cast hd_le.trans hwt_le }, rfl, ?_, fun _ => rfl⟩
  dsimp only
  omega

set_option maxHeartbeats 800000 in
/-- **`thm:css-superlog`, finite bound with strict inequality.** The hypothesis bounds the row
weights only. -/
theorem css_superlog_finite {n k d w T : ℕ}
    (hn : 1 ≤ n) (hw : 4 ≤ w) (hT : 1 ≤ T)
    (hcode : ExistsRowWeightCSSCode n k d w)
    (hd : 8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ (d : ℝ)) :
    (k : ℝ) / (n : ℝ) < ((w - 4 : ℕ) : ℝ) * ((w - 2 : ℕ) : ℝ) / ((w : ℝ) ^ 2 + 2) + 8 / (T : ℝ) := by
  classical
  obtain ⟨mX, mZ, Hx0, Hz0, hcomm0, hxr0, hzr0, hdim0, hdZ0, hdX0⟩ := hcode
  obtain ⟨st0, hst0_m, hst0_s, hst0_c⟩ :=
    css_initial_state Hx0 Hz0 hcomm0 hxr0 hzr0 hdZ0 hdX0
  set rX := Module.finrank (ZMod 2) (rowSpace Hx0)
  set rZ := Module.finrank (ZMod 2) (rowSpace Hz0)
  obtain ⟨st, hm, hs, hdim, hcost, hbad⟩ :=
    lem_quantum_deletion (by omega : 3 ≤ w) hT hn hd st0 hst0_m
      (by simp [StabState.totalCost, hst0_c, hst0_m])
  set B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
  set M : ℝ := B ^ 3
  set E : ℝ := (n : ℝ) / B
  set D : ℝ := E + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ)
  set F : ℝ := 4 * E + 2 * (n : ℝ) / (T : ℝ)
  obtain ⟨x, z, Hx, Hz, rowMap, hxz, hcomm, hx, hz, hRX, hRZ, hHx_wt, hHz_wt⟩ :=
    split_pure_css_state st
  have hX_bnd := css_sector_bound hw hT hn hd st hm hcost Hx Hz rowMap hxz hcomm hx hz hRX hRZ hHz_wt
  let Hx_col2 : Finset (Fin st.m) := Finset.univ.filter fun q =>
    st.IsLightGood M q ∧ binWeight (fun i : Fin x => Hx i q) = 2
  let Hz_col2 : Finset (Fin st.m) := Finset.univ.filter fun q =>
    st.IsLightGood M q ∧ binWeight (fun j : Fin z => Hz j q) = 2
  have hZ_bnd : (Hz_col2.card : ℝ) ≤ (st.s : ℝ) - 3 * ((st.m - x - z : ℕ) : ℝ) / ((w - 2 : ℕ) : ℝ) +
      E + (3 * E + F) / ((w - 2 : ℕ) : ℝ) := by
    let rowMap' : Fin z ⊕ Fin x ≃ Fin st.s := (Equiv.sumComm (Fin z) (Fin x)).trans rowMap
    have hcomm' : Hz * Hxᵀ = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hcomm
    let st' := swap_pure_css_state st
    have hm' : st'.m = st.m := rfl
    have hs' : st'.s = st.s := rfl
    have hc' : st'.c = st.c := rfl
    have hR' : ∀ a, st'.R a = ((st.R a).2, (st.R a).1) := fun _ => rfl
    have hcost' : st'.totalCost ≤ ((w + 1 : ℕ) : ℝ) ^ T * (n : ℝ) := by
      have heq : st'.totalCost = st.totalCost := rfl
      rw [heq]; exact hcost
    have hb := css_sector_bound hw hT hn hd st' (hm'.symm ▸ hm) hcost'
      Hz Hx rowMap' (by rw [add_comm]; exact hxz) hcomm' hz hx
      (fun j => by
        change ((st.R (rowMap (Sum.inr j))).2, (st.R (rowMap (Sum.inr j))).1) = (Hz j, 0)
        rw [hRZ j])
      (fun i => by
        change ((st.R (rowMap (Sum.inl i))).2, (st.R (rowMap (Sum.inl i))).1) = (0, Hx i)
        rw [hRX i])
      hHx_wt
    have hsw_syn : ∀ (q : Fin st.m) (p : ZMod 2 × ZMod 2),
        binWeight (syndrome st'.R (singlePauli q p)) =
          binWeight (syndrome st.R (singlePauli q (p.2, p.1))) := fun q p =>
      Finset.card_bij (fun a _ => a)
        (fun a ha => by
          have hnz := (Finset.mem_filter.mp ha).2
          have heq : syndrome st'.R (singlePauli q p) a = syndrome st.R (singlePauli q (p.2, p.1)) a := by
            change symp ((st.R a).2, (st.R a).1) (singlePauli q p) = symp (st.R a) (singlePauli q (p.2, p.1))
            rw [symp_single, symp_single, add_comm]
          rw [heq] at hnz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
        (fun _ _ _ _ h => h)
        (fun a ha => by
          have hnz := (Finset.mem_filter.mp ha).2
          have heq : syndrome st'.R (singlePauli q p) a = syndrome st.R (singlePauli q (p.2, p.1)) a := by
            change symp ((st.R a).2, (st.R a).1) (singlePauli q p) = symp (st.R a) (singlePauli q (p.2, p.1))
            rw [symp_single, symp_single, add_comm]
          rw [← heq] at hnz
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩, rfl⟩)
    have hcard_eq : (Finset.univ.filter fun q : Fin st'.m =>
        st'.IsLightGood M q ∧ binWeight (fun i : Fin z => Hz i q) = 2).card = Hz_col2.card := by
      refine Finset.card_bij (fun q _ => q) (fun q hq => ?_) (fun _ _ _ _ h => h) (fun q hq => ?_)
      · have ⟨⟨hcq, h2⟩, hw⟩ := (Finset.mem_filter.mp hq).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hcq, fun p hp => ?_⟩, hw⟩
        have hp' : (p.2, p.1) ≠ 0 := fun h => hp (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        have := h2 (p.2, p.1) hp'
        rw [hsw_syn q (p.2, p.1)] at this; exact this
      · have ⟨⟨hcq, h2⟩, hw⟩ := (Finset.mem_filter.mp hq).2
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hcq, fun p hp => ?_⟩, hw⟩, rfl⟩
        rw [hsw_syn q p]
        have hp' : (p.2, p.1) ≠ 0 := fun h => hp (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        exact h2 (p.2, p.1) hp'
    dsimp only at hb
    rw [show ((w + 1 : ℕ) : ℝ) ^ T = B from rfl] at hb
    change ((Finset.univ.filter fun q : Fin st'.m =>
      st'.IsLightGood M q ∧ binWeight (fun i : Fin z => Hz i q) = 2).card : ℝ) ≤
        (st'.s : ℝ) - 3 * ((st'.m - z - x : ℕ) : ℝ) / ((w - 2 : ℕ) : ℝ) +
          E + (3 * E + F) / ((w - 2 : ℕ) : ℝ) at hb
    rw [hcard_eq] at hb
    have hsub_eq : st'.m - z - x = st.m - x - z := by change st.m - z - x = st.m - x - z; omega
    rw [hsub_eq] at hb
    exact hb
  -- Double-count incidences on light-good sites
  let LG : Finset (Fin st.m) := Finset.univ.filter fun q => st.IsLightGood M q
  have hLG_ge : (st.m : ℝ) - D ≤ (LG.card : ℝ) := by
    have : LG.card + (Finset.univ.filter fun q => ¬ st.IsLightGood M q).card = st.m := by
      simpa [LG] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun q : Fin st.m => st.IsLightGood M q)
    have hcast : (LG.card : ℝ) + ((Finset.univ.filter fun q => ¬ st.IsLightGood M q).card : ℝ) = (st.m : ℝ) := by
      exact_mod_cast this
    linarith
  have hcol_ge2 : ∀ q ∈ LG,
      2 ≤ binWeight (fun i : Fin x => Hx i q) ∧ 2 ≤ binWeight (fun j : Fin z => Hz j q) := by
    intro q hq
    have hlg := (Finset.mem_filter.mp hq).2.2
    constructor
    · refine (hlg (0, 1) (by decide)).trans_eq ?_
      unfold binWeight
      refine Finset.card_bij
        (fun a ha => match hs : rowMap.symm a with
          | Sum.inl i => i
          | Sum.inr j => by
              have hnz : symp (st.R a) (singlePauli q (0, 1)) ≠ 0 := (Finset.mem_filter.mp ha).2
              have ha_eq : a = rowMap (Sum.inr j) := by
                have := congrArg rowMap hs; simpa using this
              rw [ha_eq, hRZ j] at hnz; simp [symp_single] at hnz)
        ?_ ?_ ?_
      · intro a ha
        have hnz : symp (st.R a) (singlePauli q (0, 1)) ≠ 0 := (Finset.mem_filter.mp ha).2
        split
        · rename_i i hs
          have ha_eq : a = rowMap (Sum.inl i) := by have := congrArg rowMap hs; simpa using this
          rw [ha_eq, hRX i] at hnz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [symp_single] using hnz⟩
        · rename_i j hs
          have ha_eq : a = rowMap (Sum.inr j) := by have := congrArg rowMap hs; simpa using this
          rw [ha_eq, hRZ j] at hnz; simp [symp_single] at hnz
      · intro a₁ ha₁ a₂ ha₂ heq
        split at heq <;> split at heq
        · rename_i i₁ h1 i₂ h2
          subst heq
          have e1 : a₁ = rowMap (Sum.inl i₁) := by have := congrArg rowMap h1; simpa using this
          have e2 : a₂ = rowMap (Sum.inl i₁) := by have := congrArg rowMap h2; simpa using this
          exact e1.trans e2.symm
        · rename_i i₁ h1 j₂ h2
          have hnz : symp (st.R a₂) (singlePauli q (0, 1)) ≠ 0 := (Finset.mem_filter.mp ha₂).2
          have e2 : a₂ = rowMap (Sum.inr j₂) := by have := congrArg rowMap h2; simpa using this
          rw [e2, hRZ j₂] at hnz; simp [symp_single] at hnz
        · rename_i j₁ h1 i₂ h2
          have hnz : symp (st.R a₁) (singlePauli q (0, 1)) ≠ 0 := (Finset.mem_filter.mp ha₁).2
          have e1 : a₁ = rowMap (Sum.inr j₁) := by have := congrArg rowMap h1; simpa using this
          rw [e1, hRZ j₁] at hnz; simp [symp_single] at hnz
        · rename_i j₁ h1 j₂ h2
          have hnz : symp (st.R a₁) (singlePauli q (0, 1)) ≠ 0 := (Finset.mem_filter.mp ha₁).2
          have e1 : a₁ = rowMap (Sum.inr j₁) := by have := congrArg rowMap h1; simpa using this
          rw [e1, hRZ j₁] at hnz; simp [symp_single] at hnz
      · intro i hi
        have hnz : Hx i q ≠ 0 := (Finset.mem_filter.mp hi).2
        refine ⟨rowMap (Sum.inl i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change symp (st.R (rowMap (Sum.inl i))) (singlePauli q (0, 1)) ≠ 0
          rw [hRX i]; simpa [symp_single] using hnz
        · split
          · rename_i i' hs; rw [Equiv.symm_apply_apply] at hs; cases hs; rfl
          · rename_i j' hs; rw [Equiv.symm_apply_apply] at hs; cases hs
    · refine (hlg (1, 0) (by decide)).trans_eq ?_
      unfold binWeight
      refine Finset.card_bij
        (fun a ha => match hs : rowMap.symm a with
          | Sum.inr j => j
          | Sum.inl i => by
              have hnz : symp (st.R a) (singlePauli q (1, 0)) ≠ 0 := (Finset.mem_filter.mp ha).2
              have ha_eq : a = rowMap (Sum.inl i) := by have := congrArg rowMap hs; simpa using this
              rw [ha_eq, hRX i] at hnz; simp [symp_single] at hnz)
        ?_ ?_ ?_
      · intro a ha
        have hnz : symp (st.R a) (singlePauli q (1, 0)) ≠ 0 := (Finset.mem_filter.mp ha).2
        split
        · rename_i j hs
          have ha_eq : a = rowMap (Sum.inr j) := by have := congrArg rowMap hs; simpa using this
          rw [ha_eq, hRZ j] at hnz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [symp_single] using hnz⟩
        · rename_i i hs
          have ha_eq : a = rowMap (Sum.inl i) := by have := congrArg rowMap hs; simpa using this
          rw [ha_eq, hRX i] at hnz; simp [symp_single] at hnz
      · intro a₁ ha₁ a₂ ha₂ heq
        split at heq <;> split at heq
        · rename_i j₁ h1 j₂ h2
          subst heq
          have e1 : a₁ = rowMap (Sum.inr j₁) := by have := congrArg rowMap h1; simpa using this
          have e2 : a₂ = rowMap (Sum.inr j₁) := by have := congrArg rowMap h2; simpa using this
          exact e1.trans e2.symm
        · rename_i j₁ h1 i₂ h2
          have hnz : symp (st.R a₂) (singlePauli q (1, 0)) ≠ 0 := (Finset.mem_filter.mp ha₂).2
          have e2 : a₂ = rowMap (Sum.inl i₂) := by have := congrArg rowMap h2; simpa using this
          rw [e2, hRX i₂] at hnz; simp [symp_single] at hnz
        · rename_i i₁ h1 j₂ h2
          have hnz : symp (st.R a₁) (singlePauli q (1, 0)) ≠ 0 := (Finset.mem_filter.mp ha₁).2
          have e1 : a₁ = rowMap (Sum.inl i₁) := by have := congrArg rowMap h1; simpa using this
          rw [e1, hRX i₁] at hnz; simp [symp_single] at hnz
        · rename_i i₁ h1 i₂ h2
          have hnz : symp (st.R a₁) (singlePauli q (1, 0)) ≠ 0 := (Finset.mem_filter.mp ha₁).2
          have e1 : a₁ = rowMap (Sum.inl i₁) := by have := congrArg rowMap h1; simpa using this
          rw [e1, hRX i₁] at hnz; simp [symp_single] at hnz
      · intro j hj
        have hnz : Hz j q ≠ 0 := (Finset.mem_filter.mp hj).2
        refine ⟨rowMap (Sum.inr j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change symp (st.R (rowMap (Sum.inr j))) (singlePauli q (1, 0)) ≠ 0
          rw [hRZ j]; simpa [symp_single] using hnz
        · split
          · rename_i j' hs; rw [Equiv.symm_apply_apply] at hs; cases hs; rfl
          · rename_i i' hs; rw [Equiv.symm_apply_apply] at hs; cases hs
  -- Total incidence bound `w * s ≥ 6 * (m - D) - lX - lZ`
  have hinc_X : 3 * LG.card - Hx_col2.card ≤ w * x := by
    have hrow : ∑ i : Fin x, binWeight (fun q => Hx i q) ≤ w * x := by
      calc ∑ i : Fin x, binWeight (fun q => Hx i q)
          ≤ ∑ _i : Fin x, w := Finset.sum_le_sum fun i _ => hHx_wt i
        _ = w * x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hswap : ∑ i : Fin x, binWeight (fun q => Hx i q) =
        ∑ q : Fin st.m, binWeight (fun i => Hx i q) := by
      simp only [binWeight, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap] at hrow
    have hsub : Hx_col2 ⊆ LG := fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩
    have hlow : 3 * (LG \ Hx_col2).card + 2 * Hx_col2.card ≤ ∑ q : Fin st.m, binWeight (fun i => Hx i q) := by
      calc 3 * (LG \ Hx_col2).card + 2 * Hx_col2.card
          = (∑ _q ∈ LG \ Hx_col2, 3) + (∑ _q ∈ Hx_col2, 2) := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (∑ q ∈ LG \ Hx_col2, binWeight (fun i => Hx i q)) + (∑ q ∈ Hx_col2, binWeight (fun i => Hx i q)) :=
            add_le_add
              (Finset.sum_le_sum fun q hq => by
                have h2 := (hcol_ge2 q (Finset.mem_sdiff.mp hq).1).1
                have hne : binWeight (fun i => Hx i q) ≠ 2 := fun h =>
                  (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2, h⟩)
                omega)
              (Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.2.ge)
        _ = ∑ q ∈ LG, binWeight (fun i => Hx i q) := by
            rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hsub]
        _ ≤ ∑ q : Fin st.m, binWeight (fun i => Hx i q) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hinc_Z : 3 * LG.card - Hz_col2.card ≤ w * z := by
    have hrow : ∑ j : Fin z, binWeight (fun q => Hz j q) ≤ w * z := by
      calc ∑ j : Fin z, binWeight (fun q => Hz j q)
          ≤ ∑ _j : Fin z, w := Finset.sum_le_sum fun j _ => hHz_wt j
        _ = w * z := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hswap : ∑ j : Fin z, binWeight (fun q => Hz j q) =
        ∑ q : Fin st.m, binWeight (fun j => Hz j q) := by
      simp only [binWeight, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap] at hrow
    have hsub : Hz_col2 ⊆ LG := fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩
    have hlow : 3 * (LG \ Hz_col2).card + 2 * Hz_col2.card ≤ ∑ q : Fin st.m, binWeight (fun j => Hz j q) := by
      calc 3 * (LG \ Hz_col2).card + 2 * Hz_col2.card
          = (∑ _q ∈ LG \ Hz_col2, 3) + (∑ _q ∈ Hz_col2, 2) := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (∑ q ∈ LG \ Hz_col2, binWeight (fun j => Hz j q)) + (∑ q ∈ Hz_col2, binWeight (fun j => Hz j q)) :=
            add_le_add
              (Finset.sum_le_sum fun q hq => by
                have h2 := (hcol_ge2 q (Finset.mem_sdiff.mp hq).1).2
                have hne : binWeight (fun j => Hz j q) ≠ 2 := fun h =>
                  (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2, h⟩)
                omega)
              (Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.2.ge)
        _ = ∑ q ∈ LG, binWeight (fun j => Hz j q) := by
            rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hsub]
        _ ≤ ∑ q : Fin st.m, binWeight (fun j => Hz j q) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    omega
  -- Combine into `(w^2 + 2) / (w - 2) * k ≤ (w - 4) * n + err` and apply `err_css_lt`
  have hdim_eq : st.m + rX + rZ = n + st.s := by
    have := hdim; rw [hst0_m, hst0_s] at this; omega
  have hks_le : k + rX + rZ ≤ n := hdim0
  have hk_le_k' : k ≤ st.m - x - z := by omega
  have hst_m_eq : (st.m : ℝ) = ((st.m - x - z : ℕ) : ℝ) + (st.s : ℝ) := by
    have hsm : st.s ≤ st.m := stab_s_le_m st
    have : (st.m - x - z) + st.s = st.m := by omega
    exact_mod_cast this.symm
  have hs_le_nk : (st.s : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
    have : st.s + k ≤ n := by omega
    have hcast : (st.s : ℝ) + (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hw2_pos : (0 : ℝ) < ((w - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw2_cast : ((w - 2 : ℕ) : ℝ) = (w : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ w)
  have hw4_cast : ((w - 4 : ℕ) : ℝ) = (w : ℝ) - 4 := Nat.cast_sub (by omega : 4 ≤ w)
  have hincR : 6 * (LG.card : ℝ) - (Hx_col2.card : ℝ) - (Hz_col2.card : ℝ) ≤ (w : ℝ) * (st.s : ℝ) := by
    have h1 : 3 * (LG.card : ℝ) - (Hx_col2.card : ℝ) ≤ (w : ℝ) * (x : ℝ) := by
      have hle : Hx_col2.card ≤ 3 * LG.card := by
        have := Finset.card_le_card (show Hx_col2 ⊆ LG from fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩)
        omega
      have hc : ((3 * LG.card - Hx_col2.card : ℕ) : ℝ) = 3 * (LG.card : ℝ) - (Hx_col2.card : ℝ) := by
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
      rw [← hc]; exact_mod_cast hinc_X
    have h2 : 3 * (LG.card : ℝ) - (Hz_col2.card : ℝ) ≤ (w : ℝ) * (z : ℝ) := by
      have hle : Hz_col2.card ≤ 3 * LG.card := by
        have := Finset.card_le_card (show Hz_col2 ⊆ LG from fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.1⟩)
        omega
      have hc : ((3 * LG.card - Hz_col2.card : ℕ) : ℝ) = 3 * (LG.card : ℝ) - (Hz_col2.card : ℝ) := by
        rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
      rw [← hc]; exact_mod_cast hinc_Z
    have hxzR : (x : ℝ) + (z : ℝ) = (st.s : ℝ) := by exact_mod_cast hxz
    nlinarith
  have herr := err_css_lt hw hT
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_eq : D / (n : ℝ) = E / (n : ℝ) + ((w + 1 : ℕ) : ℝ) / (T : ℝ) := by
    simp only [D]; field_simp [hn_pos.ne']
  have hF_eq : F / (n : ℝ) = 4 * (E / (n : ℝ)) + 2 / (T : ℝ) := by
    simp only [F]; field_simp [hn_pos.ne']
  have hE_eq : E / (n : ℝ) = ((w + 1 : ℕ) : ℝ)⁻¹ ^ T := by
    simp only [E, B]; rw [inv_pow]; field_simp [hn_pos.ne']
  have hpre : (6 + 6 / ((w : ℝ) - 2)) * (k : ℝ) ≤
      ((w : ℝ) - 4) * (st.s : ℝ) + (6 * D + 2 * E + (6 * E + 2 * F) / ((w : ℝ) - 2)) := by
    have hk_leR : (k : ℝ) ≤ ((st.m - x - z : ℕ) : ℝ) := by exact_mod_cast hk_le_k'
    have hw2_pos' : (0 : ℝ) < (w : ℝ) - 2 := hw2_cast ▸ hw2_pos
    have hX' : (Hx_col2.card : ℝ) ≤ (st.s : ℝ) - 3 * ((st.m - x - z : ℕ) : ℝ) / ((w : ℝ) - 2) +
        E + (3 * E + F) / ((w : ℝ) - 2) := by rwa [hw2_cast] at hX_bnd
    have hZ' : (Hz_col2.card : ℝ) ≤ (st.s : ℝ) - 3 * ((st.m - x - z : ℕ) : ℝ) / ((w : ℝ) - 2) +
        E + (3 * E + F) / ((w : ℝ) - 2) := by rwa [hw2_cast] at hZ_bnd
    have hdiv_le : 3 * (k : ℝ) / ((w : ℝ) - 2) ≤ 3 * ((st.m - x - z : ℕ) : ℝ) / ((w : ℝ) - 2) :=
      div_le_div_of_nonneg_right (by linarith) hw2_pos'.le
    have hk_eq_div : (6 + 6 / ((w : ℝ) - 2)) * (k : ℝ) = 6 * (k : ℝ) + 2 * (3 * (k : ℝ) / ((w : ℝ) - 2)) := by
      ring
    rw [hk_eq_div]
    calc 6 * (k : ℝ) + 2 * (3 * (k : ℝ) / ((w : ℝ) - 2))
        ≤ 6 * ((st.m - x - z : ℕ) : ℝ) + 2 * (3 * ((st.m - x - z : ℕ) : ℝ) / ((w : ℝ) - 2)) := by
            linarith
      _ = 6 * (st.m : ℝ) - 6 * (st.s : ℝ) + 2 * (3 * ((st.m - x - z : ℕ) : ℝ) / ((w : ℝ) - 2)) := by
            linarith
      _ ≤ 6 * ((LG.card : ℝ) + D) - 6 * (st.s : ℝ) + 2 * (3 * ((st.m - x - z : ℕ) : ℝ) / ((w : ℝ) - 2)) := by
            linarith
      _ ≤ ((w : ℝ) * (st.s : ℝ) + (Hx_col2.card : ℝ) + (Hz_col2.card : ℝ)) + 6 * D - 6 * (st.s : ℝ) +
            2 * (3 * ((st.m - x - z : ℕ) : ℝ) / ((w : ℝ) - 2)) := by
            linarith
      _ ≤ ((w : ℝ) - 4) * (st.s : ℝ) + (6 * D + 2 * E + (6 * E + 2 * F) / ((w : ℝ) - 2)) := by
            have hadd : (Hx_col2.card : ℝ) + (Hz_col2.card : ℝ) ≤
                2 * (st.s : ℝ) - 2 * (3 * ((st.m - x - z : ℕ) : ℝ) / ((w : ℝ) - 2)) +
                  2 * E + (6 * E + 2 * F) / ((w : ℝ) - 2) := by
              have hdiv2 : (3 * E + F) / ((w : ℝ) - 2) + (3 * E + F) / ((w : ℝ) - 2) =
                  (6 * E + 2 * F) / ((w : ℝ) - 2) := by ring
              linarith
            linarith
  have hcomb : (((w : ℝ) ^ 2 + 2) / ((w : ℝ) - 2)) * (k : ℝ) ≤
      ((w : ℝ) - 4) * (n : ℝ) + (6 * D + 2 * E + (6 * E + 2 * F) / ((w : ℝ) - 2)) := by
    have hw4_ge : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have hw4_nn : (0 : ℝ) ≤ (w : ℝ) - 4 := by linarith
    have hw2_ne : (w : ℝ) - 2 ≠ 0 := by linarith
    have hid : 6 + 6 / ((w : ℝ) - 2) + ((w : ℝ) - 4) = ((w : ℝ) ^ 2 + 2) / ((w : ℝ) - 2) := by
      field_simp [hw2_ne]; ring
    have hmul := mul_le_mul_of_nonneg_left hs_le_nk hw4_nn
    rw [← hid]; linarith
  have hdiv_final : (k : ℝ) / (n : ℝ) ≤
      ((w : ℝ) - 4) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2) +
        (((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2)) *
          (6 * (D / (n : ℝ)) + 2 * (E / (n : ℝ)) + (6 * (E / (n : ℝ)) + 2 * (F / (n : ℝ))) / ((w : ℝ) - 2)) := by
    have hcoeff_pos : (0 : ℝ) < ((w : ℝ) ^ 2 + 2) / ((w : ℝ) - 2) := by
      have : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      exact div_pos (by positivity) (by linarith)
    have h1 : (k : ℝ) / (n : ℝ) ≤ (((w : ℝ) - 4) * (n : ℝ) +
        (6 * D + 2 * E + (6 * E + 2 * F) / ((w : ℝ) - 2))) /
        ((((w : ℝ) ^ 2 + 2) / ((w : ℝ) - 2)) * (n : ℝ)) := by
      rw [div_le_div_iff₀ hn_pos (mul_pos hcoeff_pos hn_pos)]
      have hmul := mul_le_mul_of_nonneg_right hcomb hn_pos.le
      linarith
    have hw2_ne : (w : ℝ) - 2 ≠ 0 := by
      have : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      linarith
    have hw22_ne : (w : ℝ) ^ 2 + 2 ≠ 0 := by positivity
    calc (k : ℝ) / (n : ℝ) ≤ _ := h1
      _ = _ := by
        have h1' : (((w : ℝ) - 4) * (n : ℝ) + (6 * D + 2 * E + (6 * E + 2 * F) / ((w : ℝ) - 2))) /
            ((((w : ℝ) ^ 2 + 2) / ((w : ℝ) - 2)) * (n : ℝ)) =
            ((w : ℝ) - 4) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2) +
              ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2) *
                (6 * (D / (n : ℝ)) + 2 * (E / (n : ℝ)) + (6 * (E / (n : ℝ)) + 2 * (F / (n : ℝ))) / ((w : ℝ) - 2)) := by
          field_simp [hn_pos.ne', hw2_ne, hw22_ne]
        exact h1'
  rw [hw4_cast, hw2_cast]
  have herr' : (((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 2)) *
      (6 * (D / (n : ℝ)) + 2 * (E / (n : ℝ)) + (6 * (E / (n : ℝ)) + 2 * (F / (n : ℝ))) / ((w : ℝ) - 2)) <
      8 / (T : ℝ) := by
    have hE_eq' : E / (n : ℝ) = 1 / (((w + 1) ^ T : ℕ) : ℝ) := by
      simp only [E, B, Nat.cast_pow]; field_simp [hn_pos.ne']
    rw [hD_eq, hF_eq, hE_eq']
    exact herr
  linarith

private theorem pauliCost_sum_le {m : ℕ} {ι : Type*} (c : Fin m → ℝ)
    (hc : ∀ q, 0 ≤ c q) (f : ι → Pauli m) (S : Finset ι) :
    pauliCost c (∑ i ∈ S, f i) ≤ ∑ i ∈ S, pauliCost c (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pauliCost, pauliSupp]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pauliCost_add_le hc _ _).trans (by linarith)

set_option maxHeartbeats 800000 in
/-- **`thm:stab-superlog`, finite bound with strict inequality.** -/
theorem stab_superlog_finite {n k w T : ℕ} {d : ℝ}
    (hn : 1 ≤ n) (hw : 3 ≤ w) (hT : 1 ≤ T)
    (hcode : ExistsBinaryStabilizerCode n k d w)
    (hd : 8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ d) :
    (k : ℝ) / (n : ℝ) < ((w - 3 : ℕ) : ℝ) / ((w : ℝ) + 2) + 5 / (T : ℝ) := by
  classical
  obtain ⟨r, R, hkr, hli, hcomm, hwt, hdist⟩ := hcode
  let st0 : StabState w d false :=
    { m := n, s := r, R := R, c := fun _ => 1, c_pos := fun _ => one_pos,
      li := hli, comm := hcomm, row_wt := hwt, pure_ok := (fun h => by cases h),
      dist_ok := fun v hv hnot => by
        simpa [pauliCost, pauliWeight] using hdist v hv hnot }
  obtain ⟨st, hm, hs, hdim, hcost, hbad⟩ :=
    lem_quantum_deletion hw hT hn hd st0 rfl (by simp [StabState.totalCost, st0])
  set B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
  set M : ℝ := B ^ 3
  set E : ℝ := (n : ℝ) / B
  set D : ℝ := E + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ)
  set g : ℝ := 8 * B * Real.log (2 * (n : ℝ))
  let LG : Finset (Fin st.m) := Finset.univ.filter fun q => st.IsLightGood M q
  -- Local multiplicity count at each light-good site: select `p_q ∈ {0, 1, 2}` independent
  -- weight-2-syndrome single-site Paulis with `p_q + q_i ≥ 5`
  have hlocal : ∀ q ∈ LG,
      ∃ (P_q : List (ZMod 2 × ZMod 2)),
        P_q.length + (Finset.univ.filter fun a : Fin st.s => (st.R a).1 q ≠ 0 ∨ (st.R a).2 q ≠ 0).card ≥ 5 ∧
        (∀ p ∈ P_q, p ≠ 0 ∧ binWeight (syndrome st.R (singlePauli q p)) = 2) ∧
        LinearIndependent (ZMod 2) (fun i : Fin P_q.length => P_q[i.val]) := by
    intro q hq
    let S_q := Finset.univ.filter fun a : Fin st.s => (st.R a).1 q ≠ 0 ∨ (st.R a).2 q ≠ 0
    let SX := S_q.filter fun a => (st.R a).1 q = 1 ∧ (st.R a).2 q = 0
    let SZ := S_q.filter fun a => (st.R a).1 q = 0 ∧ (st.R a).2 q = 1
    let SY := S_q.filter fun a => (st.R a).1 q = 1 ∧ (st.R a).2 q = 1
    set uX := SX.card
    set uZ := SZ.card
    set uY := SY.card
    have hz01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
      have := a.val_lt
      by_cases h : a.val = 0
      · left; exact (ZMod.natCast_zmod_val a).symm.trans (by simp [h])
      · right; have h1 : a.val = 1 := by omega
        exact (ZMod.natCast_zmod_val a).symm.trans (by simp [h1])
    have hsum : uX + uZ + uY = S_q.card := by
      have hcov : (SX ∪ SZ) ∪ SY = S_q := by
        ext a; simp only [Finset.mem_union, SX, SZ, SY, Finset.mem_filter, S_q, Finset.mem_univ, true_and]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;>
          simp [h1, h2]
      have hd1 : Disjoint SX SZ := Finset.disjoint_left.mpr fun a h1 h2 => by
        exact one_ne_zero ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hd2 : Disjoint (SX ∪ SZ) SY := Finset.disjoint_left.mpr fun a h1 h2 => by
        rcases Finset.mem_union.mp h1 with h1 | h1
        · exact one_ne_zero ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
        · exact one_ne_zero ((Finset.mem_filter.mp h2).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
      rw [← hcov, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hlg := (Finset.mem_filter.mp hq).2.2
    have hwtX : binWeight (syndrome st.R (singlePauli q (1, 0))) = uZ + uY := by
      unfold binWeight
      have hd : Disjoint SZ SY := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h2).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (1, 0)) a ≠ 0) = SZ ∪ SY := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_zero, zero_add, mul_one, Finset.mem_union, SZ, SY, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;>
          simp [h1, h2]
      rw [heq, Finset.card_union_of_disjoint hd]
    have hwtZ : binWeight (syndrome st.R (singlePauli q (0, 1))) = uX + uY := by
      unfold binWeight
      have hd : Disjoint SX SY := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (0, 1)) a ≠ 0) = SX ∪ SY := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_zero, add_zero, mul_one, Finset.mem_union, SX, SY, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;>
          simp [h1, h2]
      rw [heq, Finset.card_union_of_disjoint hd]
    have hwtY : binWeight (syndrome st.R (singlePauli q (1, 1))) = uX + uZ := by
      unfold binWeight
      have hd : Disjoint SX SZ := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (1, 1)) a ≠ 0) = SX ∪ SZ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_one, Finset.mem_union, SX, SZ, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;>
          simp [h1, h2, CharTwo.add_self_eq_zero]
      rw [heq, Finset.card_union_of_disjoint hd]
    have hgeX : 2 ≤ uZ + uY := hwtX ▸ hlg (1, 0) (by decide)
    have hgeZ : 2 ≤ uX + uY := hwtZ ▸ hlg (0, 1) (by decide)
    have hgeY : 2 ≤ uX + uZ := hwtY ▸ hlg (1, 1) (by decide)
    by_cases hq3 : S_q.card = 3
    · have hu : uX = 1 ∧ uZ = 1 ∧ uY = 1 := by omega
      refine ⟨[(1, 0), (0, 1)], show 5 ≤ 2 + S_q.card by omega, ?_, ?_⟩
      · intro p hp; simp at hp
        rcases hp with rfl | rfl
        · exact ⟨by decide, by rw [hwtX]; omega⟩
        · exact ⟨by decide, by rw [hwtZ]; omega⟩
      · rw [Fintype.linearIndependent_iff]; intro c hc
        have h1 := congrArg Prod.fst hc
        have h2 := congrArg Prod.snd hc
        simp [Fin.sum_univ_two] at h1 h2
        intro i; fin_cases i <;> assumption
    · by_cases hq4 : S_q.card = 4
      · have hor : uX = 2 ∨ uZ = 2 ∨ uY = 2 := by omega
        rcases hor with h | h | h
        · refine ⟨[(1, 0)], show 5 ≤ 1 + S_q.card by omega, fun p hp => by
              simp at hp; subst hp; exact ⟨by decide, by rw [hwtX]; omega⟩, ?_⟩
          rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
          have := congrArg Prod.fst hc; simpa using this
        · refine ⟨[(0, 1)], show 5 ≤ 1 + S_q.card by omega, fun p hp => by
              simp at hp; subst hp; exact ⟨by decide, by rw [hwtZ]; omega⟩, ?_⟩
          rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
          have := congrArg Prod.snd hc; simpa using this
        · refine ⟨[(1, 1)], show 5 ≤ 1 + S_q.card by omega, fun p hp => by
              simp at hp; subst hp; exact ⟨by decide, by rw [hwtY]; omega⟩, ?_⟩
          rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
          have := congrArg Prod.fst hc; simpa using this
      · refine ⟨[], show 5 ≤ 0 + S_q.card by omega, by simp, ?_⟩
        rw [Fintype.linearIndependent_iff]; intro _ _ i; exact Fin.elim0 i
  -- Build the selected single-site Pauli list `pairs : Fin l → (Fin st.m × (ZMod 2 × ZMod 2))`
  let pairsSet : Finset (Σ q : Fin st.m, Fin (if hq : q ∈ LG then (hlocal q hq).choose.length else 0)) :=
    Finset.univ
  let l := Fintype.card (Σ q : Fin st.m, Fin (if hq : q ∈ LG then (hlocal q hq).choose.length else 0))
  let eL : Fin l ≃ (Σ q : Fin st.m, Fin (if hq : q ∈ LG then (hlocal q hq).choose.length else 0)) :=
    (Fintype.equivFin _).symm
  have hl_eq : l = ∑ q ∈ LG, if hq : q ∈ LG then (hlocal q hq).choose.length else 0 := by
    rw [show l = Fintype.card _ from rfl, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_subset (Finset.subset_univ LG)]
    intro q _ hq; simp [hq]
  have hl_ge : 5 * LG.card ≤ l + w * st.s := by
    have hrow : ∑ a : Fin st.s, pauliWeight (st.R a) ≤ w * st.s := by
      calc ∑ a : Fin st.s, pauliWeight (st.R a)
          ≤ ∑ _a : Fin st.s, w := Finset.sum_le_sum fun a _ => st.row_wt a
        _ = w * st.s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hswap : ∑ a : Fin st.s, pauliWeight (st.R a) =
        ∑ q : Fin st.m, (Finset.univ.filter fun a : Fin st.s => (st.R a).1 q ≠ 0 ∨ (st.R a).2 q ≠ 0).card := by
      simp only [pauliWeight, pauliSupp, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      simp_rw [Finset.sum_filter]; exact Finset.sum_comm
    rw [hswap] at hrow
    rw [hl_eq]
    calc 5 * LG.card = ∑ _q ∈ LG, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ LG, ((if hq : q ∈ LG then (hlocal q hq).choose.length else 0) +
            (Finset.univ.filter fun a : Fin st.s => (st.R a).1 q ≠ 0 ∨ (st.R a).2 q ≠ 0).card) :=
          Finset.sum_le_sum fun q hq => by simp only [hq, dite_true]; exact (hlocal q hq).choose_spec.1
      _ = (∑ q ∈ LG, if hq : q ∈ LG then (hlocal q hq).choose.length else 0) +
            ∑ q ∈ LG, (Finset.univ.filter fun a : Fin st.s => (st.R a).1 q ≠ 0 ∨ (st.R a).2 q ≠ 0).card :=
          Finset.sum_add_distrib
      _ ≤ (∑ q ∈ LG, if hq : q ∈ LG then (hlocal q hq).choose.length else 0) + w * st.s :=
          Nat.add_le_add_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ LG)
            fun _ _ _ => Nat.zero_le _).trans hrow) _
  have hl_le : (l : ℝ) ≤ 2 * (st.s : ℝ) + E := by
    let ε : Fin l → Pauli st.m := fun idx =>
      let ⟨q, i⟩ := eL idx
      if hq : q ∈ LG then
        singlePauli q ((hlocal q hq).choose[i.val]'(by simpa [hq] using i.isLt))
      else 0
    let H : Matrix (Fin st.s) (Fin l) (ZMod 2) := syndromeMatrix st.R ε
    let S : Submodule (ZMod 2) (Pauli st.m) := Submodule.span (ZMod 2) (Set.range st.R)
    have hli_ε : LinearIndependent (ZMod 2) ε := by
      rw [Fintype.linearIndependent_iff]
      intro c hc idx
      obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
      have hq : q ∈ LG := by by_contra hnot; have := i.isLt; simp [hnot] at this
      have hpt : ∑ j : Fin (hlocal q hq).choose.length,
          c (eL.symm ⟨q, ⟨j.val, by simpa [hq] using j.isLt⟩⟩) • (hlocal q hq).choose[j.val] = 0 := by
        have h1 := congrArg Prod.fst hc
        have h2 := congrArg Prod.snd hc
        have hq1 := congrFun h1 q
        have hq2 := congrFun h2 q
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Prod.fst_zero, Pi.zero_apply] at hq1 ⊢
          have hsum_eq : ∑ j : Fin (hlocal q hq).choose.length,
              c (eL.symm ⟨q, ⟨j.val, by simpa [hq] using j.isLt⟩⟩) * (hlocal q hq).choose[j.val].1 =
              ∑ idx : Fin l, c idx * (ε idx).1 q := by
            symm; rw [← eL.symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single q]
            · symm; refine Finset.sum_bij (fun j _ => ⟨j.val, by simpa [hq] using j.isLt⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.val, by simpa [hq] using j.isLt⟩, Finset.mem_univ _, rfl⟩)
                (fun j _ => by
                  have hε : ε (eL.symm ⟨q, ⟨j.val, by simpa [hq] using j.isLt⟩⟩) =
                      singlePauli q (hlocal q hq).choose[j.val] := by
                    dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_left hq
                  rw [hε]; simp [singlePauli])
            · intro q' _ hne
              apply Finset.sum_eq_zero; intro j _
              by_cases hq' : q' ∈ LG
              · have hε : ε (eL.symm ⟨q', j⟩) = singlePauli q' ((hlocal q' hq').choose[j.val]'(by simpa [hq'] using j.isLt)) := by
                  dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_left hq'
                rw [hε]; simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hne)]
              · have hε : ε (eL.symm ⟨q', j⟩) = 0 := by
                  dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_right hq'
                rw [hε]; simp
            · intro h; exact absurd (Finset.mem_univ _) h
          exact hsum_eq.trans hq1
        · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Prod.snd_zero, Pi.zero_apply] at hq2 ⊢
          have hsum_eq : ∑ j : Fin (hlocal q hq).choose.length,
              c (eL.symm ⟨q, ⟨j.val, by simpa [hq] using j.isLt⟩⟩) * (hlocal q hq).choose[j.val].2 =
              ∑ idx : Fin l, c idx * (ε idx).2 q := by
            symm; rw [← eL.symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single q]
            · symm; refine Finset.sum_bij (fun j _ => ⟨j.val, by simpa [hq] using j.isLt⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.val, by simpa [hq] using j.isLt⟩, Finset.mem_univ _, rfl⟩)
                (fun j _ => by
                  have hε : ε (eL.symm ⟨q, ⟨j.val, by simpa [hq] using j.isLt⟩⟩) =
                      singlePauli q (hlocal q hq).choose[j.val] := by
                    dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_left hq
                  rw [hε]; simp [singlePauli])
            · intro q' _ hne
              apply Finset.sum_eq_zero; intro j _
              by_cases hq' : q' ∈ LG
              · have hε : ε (eL.symm ⟨q', j⟩) = singlePauli q' ((hlocal q' hq').choose[j.val]'(by simpa [hq'] using j.isLt)) := by
                  dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_left hq'
                rw [hε]; simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hne)]
              · have hε : ε (eL.symm ⟨q', j⟩) = 0 := by
                  dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_right hq'
                rw [hε]; simp
            · intro h; exact absurd (Finset.mem_univ _) h
          exact hsum_eq.trans hq2
      have h0 := Fintype.linearIndependent_iff.mp (hlocal q hq).choose_spec.2.2 _ hpt
        ⟨i.val, by simpa [hq] using i.isLt⟩
      have hidx : eL.symm ⟨q, i⟩ = idx := eL.symm_apply_eq.mpr he.symm
      simpa [hidx] using h0
    have hcol : ∀ idx : Fin l, binWeight (fun a => H a idx) = 2 := by
      intro idx
      obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
      have hq : q ∈ LG := by by_contra hnot; have := i.isLt; simp [hnot] at this
      have hp_mem : (hlocal q hq).choose[i.val]'(by simpa [hq] using i.isLt) ∈ (hlocal q hq).choose :=
        List.getElem_mem _
      have hw2 := ((hlocal q hq).choose_spec.2.1 _ hp_mem).2
      have hε_eq : ε idx = singlePauli q ((hlocal q hq).choose[i.val]'(by simpa [hq] using i.isLt)) := by
        dsimp only [ε]; rw [he]; dsimp only; exact dite_eq_left hq
      have hf_eq : (fun a => H a idx) = syndrome st.R (singlePauli q ((hlocal q hq).choose[i.val]'(by simpa [hq] using i.isLt))) :=
        funext fun a => by dsimp only [H, syndromeMatrix, syndrome]; rw [hε_eq]
      rw [hf_eq]; exact hw2
    have hB_ge4 : 4 ≤ B := by
      calc (4 : ℝ) = ((4 : ℕ) : ℝ) ^ 1 := by norm_num
        _ ≤ ((w + 1 : ℕ) : ℝ) ^ T := by
            have : (4 : ℕ) ^ 1 ≤ (w + 1) ^ T :=
              (Nat.pow_le_pow_left (by omega : 4 ≤ w + 1) 1).trans
                (Nat.pow_le_pow_right (by omega : 1 ≤ w + 1) hT)
            exact_mod_cast this
    have hM_pos : 0 < M := pow_pos (by linarith : 0 < B) 3
    have hgM_le : g * M ≤ d := by
      have hB4 : ((w + 1 : ℕ) : ℝ) ^ (4 * T) = B ^ 4 := by
        rw [show B = ((w + 1 : ℕ) : ℝ) ^ T from rfl, ← pow_mul, mul_comm]
      rw [hB4] at hd
      simpa [g, M, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hd
    have hS_ker : ∀ c : Fin l → ZMod 2, (∑ idx : Fin l, c idx • ε idx) ∈ S → H *ᵥ c = 0 := by
      intro c hc
      have hmem_span : ∀ v ∈ S, ∀ a : Fin st.s, symp (st.R a) v = 0 := by
        intro v hv a
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨b, rfl⟩; exact st.comm a b
        · simp [symp]
        · intro u₁ u₂ _ _ h1 h2; rw [symp_add_right, h1, h2, add_zero]
        · intro α u _ hu; rw [symp_smul_right, hu, mul_zero]
      funext a
      have h0 := hmem_span _ hc a
      rw [symp_sum_right] at h0
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, H, syndromeMatrix]
      rw [← h0]
      exact Finset.sum_congr rfl fun idx _ => by rw [symp_smul_right, mul_comm]
    have hshort : ∀ C : Finset (Fin l), C.Nonempty → C.card < Nat.floor g →
        (∀ a : Fin st.s, ∑ idx ∈ C, H a idx = 0) → (∑ idx ∈ C, ε idx) ∈ S := by
      intro C _ hClt hCcyc
      have hv_syn : syndrome st.R (∑ idx ∈ C, ε idx) = 0 := funext fun a => by
        rw [syndrome, symp_sum_right]; exact hCcyc a
      have hlog_pos : (0 : ℝ) < Real.log (2 * (n : ℝ)) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * n))
      have hv_cost : pauliCost st.c (∑ idx ∈ C, ε idx) < d :=
        calc pauliCost st.c (∑ idx ∈ C, ε idx)
            ≤ ∑ idx ∈ C, pauliCost st.c (ε idx) :=
                pauliCost_sum_le st.c (fun q => (st.c_pos q).le) ε C
          _ ≤ ∑ _idx ∈ C, M := Finset.sum_le_sum fun idx _ => by
                obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
                have hq : q ∈ LG := by by_contra hnot; have := i.isLt; simp [hnot] at this
                have hp_ne : (hlocal q hq).choose[i.val]'(by simpa [hq] using i.isLt) ≠ 0 :=
                  ((hlocal q hq).choose_spec.2.1 _ (List.getElem_mem _)).1
                have hε_eq : ε idx = singlePauli q ((hlocal q hq).choose[i.val]'(by simpa [hq] using i.isLt)) := by
                  dsimp only [ε]; rw [he]; dsimp only; exact dite_eq_left hq
                rw [hε_eq, pauliCost, pauliSupp_single_of_ne q hp_ne, Finset.sum_singleton]
                exact (Finset.mem_filter.mp hq).2.1
          _ = (C.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < (Nat.floor g : ℝ) * M := mul_lt_mul_of_pos_right (by exact_mod_cast hClt) hM_pos
          _ ≤ g * M := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hM_pos.le
          _ ≤ d := hgM_le
      by_contra hnot
      exact (not_le_of_gt hv_cost) (st.dist_ok _ hv_syn hnot)
    have hsn : st.s ≤ n := (stab_s_le_m st).trans hm
    have hgm := lem_graph_moore hn (Or.inl hsn) H hcol S ε hli_ε hS_ker hB_ge4 (le_refl g) hshort
    have hrk_le : H.rank ≤ st.s := by
      rw [Matrix.rank]
      exact (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin])
    have ht_le : Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) ≤ st.s := by
      calc Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε))
          ≤ Module.finrank (ZMod 2) S := Submodule.finrank_mono inf_le_left
        _ ≤ st.s := by
            have := finrank_span_le_card (R := ZMod 2) (Set.range st.R)
            calc Module.finrank (ZMod 2) S
                ≤ (Set.range st.R).toFinset.card := this
              _ = (Finset.univ.image st.R).card := by congr 1; ext v; simp
              _ ≤ Finset.univ.card := Finset.card_image_le
              _ = st.s := by simp
    have hcast_sub : ((l - H.rank - Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) : ℕ) : ℝ) =
        (l : ℝ) - (H.rank : ℝ) - (Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) : ℝ) := by
      have h1 : H.rank + Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) ≤ l := hgm.1
      rw [Nat.cast_sub (by omega : Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) ≤ l - H.rank),
        Nat.cast_sub (by omega : H.rank ≤ l)]
    have hgm2 : ((l - H.rank - Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) : ℕ) : ℝ) < E := hgm.2
    rw [hcast_sub] at hgm2
    have hrkR : (H.rank : ℝ) ≤ (st.s : ℝ) := by exact_mod_cast hrk_le
    have htR : (Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) : ℝ) ≤ (st.s : ℝ) := by
      exact_mod_cast ht_le
    linarith
  -- Combine `5 * (k + s) ≤ (w + 2) * s + 5 * D + E` and `err_stab_lt`
  have hLG_ge : (st.m : ℝ) - D ≤ (LG.card : ℝ) := by
    have : LG.card + (Finset.univ.filter fun q => ¬ st.IsLightGood M q).card = st.m := by
      simpa [LG] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun q : Fin st.m => st.IsLightGood M q)
    have hcast : (LG.card : ℝ) + ((Finset.univ.filter fun q => ¬ st.IsLightGood M q).card : ℝ) = (st.m : ℝ) := by
      exact_mod_cast this
    linarith
  have hst0_m : st0.m = n := rfl
  have hst0_s : st0.s = r := rfl
  have hm_eq : (st.m : ℝ) = (k : ℝ) + (st.s : ℝ) := by
    have : st.m = k + st.s := by omega
    exact_mod_cast this
  have hs_le : (st.s : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
    have : st.s + k ≤ n := by omega
    have hcast : (st.s : ℝ) + (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have h5k : ((w : ℝ) + 2) * (k : ℝ) ≤ ((w : ℝ) - 3) * (n : ℝ) + (5 * D + E) := by
    have hl_geR : 5 * (LG.card : ℝ) ≤ (l : ℝ) + (w : ℝ) * (st.s : ℝ) := by exact_mod_cast hl_ge
    have hw3_nn : (0 : ℝ) ≤ (w : ℝ) - 3 := by
      have : (3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
      linarith
    have hmul := mul_le_mul_of_nonneg_left hs_le hw3_nn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr := err_stab_lt hw hT
  have hw2_pos : (0 : ℝ) < (w : ℝ) + 2 := by positivity
  have hw3_cast : ((w - 3 : ℕ) : ℝ) = (w : ℝ) - 3 := Nat.cast_sub (by omega : 3 ≤ w)
  have hE_eq : E / (n : ℝ) = ((w + 1 : ℕ) : ℝ) ^ (-(T : ℤ)) := by
    simp only [E, B]; rw [zpow_neg, zpow_natCast]; field_simp [hn_pos.ne']
  have hD_eq : D / (n : ℝ) = E / (n : ℝ) + ((w + 1 : ℕ) : ℝ) / (T : ℝ) := by
    simp only [D]; field_simp [hn_pos.ne']
  have hdiv : (k : ℝ) / (n : ℝ) ≤ ((w : ℝ) - 3) / ((w : ℝ) + 2) +
      (5 * (D / (n : ℝ)) + E / (n : ℝ)) / ((w : ℝ) + 2) := by
    rw [div_le_iff₀ hn_pos]
    have : (((w : ℝ) - 3) / ((w : ℝ) + 2) + (5 * (D / (n : ℝ)) + E / (n : ℝ)) / ((w : ℝ) + 2)) * (n : ℝ) =
        (((w : ℝ) - 3) * (n : ℝ) + (5 * D + E)) / ((w : ℝ) + 2) := by
      field_simp [hw2_pos.ne', hn_pos.ne']
    rw [this, le_div_iff₀ hw2_pos]
    linarith
  rw [hw3_cast]
  have herr' : (5 * (D / (n : ℝ)) + E / (n : ℝ)) / ((w : ℝ) + 2) < 5 / (T : ℝ) := by
    simpa [hD_eq, hE_eq] using herr
  linarith

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses
