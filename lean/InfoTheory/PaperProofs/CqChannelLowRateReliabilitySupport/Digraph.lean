import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.Basic

/-!
# Lemma 1: the Hilbert–Schmidt digraph inequality

For a sub-POVM `{Λ_i}_{i ∈ V}`, states `σ_i = ∑_ω μ_ω P_i(ω)` given as nonnegative combinations of
orthogonal projections, conditional errors `Tr((I - Λ_i) σ_i) ≤ ε`, and a simple loopless digraph
on `V` given by out-neighbourhoods `N i ⊆ V \ {i}`,

  `A ≤ √(|V| ε A) + √(|V| ε (A + J))`,

with `A = ∑_{(i,j)} ∑_ω μ_ω Tr(P_i P_j)` and `J = ∑_i ∑_{j ≠ k ∈ N i} ∑_ω μ_ω |Tr(P_i P_j P_k)|`.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Hilbert–Schmidt Cauchy–Schwarz: `|Tr(A* B)| ≤ √Tr(A* A) √Tr(B* B)`. -/
lemma norm_trace_conjTranspose_mul_le (A B : Matrix κ κ ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ √((Aᴴ * A).trace.re) * √((Bᴴ * B).trace.re) := by
  have hsq : ∀ C : Matrix κ κ ℂ, (Cᴴ * C).trace.re = ∑ p : κ × κ, ‖C p.2 p.1‖ ^ 2 := by
    intro C
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [RCLike.star_def, RCLike.conj_mul]
    norm_cast
  have htr : (Aᴴ * B).trace = ∑ p : κ × κ, star (A p.2 p.1) * B p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hsq A, hsq B, htr]
  calc ‖∑ p : κ × κ, star (A p.2 p.1) * B p.2 p.1‖
      ≤ ∑ p : κ × κ, ‖A p.2 p.1‖ * ‖B p.2 p.1‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- A Hermitian idempotent is positive semidefinite. -/
lemma posSemidef_of_proj {P : Matrix κ κ ℂ} (hH : Pᴴ = P) (hP : P * P = P) : P.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hH, hP] at this

/-- `0 ≤ L ≤ I` implies `Tr(L² Q) ≤ Tr(L Q)` for `Q ≥ 0`. -/
lemma re_trace_sq_mul_le {L Q : Matrix κ κ ℂ} (hL0 : L.PosSemidef) (hL1 : (1 - L).PosSemidef)
    (hQ : Q.PosSemidef) : (L * L * Q).trace.re ≤ (L * Q).trace.re := by
  set s := CFC.sqrt L with hsdef
  have hs : s * s = L := CFC.sqrt_mul_sqrt_self L (Matrix.nonneg_iff_posSemidef.mpr hL0)
  have hsH : sᴴ = s := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian.eq
  have hdiff : L - L * L = sᴴ * (1 - L) * s := by
    calc L - L * L = s * s - s * s * (s * s) := by rw [hs]
      _ = s * (1 - s * s) * s := by noncomm_ring
      _ = sᴴ * (1 - L) * s := by rw [hs, hsH]
  have hpsd : (L - L * L).PosSemidef := by rw [hdiff]; exact hL1.conjTranspose_mul_mul_same s
  have := trace_mul_re_nonneg hpsd hQ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at this
  linarith

/-- Double Cauchy–Schwarz over `V × Ω`. -/
lemma double_sqrt_cs {ι Ω : Type*} [Fintype Ω] (V : Finset ι) (x y : ι → Ω → ℝ)
    (hx : ∀ i ω, 0 ≤ x i ω) (hy : ∀ i ω, 0 ≤ y i ω) :
    ∑ i ∈ V, ∑ ω, √(x i ω) * √(y i ω) ≤
      √(∑ i ∈ V, ∑ ω, x i ω) * √(∑ i ∈ V, ∑ ω, y i ω) := by
  calc ∑ i ∈ V, ∑ ω, √(x i ω) * √(y i ω)
      ≤ ∑ i ∈ V, √(∑ ω, x i ω) * √(∑ ω, y i ω) :=
        Finset.sum_le_sum fun i _ => Real.sum_sqrt_mul_sqrt_le _ (hx i) (hy i)
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun i => Finset.sum_nonneg fun ω _ => hx i ω)
        (fun i => Finset.sum_nonneg fun ω _ => hy i ω)

/-- The pointwise inequality behind Lemma 1, for one tail projection `P` and out-neighbour
projections `Q j` (`j ∈ N`), with `S = ∑_{j ∈ N} Q j`. -/
lemma point_bound {ι : Type*} [DecidableEq ι] (P L : Matrix κ κ ℂ) (Q : ι → Matrix κ κ ℂ)
    (N : Finset ι) (hPH : Pᴴ = P) (hPP : P * P = P) (hQH : ∀ j, (Q j)ᴴ = Q j)
    (hQQ : ∀ j, Q j * Q j = Q j) (hL0 : L.PosSemidef) (hL1 : (1 - L).PosSemidef) :
    (P * ∑ j ∈ N, Q j).trace.re ≤
      √((P * ∑ j ∈ N, Q j).trace.re) * √((L * ∑ j ∈ N, Q j).trace.re) +
      √(((1 - L) * P).trace.re) *
        √((P * ∑ j ∈ N, Q j).trace.re +
          ∑ j ∈ N, ∑ k ∈ N.erase j, ‖(P * Q j * Q k).trace‖) := by
  set S := ∑ j ∈ N, Q j with hSdef
  have hSH : Sᴴ = S := by
    rw [hSdef, Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl (fun j _ => hQH j)
  have hQpsd : ∀ j, (Q j).PosSemidef := fun j => posSemidef_of_proj (hQH j) (hQQ j)
  have hPpsd : P.PosSemidef := posSemidef_of_proj hPH hPP
  have hLH : Lᴴ = L := hL0.isHermitian.eq
  have hML0 : (1 - L).PosSemidef := hL1
  have hML1 : (1 - (1 - L)).PosSemidef := by simpa using hL0
  have hMLH : (1 - L)ᴴ = 1 - L := hL1.isHermitian.eq
  -- split `Tr(P S) = Tr(P L S) + Tr(P (1-L) S)`
  have hsplit : (P * S).trace = (P * L * S).trace + (P * (1 - L) * S).trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  -- first term
  have h1 : ‖(P * L * S).trace‖ ≤ √((P * S).trace.re) * √((L * S).trace.re) := by
    have hexp : (P * L * S).trace = ∑ j ∈ N, ((P * Q j)ᴴ * (L * Q j)).trace := by
      rw [hSdef, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_mul, hQH, hPH]
      calc (P * L * Q j).trace = (P * L * Q j * Q j).trace := by
            rw [Matrix.mul_assoc (P * L) (Q j) (Q j), hQQ]
        _ = (Q j * (P * L * Q j)).trace := Matrix.trace_mul_comm _ _
        _ = (Q j * P * (L * Q j)).trace := by simp only [Matrix.mul_assoc]
    have ha : ∀ j, ((P * Q j)ᴴ * (P * Q j)).trace.re = (P * Q j).trace.re := by
      intro j
      rw [Matrix.conjTranspose_mul, hQH, hPH]
      congr 1
      calc (Q j * P * (P * Q j)).trace = (Q j * (P * P * Q j)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Q j * (P * Q j)).trace := by rw [hPP]
        _ = (P * Q j * Q j).trace := Matrix.trace_mul_comm _ _
        _ = (P * Q j).trace := by rw [Matrix.mul_assoc, hQQ]
    have hb : ∀ j, ((L * Q j)ᴴ * (L * Q j)).trace.re ≤ (L * Q j).trace.re := by
      intro j
      rw [Matrix.conjTranspose_mul, hQH, hLH]
      have : (Q j * L * (L * Q j)).trace = (L * L * Q j).trace := by
        calc (Q j * L * (L * Q j)).trace = (Q j * (L * L * Q j)).trace := by
              simp only [Matrix.mul_assoc]
          _ = (L * L * Q j * Q j).trace := Matrix.trace_mul_comm _ _
          _ = (L * L * Q j).trace := by rw [Matrix.mul_assoc (L * L), hQQ]
      rw [this]; exact re_trace_sq_mul_le hL0 hL1 (hQpsd j)
    rw [hexp]
    calc ‖∑ j ∈ N, ((P * Q j)ᴴ * (L * Q j)).trace‖
        ≤ ∑ j ∈ N, ‖((P * Q j)ᴴ * (L * Q j)).trace‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ N, √((P * Q j).trace.re) * √((L * Q j).trace.re) := by
        refine Finset.sum_le_sum fun j _ => (norm_trace_conjTranspose_mul_le _ _).trans ?_
        rw [ha j]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb j)) (Real.sqrt_nonneg _)
      _ ≤ √(∑ j ∈ N, (P * Q j).trace.re) * √(∑ j ∈ N, (L * Q j).trace.re) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun j => trace_mul_re_nonneg hPpsd (hQpsd j))
          (fun j => trace_mul_re_nonneg hL0 (hQpsd j))
      _ = √((P * S).trace.re) * √((L * S).trace.re) := by
        rw [hSdef, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_sum,
          Matrix.trace_sum, Complex.re_sum]
  -- second term
  have h2 : ‖(P * (1 - L) * S).trace‖ ≤ √(((1 - L) * P).trace.re) *
      √((P * S).trace.re + ∑ j ∈ N, ∑ k ∈ N.erase j, ‖(P * Q j * Q k).trace‖) := by
    have hexp : (P * (1 - L) * S).trace = (((1 - L) * P)ᴴ * (S * P)).trace := by
      rw [Matrix.conjTranspose_mul, hPH, hMLH]
      calc (P * (1 - L) * S).trace = (P * P * (1 - L) * S).trace := by rw [hPP]
        _ = (P * (P * (1 - L) * S)).trace := by simp only [Matrix.mul_assoc]
        _ = (P * (1 - L) * S * P).trace := Matrix.trace_mul_comm _ _
        _ = (P * (1 - L) * (S * P)).trace := by simp only [Matrix.mul_assoc]
    have hc : (((1 - L) * P)ᴴ * ((1 - L) * P)).trace.re ≤ ((1 - L) * P).trace.re := by
      rw [Matrix.conjTranspose_mul, hPH, hMLH]
      have : (P * (1 - L) * ((1 - L) * P)).trace = ((1 - L) * (1 - L) * P).trace := by
        calc (P * (1 - L) * ((1 - L) * P)).trace = (P * ((1 - L) * (1 - L) * P)).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((1 - L) * (1 - L) * P * P).trace := Matrix.trace_mul_comm _ _
          _ = ((1 - L) * (1 - L) * P).trace := by rw [Matrix.mul_assoc ((1 - L) * (1 - L)), hPP]
      rw [this]; exact re_trace_sq_mul_le hML0 hML1 hPpsd
    have he : ((S * P)ᴴ * (S * P)).trace.re ≤
        (P * S).trace.re + ∑ j ∈ N, ∑ k ∈ N.erase j, ‖(P * Q j * Q k).trace‖ := by
      rw [Matrix.conjTranspose_mul, hPH, hSH]
      have hPSS : (P * S * (S * P)).trace = (P * S * S).trace := by
        calc (P * S * (S * P)).trace = (P * S * S * P).trace := by
              simp only [Matrix.mul_assoc]
          _ = (P * (P * S * S)).trace := Matrix.trace_mul_comm _ _
          _ = (P * P * S * S).trace := by simp only [Matrix.mul_assoc]
          _ = (P * S * S).trace := by rw [hPP]
      rw [hPSS]
      have hexp2 : (P * S * S).trace = ∑ j ∈ N, ∑ k ∈ N, (P * Q j * Q k).trace := by
        have hk : ∀ k, ((P * ∑ j ∈ N, Q j) * Q k).trace = ∑ j ∈ N, (P * Q j * Q k).trace :=
          fun k => by rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
        rw [hSdef, Matrix.mul_sum, Matrix.trace_sum]
        simp_rw [hk]
        exact Finset.sum_comm
      rw [hexp2, Complex.re_sum, hSdef, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Complex.re_sum, ← Finset.add_sum_erase _ _ hj, Matrix.mul_assoc P, hQQ]
      refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
      exact (Complex.re_le_norm _).trans (le_of_eq rfl)
    rw [hexp]
    refine (norm_trace_conjTranspose_mul_le _ _).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt hc) (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  calc (P * S).trace.re = (P * L * S).trace.re + (P * (1 - L) * S).trace.re := by
        rw [hsplit, Complex.add_re]
    _ ≤ ‖(P * L * S).trace‖ + ‖(P * (1 - L) * S).trace‖ :=
        add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)
    _ ≤ _ := add_le_add h1 h2

/-- Weighted pair overlap `A_{ij} = ∑_ω μ_ω Tr(P_i(ω) P_j(ω))`. -/
noncomputable def pairW {ι Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (P : ι → Ω → Matrix κ κ ℂ)
    (i j : ι) : ℝ :=
  ∑ ω, μ ω * (P i ω * P j ω).trace.re

/-- Weighted absolute triple overlap `J_{ijk} = ∑_ω μ_ω |Tr(P_i(ω) P_j(ω) P_k(ω))|`. -/
noncomputable def tripW {ι Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (P : ι → Ω → Matrix κ κ ℂ)
    (i j k : ι) : ℝ :=
  ∑ ω, μ ω * ‖(P i ω * P j ω * P k ω).trace‖

/-- Total pair overlap `A = ∑_{i ∈ V} ∑_{j ∈ N i} A_{ij}` of a digraph. -/
noncomputable def pairTot {ι Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (P : ι → Ω → Matrix κ κ ℂ)
    (V : Finset ι) (N : ι → Finset ι) : ℝ :=
  ∑ i ∈ V, ∑ j ∈ N i, pairW μ P i j

/-- Total triple overlap `J = ∑_{i ∈ V} ∑_{j ≠ k ∈ N i} J_{ijk}` of a digraph. -/
noncomputable def tripTot {ι Ω : Type*} [Fintype Ω] [DecidableEq ι] (μ : Ω → ℝ)
    (P : ι → Ω → Matrix κ κ ℂ) (V : Finset ι) (N : ι → Finset ι) : ℝ :=
  ∑ i ∈ V, ∑ j ∈ N i, ∑ k ∈ (N i).erase j, tripW μ P i j k

/-- **Lemma 1 (Hilbert–Schmidt digraph inequality)**, for finite weighted families of
projections. -/
theorem digraph_ineq {ι Ω : Type*} [Fintype Ω] [DecidableEq ι]
    (V : Finset ι) (Λ : ι → Matrix κ κ ℂ) (hΛ : ∀ i ∈ V, (Λ i).PosSemidef)
    (hsub : (1 - ∑ i ∈ V, Λ i).PosSemidef)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (P : ι → Ω → Matrix κ κ ℂ)
    (hPH : ∀ i ω, (P i ω)ᴴ = P i ω) (hPP : ∀ i ω, P i ω * P i ω = P i ω)
    (σ : ι → Matrix κ κ ℂ) (hσ : ∀ i, σ i = ∑ ω, (μ ω : ℂ) • P i ω)
    (ε : ℝ) (hε : ∀ i ∈ V, ((1 - Λ i) * σ i).trace.re ≤ ε)
    (N : ι → Finset ι) (hN : ∀ i ∈ V, N i ⊆ V ∧ i ∉ N i) :
    pairTot μ P V N ≤ √(V.card * ε * pairTot μ P V N) +
      √(V.card * ε * (pairTot μ P V N + tripTot μ P V N)) := by
  -- basic positivity facts
  have hPpsd : ∀ i ω, (P i ω).PosSemidef := fun i ω => posSemidef_of_proj (hPH i ω) (hPP i ω)
  have hσpsd : ∀ i, (σ i).PosSemidef := by
    intro i; rw [hσ i]
    refine Matrix.posSemidef_sum _ fun ω _ => ?_
    have : ((μ ω : ℂ) • P i ω) = (μ ω : ℝ) • P i ω := by ext a b; simp
    rw [this]; exact (hPpsd i ω).smul (hμ ω)
  have hΛle : ∀ i ∈ V, (1 - Λ i).PosSemidef := by
    intro i hi
    have hrest : (∑ j ∈ V.erase i, Λ j).PosSemidef :=
      Matrix.posSemidef_sum _ fun j hj => hΛ j (Finset.mem_of_mem_erase hj)
    have heq : 1 - Λ i = (1 - ∑ j ∈ V, Λ j) + ∑ j ∈ V.erase i, Λ j := by
      rw [← Finset.add_sum_erase _ _ hi]; abel
    rw [heq]; exact hsub.add hrest
  -- per-(i, ω) quantities
  set S : ι → Ω → Matrix κ κ ℂ := fun i ω => ∑ j ∈ N i, P j ω with hS
  let a : ι → Ω → ℝ := fun i ω => μ ω * (P i ω * S i ω).trace.re
  let b : ι → Ω → ℝ := fun i ω => μ ω * (Λ i * S i ω).trace.re
  let c : ι → Ω → ℝ := fun i ω => μ ω * ((1 - Λ i) * P i ω).trace.re
  let e : ι → Ω → ℝ := fun i ω => μ ω * ((P i ω * S i ω).trace.re +
      ∑ j ∈ N i, ∑ k ∈ (N i).erase j, ‖(P i ω * P j ω * P k ω).trace‖)
  have hSpsd : ∀ i ω, (S i ω).PosSemidef := fun i ω =>
    Matrix.posSemidef_sum _ fun j _ => hPpsd j ω
  have ha0 : ∀ i ω, 0 ≤ (P i ω * S i ω).trace.re := fun i ω =>
    trace_mul_re_nonneg (hPpsd i ω) (hSpsd i ω)
  -- pointwise bound (only needed on `V`; outside `V` we use the trivial bound by `0`)
  have hpt : ∀ i ∈ V, ∀ ω, a i ω ≤ √(a i ω) * √(b i ω) + √(c i ω) * √(e i ω) := by
    intro i hi ω
    have hp := point_bound (P i ω) (Λ i) (fun j => P j ω) (N i) (hPH i ω) (hPP i ω)
      (fun j => hPH j ω) (fun j => hPP j ω) (hΛ i hi) (by simpa using hΛle i hi)
    have hm := mul_le_mul_of_nonneg_left hp (hμ ω)
    simp only [a, b, c, e]
    rw [Real.sqrt_mul (hμ ω), Real.sqrt_mul (hμ ω), Real.sqrt_mul (hμ ω), Real.sqrt_mul (hμ ω)]
    have hμs : √(μ ω) * √(μ ω) = μ ω := Real.mul_self_sqrt (hμ ω)
    rw [← hμs] at hm
    calc μ ω * (P i ω * S i ω).trace.re
        = √(μ ω) * √(μ ω) * (P i ω * S i ω).trace.re := by rw [hμs]
      _ ≤ √(μ ω) * √(μ ω) * (√((P i ω * S i ω).trace.re) * √((Λ i * S i ω).trace.re) +
          √(((1 - Λ i) * P i ω).trace.re) * √((P i ω * S i ω).trace.re +
            ∑ j ∈ N i, ∑ k ∈ (N i).erase j, ‖(P i ω * P j ω * P k ω).trace‖)) := hm
      _ = _ := by ring
  -- nonnegativity of the four families
  have hbnn : ∀ i ∈ V, ∀ ω, 0 ≤ b i ω := fun i hi ω =>
    mul_nonneg (hμ ω) (trace_mul_re_nonneg (hΛ i hi) (hSpsd i ω))
  have hcnn : ∀ i ∈ V, ∀ ω, 0 ≤ c i ω := fun i hi ω =>
    mul_nonneg (hμ ω) (trace_mul_re_nonneg (hΛle i hi) (hPpsd i ω))
  -- restrict the families to `V` to apply Cauchy–Schwarz
  let b' : ι → Ω → ℝ := fun i ω => if i ∈ V then b i ω else 0
  let c' : ι → Ω → ℝ := fun i ω => if i ∈ V then c i ω else 0
  have hann : ∀ i ω, 0 ≤ a i ω := fun i ω => mul_nonneg (hμ ω) (ha0 i ω)
  have henn : ∀ i ω, 0 ≤ e i ω := fun i ω => mul_nonneg (hμ ω)
    (add_nonneg (ha0 i ω) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      norm_nonneg _))
  have hb'nn : ∀ i ω, 0 ≤ b' i ω := by
    intro i ω; simp only [b']; split_ifs with h
    · exact hbnn i h ω
    · exact le_rfl
  have hc'nn : ∀ i ω, 0 ≤ c' i ω := by
    intro i ω; simp only [c']; split_ifs with h
    · exact hcnn i h ω
    · exact le_rfl
  have hsumA : ∑ i ∈ V, ∑ ω, a i ω = pairTot μ P V N := by
    unfold pairTot pairW
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [a, hS, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  have hsumE : ∑ i ∈ V, ∑ ω, e i ω = pairTot μ P V N + tripTot μ P V N := by
    rw [← hsumA]
    unfold tripTot tripW
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e, a, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  have hsumB : ∑ i ∈ V, ∑ ω, b' i ω ≤ V.card * ε := by
    have hrw : ∑ i ∈ V, ∑ ω, b' i ω = ∑ i ∈ V, ∑ j ∈ N i, (Λ i * σ j).trace.re := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [b', if_pos hi, b, hS]
      have : ∀ j, (Λ i * σ j).trace.re = ∑ ω, μ ω * (Λ i * P j ω).trace.re := by
        intro j
        rw [hσ j, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    rw [hrw]
    -- swap to a sum over heads `j`
    have hswap : ∑ i ∈ V, ∑ j ∈ N i, (Λ i * σ j).trace.re =
        ∑ j ∈ V, ((∑ i ∈ V.filter (fun i => j ∈ N i), Λ i) * σ j).trace.re := by
      have : ∑ i ∈ V, ∑ j ∈ N i, (Λ i * σ j).trace.re =
          ∑ i ∈ V, ∑ j ∈ V, if j ∈ N i then (Λ i * σ j).trace.re else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext j; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨(hN i hi).1 h, h⟩, fun h => h.2⟩
      rw [this, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.sum_filter]
    rw [hswap]
    have hj : ∀ j ∈ V, ((∑ i ∈ V.filter (fun i => j ∈ N i), Λ i) * σ j).trace.re ≤ ε := by
      intro j hj
      refine le_trans ?_ (hε j hj)
      have hpsd : ((1 - Λ j) - ∑ i ∈ V.filter (fun i => j ∈ N i), Λ i).PosSemidef := by
        have hsplitV : ∑ i ∈ V, Λ i = Λ j + ∑ i ∈ V.filter (fun i => j ∈ N i), Λ i +
            ∑ i ∈ (V.erase j).filter (fun i => j ∉ N i), Λ i := by
          rw [← Finset.add_sum_erase _ _ hj, add_assoc]
          congr 1
          have hfe : V.filter (fun i => j ∈ N i) = (V.erase j).filter (fun i => j ∈ N i) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hiV, hji⟩
              refine ⟨⟨?_, hiV⟩, hji⟩
              rintro rfl; exact (hN i hiV).2 hji
            · rintro ⟨⟨_, hiV⟩, hji⟩; exact ⟨hiV, hji⟩
          rw [hfe, Finset.sum_filter_add_sum_filter_not]
        have hrest : (∑ i ∈ (V.erase j).filter (fun i => j ∉ N i), Λ i).PosSemidef :=
          Matrix.posSemidef_sum _ fun i hi =>
            hΛ i (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter i hi))
        have heq : (1 - Λ j) - ∑ i ∈ V.filter (fun i => j ∈ N i), Λ i =
            (1 - ∑ i ∈ V, Λ i) + ∑ i ∈ (V.erase j).filter (fun i => j ∉ N i), Λ i := by
          rw [hsplitV]; abel
        rw [heq]; exact hsub.add hrest
      have := trace_mul_re_nonneg hpsd (hσpsd j)
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at this
      linarith
    calc ∑ j ∈ V, ((∑ i ∈ V.filter (fun i => j ∈ N i), Λ i) * σ j).trace.re
        ≤ ∑ _j ∈ V, ε := Finset.sum_le_sum hj
      _ = V.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsumC : ∑ i ∈ V, ∑ ω, c' i ω ≤ V.card * ε := by
    have hrw : ∀ i ∈ V, ∑ ω, c' i ω = ((1 - Λ i) * σ i).trace.re := by
      intro i hi
      simp only [c', if_pos hi, c]
      rw [hσ i, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl hrw]
    calc ∑ i ∈ V, ((1 - Λ i) * σ i).trace.re ≤ ∑ _i ∈ V, ε := Finset.sum_le_sum hε
      _ = V.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]
  -- assemble
  have hmain : pairTot μ P V N ≤
      √(pairTot μ P V N) * √(∑ i ∈ V, ∑ ω, b' i ω) +
      √(∑ i ∈ V, ∑ ω, c' i ω) * √(pairTot μ P V N + tripTot μ P V N) := by
    rw [← hsumE, ← hsumA]
    calc ∑ i ∈ V, ∑ ω, a i ω
        ≤ ∑ i ∈ V, ∑ ω, (√(a i ω) * √(b' i ω) + √(c' i ω) * √(e i ω)) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun ω _ => ?_
          simp only [b', c', if_pos hi]; exact hpt i hi ω
      _ = ∑ i ∈ V, ∑ ω, √(a i ω) * √(b' i ω) + ∑ i ∈ V, ∑ ω, √(c' i ω) * √(e i ω) := by
          rw [← Finset.sum_add_distrib]; simp only [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add (double_sqrt_cs V a b' hann hb'nn) (double_sqrt_cs V c' e hc'nn henn)
  have hA0 : 0 ≤ pairTot μ P V N := by
    rw [← hsumA]; exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun ω _ => hann i ω))
  calc pairTot μ P V N ≤ _ := hmain
    _ ≤ √(pairTot μ P V N) * √(V.card * ε) +
        √(V.card * ε) * √(pairTot μ P V N + tripTot μ P V N) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsumB) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsumC) (Real.sqrt_nonneg _))
    _ = _ := by
      have hAJ : 0 ≤ pairTot μ P V N + tripTot μ P V N := by
        rw [← hsumE]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ω _ => henn i ω
      rw [Real.sqrt_mul' _ hA0, Real.sqrt_mul' _ hAJ]; ring

/-- **Lemma 1**, eq. (single-arc): on a single arc `(i, j)`, `A_{ij} ≤ 8 ε`. -/
theorem single_arc {ι Ω : Type*} [Fintype Ω] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (Λ : ι → Matrix κ κ ℂ) (hΛ : ∀ k ∈ ({i, j} : Finset ι), (Λ k).PosSemidef)
    (hsub : (1 - ∑ k ∈ ({i, j} : Finset ι), Λ k).PosSemidef)
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (P : ι → Ω → Matrix κ κ ℂ)
    (hPH : ∀ k ω, (P k ω)ᴴ = P k ω) (hPP : ∀ k ω, P k ω * P k ω = P k ω)
    (σ : ι → Matrix κ κ ℂ) (hσ : ∀ k, σ k = ∑ ω, (μ ω : ℂ) • P k ω)
    (ε : ℝ) (hε : ∀ k ∈ ({i, j} : Finset ι), ((1 - Λ k) * σ k).trace.re ≤ ε) :
    pairW μ P i j ≤ 8 * ε := by
  have hε0 : 0 ≤ ε := by
    have hσpsd : (σ i).PosSemidef := by
      rw [hσ i]
      refine Matrix.posSemidef_sum _ fun ω _ => ?_
      have : ((μ ω : ℂ) • P i ω) = (μ ω : ℝ) • P i ω := by ext a b; simp
      rw [this]; exact (posSemidef_of_proj (hPH i ω) (hPP i ω)).smul (hμ ω)
    have hle : (1 - Λ i).PosSemidef := by
      have h := hsub.add (hΛ j (by simp))
      rw [Finset.sum_pair hij] at h
      convert h using 1; abel
    exact (trace_mul_re_nonneg hle hσpsd).trans (hε i (by simp))
  have h := digraph_ineq {i, j} Λ hΛ hsub μ hμ P hPH hPP σ hσ ε hε
    (fun k => if k = i then {j} else ∅) (by
      intro k _
      by_cases hk : k = i
      · subst hk; simp [hij]
      · simp [hk])
  have hA : pairTot μ P {i, j} (fun k => if k = i then {j} else ∅) = pairW μ P i j := by
    unfold pairTot; rw [Finset.sum_pair hij]; simp [hij.symm]
  have hT : tripTot μ P {i, j} (fun k => if k = i then {j} else ∅) = 0 := by
    unfold tripTot; rw [Finset.sum_pair hij]; simp [hij.symm]
  rw [hA, hT, Finset.card_pair hij, add_zero] at h
  push_cast at h
  generalize pairW μ P i j = x at h
  rcases le_or_gt x 0 with hx | hx
  · linarith
  · have h1 : x / 2 ≤ √(2 * ε * x) := by linarith
    have h2 : √(2 * ε * x) ^ 2 = 2 * ε * x := Real.sq_sqrt (by positivity)
    have h3 : (x / 2) ^ 2 ≤ 2 * ε * x := by
      rw [← h2]; exact pow_le_pow_left₀ (by linarith) h1 2
    nlinarith

end InfoTheory.PaperProofs.CqChannelLowRateReliability
