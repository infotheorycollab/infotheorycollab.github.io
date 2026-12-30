import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.PolyOverlap

/-!
# Theorem 1 (uniform triple-overlap strict gain)

For a strictly positive DMC `W` with two distinct rows there is `a ∈ (1/3, 1/2]` with
`∑_{y^n} min(P_{x₁}, P_{x₂}, P_{x₃}) ≤ (w(x₁,x₂) w(x₁,x₃) w(x₂,x₃))^a` for every `n` and every
triple of words.

Proof as in the paper: the empirical distribution `p` of non-constant letter triples, the concave
exponent `f_p(u)`, its maxima `D(p)` over the triangle and `D_{ij}(p)` over the edges, the strict
inequality `3 D(p) > ∑ D_{ij}(p)` (three-term AM-GM equality case plus a nonvanishing
determinant), and compactness of the simplex.
-/

open scoped BigOperators
open Filter Topology Set

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory

attribute [local instance] Classical.propDecidable

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Exact triple overlap of three words. -/
noncomputable def overlap3 (W : DMC α β) {n : ℕ} (x₁ x₂ x₃ : Fin n → α) : ℝ :=
  ∑ y : Fin n → β, min (min (law W x₁ y) (law W x₂ y)) (law W x₃ y)

/-- Three-row Chernoff function `∑_y A₁(y)^{u₀} A₂(y)^{u₁} A₃(y)^{u₂}`. -/
noncomputable def Phi (W : DMC α β) (τ : α × α × α) (u : Fin 3 → ℝ) : ℝ :=
  ∑ b, W.trans τ.1 b ^ u 0 * W.trans τ.2.1 b ^ u 1 * W.trans τ.2.2 b ^ u 2

/-- `φ_τ(u) = -ln Φ_τ(u)`. -/
noncomputable def phiT (W : DMC α β) (τ : α × α × α) (u : Fin 3 → ℝ) : ℝ := -Real.log (Phi W τ u)

/-- All three rows equal. -/
def RowsEq (W : DMC α β) (τ : α × α × α) : Prop :=
  W.trans τ.1 = W.trans τ.2.1 ∧ W.trans τ.2.1 = W.trans τ.2.2

/-- Letter triples whose rows are not all equal. -/
abbrev Tr (W : DMC α β) := {τ : α × α × α // ¬ RowsEq W τ}

/-- `f_p(u) = ∑_τ p_τ φ_τ(u)`. -/
noncomputable def Fp (W : DMC α β) (p : Tr W → ℝ) (u : Fin 3 → ℝ) : ℝ :=
  ∑ τ : Tr W, p τ * phiT W τ.1 u

/-- Edges of the triangle. -/
def e12 (s : ℝ) : Fin 3 → ℝ := ![s, 1 - s, 0]
def e13 (s : ℝ) : Fin 3 → ℝ := ![s, 0, 1 - s]
def e23 (s : ℝ) : Fin 3 → ℝ := ![0, s, 1 - s]

/-- `D(p) = max_{u ∈ Δ₃} f_p(u)`. -/
noncomputable def Dmax (W : DMC α β) (p : Tr W → ℝ) : ℝ := sSup (Fp W p '' stdSimplex ℝ (Fin 3))

/-- Edge maxima `D₁₂, D₁₃, D₂₃`. -/
noncomputable def Dedge (W : DMC α β) (e : ℝ → Fin 3 → ℝ) (p : Tr W → ℝ) : ℝ :=
  sSup ((fun s => Fp W p (e s)) '' Icc 0 1)

noncomputable def Dsum (W : DMC α β) (p : Tr W → ℝ) : ℝ :=
  Dedge W e12 p + Dedge W e13 p + Dedge W e23 p

lemma e_mem {e : ℝ → Fin 3 → ℝ} (he : e = e12 ∨ e = e13 ∨ e = e23) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : e s ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨h0, h1⟩ := hs
  rcases he with rfl | rfl | rfl <;>
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [e12, e13, e23] <;> linarith
    · simp [Fin.sum_univ_three, e12, e13, e23]

section Positive

variable (W : DMC α β) (hW : W.IsPositive)
include hW

lemma Phi_eq_exp (τ : α × α × α) (u : Fin 3 → ℝ) :
    Phi W τ u = ∑ b, Real.exp (Real.log (W.trans τ.1 b) * u 0 +
      Real.log (W.trans τ.2.1 b) * u 1 + Real.log (W.trans τ.2.2 b) * u 2) := by
  unfold Phi
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Real.rpow_def_of_pos (hW _ _), Real.rpow_def_of_pos (hW _ _),
    Real.rpow_def_of_pos (hW _ _), ← Real.exp_add, ← Real.exp_add]

lemma Phi_pos [Nonempty β] (τ : α × α × α) (u : Fin 3 → ℝ) : 0 < Phi W τ u := by
  rw [Phi_eq_exp W hW]; exact Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty

lemma continuous_Phi (τ : α × α × α) : Continuous (Phi W τ) := by
  have : Phi W τ = fun u => ∑ b, Real.exp (Real.log (W.trans τ.1 b) * u 0 +
      Real.log (W.trans τ.2.1 b) * u 1 + Real.log (W.trans τ.2.2 b) * u 2) :=
    funext (Phi_eq_exp W hW τ)
  rw [this]; fun_prop

lemma continuous_Fp [Nonempty β] :
    Continuous (fun pu : (Tr W → ℝ) × (Fin 3 → ℝ) => Fp W pu.1 pu.2) := by
  unfold Fp phiT
  refine continuous_finsetSum _ fun τ _ => ?_
  refine (continuous_apply τ |>.comp continuous_fst).mul ?_
  exact ((continuous_Phi W hW τ.1).comp continuous_snd).log
    (fun pu => (Phi_pos W hW τ.1 pu.2).ne') |>.neg

lemma continuous_Fp_u [Nonempty β] (p : Tr W → ℝ) : Continuous (Fp W p) := by
  unfold Fp phiT
  refine continuous_finsetSum _ fun τ _ => continuous_const.mul ?_
  exact ((continuous_Phi W hW τ.1).log fun u => (Phi_pos W hW τ.1 u).ne').neg

omit hW in
lemma continuous_e {e : ℝ → Fin 3 → ℝ} (he : e = e12 ∨ e = e13 ∨ e = e23) : Continuous e := by
  rcases he with rfl | rfl | rfl <;>
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp [e12, e13, e23] <;> fun_prop

lemma continuous_Dmax [Nonempty β] : Continuous (Dmax W) :=
  show Continuous fun p => sSup ((fun u => Fp W p u) '' stdSimplex ℝ (Fin 3)) from
    (isCompact_stdSimplex ℝ (Fin 3)).continuous_sSup (f := fun p u => Fp W p u) (continuous_Fp W hW)

lemma continuous_Dedge [Nonempty β] {e : ℝ → Fin 3 → ℝ} (he : e = e12 ∨ e = e13 ∨ e = e23) :
    Continuous (Dedge W e) := by
  show Continuous fun p => sSup ((fun s => Fp W p (e s)) '' Icc (0 : ℝ) 1)
  have h1 : Continuous (fun x : (Tr W → ℝ) × ℝ => Fp W x.1 (e x.2)) := by
    unfold Fp phiT
    refine continuous_finsetSum _ fun τ _ => ((continuous_apply τ).comp continuous_fst).mul ?_
    exact (((continuous_Phi W hW τ.1).comp ((continuous_e he).comp continuous_snd)).log
      fun x => (Phi_pos W hW τ.1 _).ne').neg
  exact isCompact_Icc.continuous_sSup (f := fun p s => Fp W p (e s)) h1

lemma Fp_le_Dmax [Nonempty β] (p : Tr W → ℝ) {u : Fin 3 → ℝ}
    (hu : u ∈ stdSimplex ℝ (Fin 3)) : Fp W p u ≤ Dmax W p :=
  le_csSup ((isCompact_stdSimplex ℝ (Fin 3)).image (continuous_Fp_u W hW p)).bddAbove ⟨u, hu, rfl⟩

lemma Fp_le_Dedge [Nonempty β] {e : ℝ → Fin 3 → ℝ} (he : e = e12 ∨ e = e13 ∨ e = e23)
    (p : Tr W → ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Fp W p (e s) ≤ Dedge W e p :=
  le_csSup (isCompact_Icc.image ((continuous_Fp_u W hW p).comp (continuous_e he))).bddAbove
    ⟨s, hs, rfl⟩

lemma exists_Dmax [Nonempty β] (p : Tr W → ℝ) :
    ∃ u ∈ stdSimplex ℝ (Fin 3), Fp W p u = Dmax W p := by
  have hne : (stdSimplex ℝ (Fin 3)).Nonempty :=
    ⟨e12 0, e_mem (Or.inl rfl) (s := 0) ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨u, hu, hmax⟩ := (isCompact_stdSimplex ℝ (Fin 3)).exists_isMaxOn hne (continuous_Fp_u W hW p).continuousOn
  refine ⟨u, hu, ?_⟩
  unfold Dmax
  refine (IsGreatest.csSup_eq ?_).symm
  exact ⟨⟨u, hu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩

lemma exists_Dedge [Nonempty β] {e : ℝ → Fin 3 → ℝ} (he : e = e12 ∨ e = e13 ∨ e = e23)
    (p : Tr W → ℝ) : ∃ s ∈ Icc (0 : ℝ) 1, Fp W p (e s) = Dedge W e p := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    ((continuous_Fp_u W hW p).comp (continuous_e he)).continuousOn
  refine ⟨s, hs, ?_⟩
  unfold Dedge
  refine (IsGreatest.csSup_eq ?_).symm
  exact ⟨⟨s, hs, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hmax hv⟩

lemma Dedge_le_Dmax [Nonempty β] {e : ℝ → Fin 3 → ℝ} (he : e = e12 ∨ e = e13 ∨ e = e23)
    (p : Tr W → ℝ) : Dedge W e p ≤ Dmax W p := by
  obtain ⟨s, hs, hseq⟩ := exists_Dedge W hW he p
  rw [← hseq]; exact Fp_le_Dmax W hW p (e_mem he hs)

/-- At a vertex `Φ = 1`. -/
lemma Phi_vertex (τ : α × α × α) (i : Fin 3) :
    Phi W τ (fun j => if j = i then 1 else 0) = 1 := by
  unfold Phi
  fin_cases i <;> simp [W.sum_one]

lemma Fp_e_zero {e : ℝ → Fin 3 → ℝ} (he : e = e12 ∨ e = e13 ∨ e = e23) (p : Tr W → ℝ) :
    Fp W p (e 0) = 0 ∧ Fp W p (e 1) = 0 := by
  have hv : ∀ τ : α × α × α, ∀ i : Fin 3, ∀ u : Fin 3 → ℝ,
      u = (fun j => if j = i then 1 else 0) → phiT W τ u = 0 := by
    intro τ i u hu; subst hu; simp [phiT, Phi_vertex W hW]
  have hv' : ∀ (u : Fin 3 → ℝ) (i : Fin 3), u = (fun j => if j = i then 1 else 0) →
      Fp W p u = 0 := by
    intro u i hu
    unfold Fp
    exact Finset.sum_eq_zero fun τ _ => by rw [hv τ.1 i u hu, mul_zero]
  rcases he with rfl | rfl | rfl
  · exact ⟨hv' _ 1 (by funext j; fin_cases j <;> simp [e12]),
      hv' _ 0 (by funext j; fin_cases j <;> simp [e12])⟩
  · exact ⟨hv' _ 2 (by funext j; fin_cases j <;> simp [e13]),
      hv' _ 0 (by funext j; fin_cases j <;> simp [e13])⟩
  · exact ⟨hv' _ 2 (by funext j; fin_cases j <;> simp [e23]),
      hv' _ 1 (by funext j; fin_cases j <;> simp [e23])⟩

/-- Bhattacharyya coefficient strictly below one for distinct positive rows. -/
lemma bhatt_lt_one [Nonempty β] {x x' : α} (hne : W.trans x ≠ W.trans x') :
    ∑ b, W.trans x b ^ (1 / 2 : ℝ) * W.trans x' b ^ (1 / 2 : ℝ) < 1 := by
  have hsq : ∀ b, (W.trans x b ^ (1 / 2 : ℝ) - W.trans x' b ^ (1 / 2 : ℝ)) ^ 2 =
      W.trans x b + W.trans x' b - 2 * (W.trans x b ^ (1 / 2 : ℝ) * W.trans x' b ^ (1 / 2 : ℝ)) := by
    intro b
    have h1 : (W.trans x b ^ (1 / 2 : ℝ)) ^ 2 = W.trans x b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (W.nonneg _ _)]; norm_num
    have h2 : (W.trans x' b ^ (1 / 2 : ℝ)) ^ 2 = W.trans x' b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (W.nonneg _ _)]; norm_num
    nlinarith [h1, h2]
  obtain ⟨b0, hb0⟩ : ∃ b, W.trans x b ≠ W.trans x' b := by
    by_contra h; push Not at h; exact hne (funext h)
  have hpos : 0 < ∑ b, (W.trans x b ^ (1 / 2 : ℝ) - W.trans x' b ^ (1 / 2 : ℝ)) ^ 2 := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun b _ => sq_nonneg _)
      (Finset.mem_univ b0))
    have hne0 : W.trans x b0 ^ (1 / 2 : ℝ) - W.trans x' b0 ^ (1 / 2 : ℝ) ≠ 0 := by
      intro h0
      apply hb0
      have h1 : W.trans x b0 ^ (1 / 2 : ℝ) = W.trans x' b0 ^ (1 / 2 : ℝ) := by linarith
      have h2 := congrArg (fun z => z ^ (2 : ℝ)) h1
      rwa [← Real.rpow_mul (W.nonneg _ _), ← Real.rpow_mul (W.nonneg _ _),
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h2
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne0))
  simp_rw [hsq] at hpos
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, W.sum_one, W.sum_one,
    ← Finset.mul_sum] at hpos
  linarith

end Positive

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
