module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Quadratic
public import Mathlib.Analysis.Subadditive

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker
variable {J X K : Type} {n m : ℕ}

theorem tensor_add (n m : ℕ) (A : Op J) :
    tensor (n+m) A = (tensor n A ⊗ₖ tensor m A).submatrix
      (Fin.appendEquiv n m).symm (Fin.appendEquiv n m).symm := by
  ext i j
  exact Fin.prod_univ_add (fun k => A (i k) (j k))

theorem tensor_succ (n : ℕ) (A : Op J) :
    tensor (n+1) A = (tensor n A ⊗ₖ A).submatrix
      (Fin.succFunEquiv J n) (Fin.succFunEquiv J n) := by
  ext i j
  exact Fin.prod_univ_castSucc (fun k => A (i k) (j k))

theorem tensor_one [DecidableEq J] [Fintype J] :
    tensor n (1 : Op J) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp [tensor]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h]
  exact prod_eq_zero (mem_univ k) (show (1 : Op J) (i k) (j k) = 0 by simp [hk])

theorem copies_inner [Fintype J] (a b : J → ℂ) :
    star (copies n a) ⬝ᵥ copies n b = (star a ⬝ᵥ b)^n := by
  simp [dotProduct, copies, Fintype.sum_pow, prod_mul_distrib]

theorem submatrix_mono {A B : Op J} (h : A ≤ B) (f : K → J) :
    A.submatrix f f ≤ B.submatrix f f :=
  Matrix.le_iff.mpr ((Matrix.le_iff.mp h).submatrix _)

variable [Fintype J] [Fintype K] [Fintype X]

omit [Fintype J] [Fintype K] in
theorem kron_mono {A B : Op J} {C D : Op K}
    (hA : A.PosSemidef) (hD : D.PosSemidef) (h : A ≤ B) (k : C ≤ D) :
    A ⊗ₖ C ≤ B ⊗ₖ D := by
  have hp := ((Matrix.le_iff.mp h).kronecker hD).add (hA.kronecker (Matrix.le_iff.mp k))
  apply Matrix.le_iff.mpr
  convert hp using 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply]
  ring

theorem tensor_mono {A B : Op J} (hA : A.PosSemidef) (h : A ≤ B) :
    tensor n A ≤ tensor n B := by
  have hB := (hA.nonneg.trans h).posSemidef
  induction n with
  | zero =>
    have he : tensor 0 A = tensor 0 B := by ext; simp [tensor]
    exact he.le
  | succ n ih =>
    rw [tensor_succ, tensor_succ]
    exact submatrix_mono (kron_mono (tensor_psd hA) hB ih h) _

omit [Fintype J] [Fintype K] in
theorem diagonal_kron_le (A : X → Op J) (B : X → Op K)
    (hA : ∀ x, (A x).PosSemidef) (hB : ∀ x, (B x).PosSemidef) :
    ∑ x, A x ⊗ₖ B x ≤ (∑ x, A x) ⊗ₖ (∑ x, B x) := by
  have hs : 0 ≤ ∑ x, B x := sum_nonneg fun x _ => (hB x).nonneg
  calc
    _ ≤ ∑ x, A x ⊗ₖ (∑ y, B y) := sum_le_sum fun x _ =>
      kron_mono (hA x) hs.posSemidef le_rfl
        (single_le_sum (f := B) (fun y _ => (hB y).nonneg) (mem_univ x))
    _ = _ := by
      ext ⟨i,j⟩ ⟨k,l⟩
      simp only [Matrix.sum_apply, kronecker_apply, sum_mul]

variable [DecidableEq J] [DecidableEq K]

theorem inv_mul_id {A : Op J} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hA.isUnit)

theorem tensor_pd {A : Op J} (hA : A.PosDef) : (tensor n A).PosDef := by
  apply (tensor_psd hA.posSemidef).posDef_iff_isUnit.mpr
  apply (isUnit_iff_isUnit_det _).mpr
  exact isUnit_det_of_left_inverse (B := tensor n A⁻¹)
    (by rw [← tensor_mul, inv_mul_id hA, tensor_one])

theorem tensor_inverse {A : Op J} (hA : A.PosDef) : (tensor n A)⁻¹ = tensor n A⁻¹ :=
  inv_eq_left_inv (by rw [← tensor_mul, inv_mul_id hA, tensor_one])

theorem kron_inverse {A : Op J} {B : Op K} (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ :=
  inv_eq_left_inv (by rw [← mul_kronecker_mul, inv_mul_id hA, inv_mul_id hB, one_kronecker_one])

theorem inverse_submatrix {A : Op J} (hA : A.PosDef) (e : K ≃ J) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e :=
  inv_eq_left_inv (by rw [submatrix_mul_equiv, inv_mul_id hA, submatrix_one_equiv])

omit [DecidableEq J] [DecidableEq K] in
theorem trace_relabel (A : Op J) (e : K ≃ J) : (A.submatrix e e).trace = A.trace :=
  Equiv.sum_comp e (fun i => A i i)

omit [DecidableEq J] in
theorem tensor_pair (A : Op (Fin n → J)) (B : Op (Fin m → J)) (a : J → ℂ) :
    quad ((A ⊗ₖ B).submatrix (Fin.appendEquiv n m).symm (Fin.appendEquiv n m).symm)
      (copies (n+m) a) = quad A (copies n a) * quad B (copies m a) := by
  rw [← trace_ket, ← trace_ket, ← trace_ket, ← tensor_ket, ← tensor_ket, ← tensor_ket,
    tensor_add, submatrix_mul_equiv, trace_relabel, ← mul_kronecker_mul, trace_kronecker]

def inverseSum (ρ : X → Op J) (n : ℕ) := ∑ x, tensor n (ρ x)⁻¹

def harmonic (a : J → ℂ) (ρ : X → Op J) (n : ℕ) :=
  Q (inverseSum ρ n)⁻¹ (copies n a)

variable [Nonempty X]
variable {ρ : X → Op J}

theorem inverseSum_pd (hρ : ∀ x, (ρ x).PosDef) (n : ℕ) : (inverseSum ρ n).PosDef :=
  posDef_sum univ_nonempty fun x _ => tensor_pd (hρ x).inv

omit [Nonempty X] in
theorem inverseSum_split (hρ : ∀ x, (ρ x).PosDef) (n m : ℕ) :
    inverseSum ρ (n+m) ≤ (inverseSum ρ n ⊗ₖ inverseSum ρ m).submatrix
      (Fin.appendEquiv n m).symm (Fin.appendEquiv n m).symm := by
  have h := diagonal_kron_le (fun x => tensor n (ρ x)⁻¹) (fun x => tensor m (ρ x)⁻¹)
    (fun x => tensor_psd (hρ x).inv.posSemidef) (fun x => tensor_psd (hρ x).inv.posSemidef)
  refine le_trans (le_of_eq ?_) (submatrix_mono h (Fin.appendEquiv n m).symm)
  ext i j
  simp only [inverseSum, tensor_add, Matrix.sum_apply, submatrix_apply]

/-- Supermultiplicativity in Theorem 2(a). -/
theorem harmonic_mul (hρ : ∀ x, (ρ x).PosDef) (a : J → ℂ) (n m : ℕ) :
    harmonic a ρ n * harmonic a ρ m ≤ harmonic a ρ (n+m) := by
  have hn := inverseSum_pd hρ n
  have hm := inverseSum_pd hρ m
  have hp := hn.kronecker hm
  have h := Q_mono (inverse_antitone (inverseSum_pd hρ (n+m))
    (hp.submatrix (Fin.appendEquiv n m).symm.injective) (inverseSum_split hρ n m))
    (copies (n+m) a)
  rw [inverse_submatrix hp, kron_inverse hn hm, Q, tensor_pair,
    quad_real hn.inv.posSemidef, quad_real hm.inv.posSemidef, ← Complex.ofReal_mul,
    Complex.ofReal_re] at h
  exact h

theorem harmonic_pos (hρ : ∀ x, (ρ x).PosDef) {a : J → ℂ}
    (ha : star a ⬝ᵥ a = 1) (n : ℕ) : 0 < harmonic a ρ n := by
  have hn : copies n a ≠ 0 := by
    intro h
    have he := copies_inner (n := n) a a
    simp [ha, h] at he
  exact (Complex.pos_iff.mp ((inverseSum_pd hρ n).inv.dotProduct_mulVec_pos hn)).1

theorem harmonic_le_one (hρ : ∀ x, (ρ x).PosDef) (hle : ∀ x, ρ x ≤ 1)
    {a : J → ℂ} (ha : star a ⬝ᵥ a = 1) (n : ℕ) : harmonic a ρ n ≤ 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hk := inverse_antitone (hρ x) PosDef.one (hle x)
  rw [inv_one] at hk
  have he := tensor_mono (n := n) PosSemidef.one hk
  rw [tensor_one] at he
  have hs : (1 : Op (Fin n → J)) ≤ inverseSum ρ n := he.trans
    (single_le_sum (f := fun y => tensor n (ρ y)⁻¹)
      (fun y _ => (tensor_psd (hρ y).inv.posSemidef).nonneg) (mem_univ x))
  have hv := Q_mono (inverse_antitone PosDef.one (inverseSum_pd hρ n) hs) (copies n a)
  rwa [inv_one, show Q (1 : Op (Fin n → J)) (copies n a) = 1 by
    simp [Q, quad, copies_inner, ha]] at hv

/-- Theorem 2(a), finite-blocklength inequality for every joint POVM. -/
theorem tensor_harmonic_cost (hρ : ∀ x, (ρ x).PosDef) (hle : ∀ x, ρ x ≤ 1)
    {a : J → ℂ} (ha : star a ⬝ᵥ a = 1)
    {M : X → Op (Fin n → J)} (hM : M ∈ feasible X (Fin n → J)) :
    (Fintype.card X : ℝ) / (Fintype.card X + 1 : ℝ) * harmonic a ρ n ≤
      risk (copies n a) (tensor n ∘ ρ) 1 (fun _ => 1) M := by
  have h := harmonic_cost hM (copies n a) (by rw [copies_inner, ha, one_pow]) (tensor n ∘ ρ)
    (fun x => tensor_pd (hρ x)) (fun x => by
      simpa [tensor_one] using tensor_mono (n := n) (hρ x).posSemidef (hle x))
  simp only [Function.comp_apply, fun x => tensor_inverse (n := n) (hρ x)] at h
  exact h

open Filter Topology

def rate (e : ℕ → ℝ) (n : ℕ) := -Real.log (e n) / n

def exponentInf (e : ℕ → ℝ) := sInf (rate e '' Set.Ici 1)

theorem rate_limit {e : ℕ → ℝ} (hp : ∀ n, 0 < e n) (hu : ∀ n, e n ≤ 1)
    (hm : ∀ n m, e n * e m ≤ e (n+m)) :
    0 ≤ exponentInf e ∧ Tendsto (rate e) atTop (𝓝 (exponentInf e)) := by
  have hs : Subadditive (fun n => -Real.log (e n)) := by
    intro n m
    have hk := Real.log_le_log (mul_pos (hp n) (hp m)) (hm n m)
    rw [Real.log_mul (hp n).ne' (hp m).ne'] at hk
    linarith
  have h₀ (n : ℕ) : 0 ≤ rate e n :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hp n).le (hu n))) (by positivity)
  have hb : BddBelow (Set.range (rate e)) := ⟨0, by rintro _ ⟨n,rfl⟩; exact h₀ n⟩
  have hk := hs.tendsto_lim hb
  rw [Subadditive.lim] at hk
  exact ⟨ge_of_tendsto hk (Eventually.of_forall h₀), hk⟩

theorem rate_limsup_le {e g : ℕ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hg : ∀ n, 0 < g n) (h : ∀ n, c * g n ≤ e n) (he : ∀ n, e n ≤ 1)
    (hl : Tendsto (rate g) atTop (𝓝 L)) :
    limsup (rate e) atTop ≤ L := by
  have hv : Tendsto (fun n : ℕ => -Real.log c / n + rate g n) atTop (𝓝 L) := by
    simpa using ((tendsto_const_nhds (x := -Real.log c)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add hl
  refine (limsup_le_limsup ?_ ?_ hv.isBoundedUnder_le).trans_eq hv.limsup_eq
  · exact Eventually.of_forall fun n => by
      have hk := Real.log_le_log (mul_pos hc (hg n)) (h n)
      rw [Real.log_mul hc.ne' (hg n).ne'] at hk
      rw [rate, rate, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact isCoboundedUnder_le_of_le _ (x := 0) fun n =>
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos ((mul_pos hc (hg n)).le.trans (h n)) (he n)))
        (by positivity)

omit [Nonempty X] in
theorem prior_compare {M : X → Op J} (hm : M ∈ feasible X J)
    (a : J → ℂ) (hρ : ∀ x, (ρ x).PosSemidef)
    {w c : ℝ} {p : X → ℝ} (hw : c ≤ w) (hp : ∀ x, c ≤ p x) :
    c * risk a ρ 1 (fun _ => 1) M ≤ risk a ρ w p M := by
  simp only [risk, one_mul, mul_add, mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right hw (Q_nonneg ((feasible_iff _).mp hm).1 a))
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hp x)
      (trace_pos (hm.1 x).posSemidef (hρ x)))

/-- A distinguished pure input and arbitrary other labels. The residual effect
is assigned to the pure input. The trace identity is given by trace_ket. -/
def optimal (a : J → ℂ) (ρ : X → Op J) (w : ℝ) (p : X → ℝ) (n : ℕ) : ℝ :=
  sInf (risk (copies n a) (tensor n ∘ ρ) w p '' feasible X (Fin n → J))

omit [Nonempty X] in
theorem optimal_attained (a : J → ℂ) (ρ : X → Op J) (w : ℝ) (p : X → ℝ) (n : ℕ) :
    ∃ M ∈ feasible X (Fin n → J),
      risk (copies n a) (tensor n ∘ ρ) w p M = optimal a ρ w p n ∧
      ∀ N ∈ feasible X (Fin n → J), optimal a ρ w p n ≤
        risk (copies n a) (tensor n ∘ ρ) w p N := by
  obtain ⟨M, hm, hk⟩ := risk_min (copies n a) (tensor n ∘ ρ) w p
  have hmin : IsLeast (risk (copies n a) (tensor n ∘ ρ) w p '' feasible X (Fin n → J))
      (risk (copies n a) (tensor n ∘ ρ) w p M) :=
    ⟨⟨M, hm, rfl⟩, by rintro _ ⟨N, hn, rfl⟩; exact hk N hn⟩
  exact ⟨M, hm, hmin.csInf_eq.symm, fun N hn => hmin.csInf_eq.le.trans (hk N hn)⟩

omit [Nonempty X] in
theorem optimal_upper {a : J → ℂ} (ha : star a ⬝ᵥ a = 1) (ρ : X → Op J)
    (w : ℝ) (p : X → ℝ) (n : ℕ) : optimal a ρ w p n ≤ w := by
  obtain ⟨_, _, _, h⟩ := optimal_attained a ρ w p n
  simpa [risk, remainder, quad, copies_inner, ha] using h 0 (by simp [feasible])

theorem harmonic_lower_bound (hρ : ∀ x, (ρ x).PosDef) (hle : ∀ x, ρ x ≤ 1)
    {a : J → ℂ} (ha : star a ⬝ᵥ a = 1) (n : ℕ) :
    (Fintype.card X : ℝ) / (Fintype.card X + 1 : ℝ) * harmonic a ρ n ≤
      optimal a ρ 1 (fun _ => 1) n := by
  obtain ⟨M, hm, hk, _⟩ := optimal_attained a ρ 1 (fun _ => 1) n
  exact (tensor_harmonic_cost hρ hle ha hm).trans_eq hk

/-- Theorem 2(a). The harmonic sequence has the infimal exponent. It
bounds the operational limsup for every fixed strictly positive prior. -/
theorem harmonic_exponent (hρ : ∀ x, (ρ x).PosDef) (hle : ∀ x, ρ x ≤ 1)
    {a : J → ℂ} (ha : star a ⬝ᵥ a = 1) {w : ℝ} {p : X → ℝ} (hw : 0 < w)
    (hw' : w ≤ 1) (hp : ∀ x, 0 < p x) :
    0 ≤ exponentInf (harmonic a ρ) ∧
    Tendsto (rate (harmonic a ρ)) atTop (𝓝 (exponentInf (harmonic a ρ))) ∧
    (∀ n, 0 < optimal a ρ w p n) ∧
    limsup (rate (optimal a ρ w p)) atTop ≤ exponentInf (harmonic a ρ) := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ p univ_nonempty
  let c := min w (p x)
  have hc : 0 < c := lt_min hw (hp x)
  let k := (Fintype.card X : ℝ) / (Fintype.card X + 1 : ℝ)
  have hk : 0 < k := by unfold k; positivity
  have hb n : c * k * harmonic a ρ n ≤ optimal a ρ w p n := by
    obtain ⟨M, hm, he, _⟩ := optimal_attained a ρ w p n
    rw [mul_assoc, ← he]
    exact (mul_le_mul_of_nonneg_left (tensor_harmonic_cost hρ hle ha hm) hc.le).trans
      (prior_compare hm _ (fun y => tensor_psd (hρ y).posSemidef)
        (min_le_left _ _) (fun y => (min_le_right _ _).trans (hx y (mem_univ _))))
  have hg := harmonic_pos hρ ha
  obtain ⟨h₀, hl⟩ := rate_limit hg (harmonic_le_one hρ hle ha) (harmonic_mul hρ a)
  exact ⟨h₀, hl, fun n => (mul_pos (mul_pos hc hk) (hg n)).trans_le (hb n),
    rate_limsup_le (mul_pos hc hk) hg hb (fun n => (optimal_upper ha ρ w p n).trans hw') hl⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
