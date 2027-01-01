import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PhaseProtocol
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.ControlledHierarchy
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Restriction of a diagonal channel and the universal circle limit. -/

open scoped BigOperators Matrix ComplexOrder Topology
open Filter
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]

private abbrev CJ (α β : Type*) :=
  Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ

private def cutLocal (f : γ → β) (X : Matrix (β × β) (β × β) ℂ) :
    Matrix (γ × γ) (γ × γ) ℂ :=
  Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then X (f i.1,f i.1) (f j.1,f j.1) else 0

private def cutRight (f : γ → β) (M : CJ α β) : CJ α γ :=
  Matrix.of fun i j => if i.2.1 = i.2.2 ∧ j.2.1 = j.2.2 then
    M (i.1,(f i.2.1,f i.2.1)) (j.1,(f j.2.1,f j.2.1)) else 0

private lemma cutLocal_psd (f : γ → β) {X : Matrix (β × β) (β × β) ℂ} (h : X.PosSemidef) :
    (cutLocal f X).PosSemidef := by
  let A : Matrix (γ × γ) (β × β) ℂ := Matrix.of fun i j =>
    if i.1 = i.2 ∧ (f i.1,f i.1) = j then 1 else 0
  have he : cutLocal f X = A * X * Aᴴ := by
    ext ⟨i,o⟩ ⟨j,p⟩
    by_cases hi : i = o <;> by_cases hj : j = p <;>
      simp [A,cutLocal,Matrix.mul_apply,Matrix.conjTranspose_apply, hi,hj, ite_mul, mul_ite]
  rw [he]; exact posSemidef_mul_conj h _

private lemma cutRight_signed (f : γ → β) {M : CJ α β} (h : IsSignedLO M) :
    IsSignedLO (cutRight f M) := by
  obtain ⟨m,n,A,B,c,ha,hta,hb,htb,hc,he⟩ := h
  let X := ∑ y, B y
  have hx : X.PosSemidef := posSemidef_sum _ _ (fun i _ => hb i)
  let D := Matrix.diagonal fun i : γ × γ =>
    if i.1 = i.2 then 1 - X (f i.1,f i.1) (f i.1,f i.1) else (0 : ℂ)
  have hd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    split
    · apply sub_nonneg.mpr
      exact Complex.le_def.mpr ⟨diagProj_subunital hx htb (f i.1),
        posSemidef_diag_im_zero hx _⟩
    · exact le_rfl
  let C : Fin (n+1) → Matrix (γ × γ) (γ × γ) ℂ := Fin.cons D fun y => cutLocal f (B y)
  refine ⟨m,n+1,A,C,fun x => Fin.cons 0 (c x),ha,hta,?_,?_,?_,?_⟩
  · intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact hd
    · simpa [C] using cutLocal_psd f (hb j)
  · rw [Fin.sum_univ_succ]
    have hsum : ∑ j : Fin n, C j.succ = cutLocal f X := by
      ext i k
      simp [C,cutLocal,X,Matrix.sum_apply,Finset.sum_ite_irrel]
    rw [hsum]
    change partialTraceOut (D + cutLocal f X) = 1
    ext i j
    by_cases h : i = j
    · subst j
      simp [D,cutLocal,partialTraceOut,Matrix.diagonal_apply,Finset.sum_add_distrib]
    · simp [D,cutLocal,partialTraceOut,Matrix.diagonal_apply,h,ite_and]
      grind
  · intro i j; refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simpa using hc i k
  · rw [he]
    ext i j
    simp only [cutRight, Matrix.of_apply, Matrix.sum_apply, Fin.sum_univ_succ, C, Fin.cons_zero,
      Fin.cons_succ, Complex.ofReal_zero,zero_smul, zero_add, Matrix.smul_apply,
      smul_eq_mul, kron, cutLocal]
    split <;> simp

def Feasible (J : CJ α β) : Prop :=
  ∃ (k : ℕ) (a : Fin k → ℝ) (M : Fin k → CJ α β),
    (∀ i, IsSignedLO (M i)) ∧ J = ∑ i, (a i : ℂ) • M i

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] in
private lemma cut_map (f : γ → β) {J : CJ α β} {k : ℕ} {a : Fin k → ℝ} {M : Fin k → CJ α β}
    (h : J = ∑ i, (a i : ℂ) • M i) :
    cutRight f J = ∑ i, (a i : ℂ) • cutRight f (M i) := by
  rw [h]
  ext i j; simp [cutRight, Matrix.sum_apply, Finset.sum_ite_irrel]

private lemma cut_monotone (f : γ → β) {J : CJ α β} (h : Feasible J) :
    Feasible (cutRight f J) ∧ gammaOp IsSignedLO (cutRight f J) ≤ gammaOp IsSignedLO J := by
  obtain ⟨k,a,M,hm,hj⟩ := h
  refine ⟨⟨k,a,_,fun i => cutRight_signed f (hm i), cut_map f hj⟩,?_⟩
  apply le_csInf
  · exact ⟨_,k,a,M,hm,hj,rfl⟩
  rintro _ ⟨l,b,N,hn,he,rfl⟩
  exact gammaOp_le_of_decomp b _ (fun i => cutRight_signed f (hn i)) (cut_map f he)

private lemma feasible_mem {J : CJ α β} (h : Feasible J) :
    J ∈ Submodule.span ℝ {x | IsSignedLO x} := by
  obtain ⟨k,a,M,hm,hj⟩ := h
  rw [hj]
  apply Submodule.sum_mem
  intro i _
  rw [Complex.coe_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hm i))

private lemma append_estimate {J H : CJ α β} (h : Feasible J)
    {k : ℕ} (a : Fin k → ℝ) (M : Fin k → CJ α β)
    (hm : ∀ i, IsSignedLO (M i)) (he : H - J = ∑ i, (a i : ℂ) • M i) :
    gammaOp IsSignedLO H ≤ gammaOp IsSignedLO J + ∑ i, |a i| := by
  obtain ⟨n,b,N,hn,hj⟩ := h
  rw [← sub_le_iff_le_add]
  apply le_csInf
  · exact ⟨_,n,b,N,hn,hj,rfl⟩
  rintro _ ⟨l,c,R,hr,hrj,rfl⟩
  rw [sub_le_iff_le_add]
  have h1 : ∀ i, IsSignedLO (Fin.append R M i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hr j
    · simpa using hm j
  apply le_trans (gammaOp_le_of_decomp (Fin.append c a) (Fin.append R M) h1 ?_)
  · simp [Fin.sum_univ_add]
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← he, ← hrj, add_sub_cancel]

/-- A basis extracted from the signed instruments controls small perturbations
inside their real span. No closedness or attainment assumption is required. -/
lemma stable_bound {H : CJ α β} (hh : Feasible H)
    (J : ℕ → CJ α β) (hj : ∀ᶠ d in atTop, Feasible (J d))
    (ht : Tendsto J atTop (𝓝 H)) {u : ℝ} (hu : u < gammaOp IsSignedLO H) :
    ∀ᶠ d in atTop, u < gammaOp IsSignedLO (J d) := by
  classical
  obtain ⟨t,hts,hspan,hli⟩ := exists_linearIndependent ℝ {x : CJ α β | IsSignedLO x}
  let E := Submodule.span ℝ (Set.range ((↑) : t → CJ α β))
  have he : E = Submodule.span ℝ {x : CJ α β | IsSignedLO x} := by
    simpa [E] using hspan
  have hmem : ∀ x : CJ α β, Feasible x → x ∈ E := fun x h => he.symm ▸ feasible_mem h
  let z := fun d => if h : Feasible (J d) then
    (⟨H - J d,E.sub_mem (hmem H hh) (hmem _ h)⟩ : E) else 0
  have hz : Tendsto z atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    apply Tendsto.congr' _ (show Tendsto (fun d => H - J d) atTop (𝓝 (0 : CJ α β)) by
      simpa using (tendsto_const_nhds (x := H)).sub ht)
    filter_upwards [hj] with d hd
    simp [z, hd]
  let : Finite t := hli.finite
  let := Fintype.ofFinite t
  let e := Fintype.equivFin t
  let b : Module.Basis (Fin (Fintype.card t)) ℝ E := (Module.Basis.span hli).reindex e
  let M := fun i => (b i : CJ α β)
  have hm : ∀ i, IsSignedLO (M i) := by
    intro i
    have heq : M i = (e.symm i : CJ α β) := by
      simp [M,b,Module.Basis.reindex_apply]
    rw [heq]; exact hts (e.symm i).property
  have ha : Tendsto (fun d => ∑ i, |b.coord i (z d)|) atTop (𝓝 (0 : ℝ)) := by
    have h : ∀ i, Tendsto (fun d => |b.coord i (z d)|) atTop (𝓝 (0 : ℝ)) := by
      intro i
      simpa [Function.comp_def] using
        (((b.coord i).continuous_of_finiteDimensional.tendsto 0).comp hz).abs
    simpa using tendsto_finsetSum Finset.univ (fun i _ => h i)
  filter_upwards [hj, ha.eventually (gt_mem_nhds (sub_pos.mpr hu))] with d hd heps
  have hde : H - J d = ∑ i, ((b.coord i (z d) : ℝ) : ℂ) • M i := by
    have hr := congrArg (Submodule.subtype E) (b.sum_repr (z d)).symm
    simp only [map_sum,map_smul,Submodule.subtype_apply] at hr
    conv_lhs => rw [show H - J d = (z d : CJ α β) by simp [z,hd]]
    simp only [Complex.coe_smul]
    exact hr
  have hbound := append_estimate hd _ M hm hde
  change ∑ i, |b.coord i (z d)| < gammaOp IsSignedLO H - u at heps
  linarith

private def roundMode {m : ℕ} (d : ℕ) (i : Fin m) : Fin (d+1) :=
  ⟨i.val * (d+1) / m, by
    rw [Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt i.isLt : 0 < m), mul_comm (d+1)]
    exact Nat.mul_lt_mul_of_pos_right i.isLt (Nat.succ_pos _)⟩

private lemma roundMode_tends {m : ℕ} (i : Fin m) :
    Tendsto (fun d : ℕ => ((roundMode d i).val : ℝ) / ((d+1 : ℕ) : ℝ)) atTop
      (𝓝 ((i.val : ℝ) / m)) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlo : Tendsto (fun d : ℕ => (i.val : ℝ)/m - 1/(d+1 : ℝ)) atTop
      (𝓝 ((i.val : ℝ)/m)) := by
    simpa using (tendsto_const_nhds (x := (i.val : ℝ)/m)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro d
    have h : i.val * (d+1) < ((roundMode d i).val + 1)*m :=
      (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
    have h' : (i.val : ℝ) * (d+1 : ℝ) < ((roundMode d i).val + 1 : ℝ)*m := by exact_mod_cast h
    push_cast
    field_simp
    linarith
  · intro d
    have h : (roundMode d i).val * m ≤ i.val * (d+1) := Nat.div_mul_le_self _ _
    apply (div_le_div_iff₀ (by positivity) hm').mpr
    exact_mod_cast h

private lemma round_choi {m : ℕ} :
    Tendsto (fun d : ℕ => cutRight (roundMode (m := m) d) (choiMat (czGate (d+1)))) atTop
      (𝓝 (choiMat (czGate m))) := by
  have hu : ∀ (a b : Fin 2) (i : Fin m),
      Tendsto (fun d : ℕ => czGate (d+1) (a,roundMode d i) (b,roundMode d i)) atTop
        (𝓝 (czGate m (a,i) (b,i))) := by
    intro a b i
    by_cases h : a = b
    · subst b
      by_cases ha : a = 0
      · simp [czGate,diagUnitary,ha]
      · have he := ((tendsto_const_nhds (x := 2 * (Real.pi : ℂ) * Complex.I)).mul
          (roundMode_tends i).ofReal).cexp
        simpa [czGate,diagUnitary,ha,mul_div_assoc] using he
    · simp [czGate,diagUnitary,h]
  refine tendsto_pi_nhds.mpr fun ⟨⟨a,b⟩,⟨i,k⟩⟩ =>
    tendsto_pi_nhds.mpr fun ⟨⟨c,e⟩,⟨j,l⟩⟩ => ?_
  by_cases hi : i = k <;> by_cases hj : j = l
  · subst k; subst l
    simpa only [cutRight,choiMat,ketbra,vecOuter,choiVec,Matrix.of_apply, and_self,↓reduceIte]
      using (hu b a i).mul (hu e c j).star
  all_goals simp [cutRight,choiMat,ketbra,vecOuter,choiVec,czGate,diagUnitary,Matrix.diagonal_apply,
    hi,hj,eq_comm]

private lemma cz_decomp {d : ℕ} :
    ∃ (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (V : Fin 2 → Matrix (Fin d) (Fin d) ℂ),
      czGate d = controlledUnitary P V ∧ IsOrthogonalProjectors P ∧ ∀ i, IsUnitary (V i) := by
    let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun j =>
      Matrix.diagonal fun a => if a = j then 1 else 0
    let V : Fin 2 → Matrix (Fin d) (Fin d) ℂ := fun j =>
      Matrix.diagonal fun b => if j = 0 then 1 else omegaD d ^ b.val
    have hcz : czGate d = controlledUnitary P V := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [czGate, diagUnitary, controlledUnitary, Matrix.diagonal_apply, Matrix.sum_apply,
        Fin.sum_univ_two, kron, Matrix.of_apply, P, V]
      fin_cases a <;> fin_cases a' <;> by_cases hbb : b = b' <;>
        simp [hbb, omegaD, ← Complex.exp_nat_mul]; congr 1; ring
    exact ⟨P,V,hcz,
      ⟨fun j => by ext a a'; fin_cases j <;> fin_cases a <;> fin_cases a' <;> simp [P],
       fun j k => by
         ext a a'; fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases a' <;>
           simp [P, Matrix.mul_apply, Fin.sum_univ_two],
       by ext a a'; fin_cases a <;> fin_cases a' <;> simp [P]⟩,
      (fun j => by
        ext b b'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single b]
        · by_cases hbb : b = b'
          · subst hbb
            fin_cases j
            · simp
            · dsimp only
              simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, star_pow, ← mul_pow]
              rw [omegaD_star_mul_self, one_pow, Matrix.one_apply_eq]
          · simp [hbb]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ b) h)⟩

private lemma cz_feasible (d : ℕ) : Feasible (choiMat (czGate d)) := by
  obtain ⟨P,V,h,hp,hv⟩ := cz_decomp (d := d)
  rw [h]
  exact exists_lo_decomp_of_controlled P V hp hv

/-- For fixed m, all sufficiently large d achieve every strict lower bound at m. -/
theorem cz_eventual {m : ℕ} {u : ℝ} (hu : u < gammaLO (czGate m)) :
    ∀ᶠ d : ℕ in atTop, u < gammaLO (czGate (d+1)) := by
  have h := stable_bound (cz_feasible m) _
    (Eventually.of_forall fun d => (cut_monotone (roundMode (m := m) d) (cz_feasible (d+1))).1)
    round_choi hu
  filter_upwards [h] with d hd
  exact hd.trans_le (cut_monotone (roundMode (m := m) d) (cz_feasible (d+1))).2

def czValues : Set ℝ := {x | ∃ d : ℕ, 2 ≤ d ∧ x = gammaLO (czGate d)}

/-- Analytic part of Theorem 5(c), for any finite phase certificate. -/
theorem thm_cz_limit {n N m : ℕ} [NeZero N] {c : ℝ} (hc : PhaseCertificate n N m c) :
    Tendsto (fun d => gammaLO (czGate d)) atTop (𝓝 (sSup czValues)) ∧
    (3.207106 : ℝ) ≤ (5 + Real.sqrt 2) / 2 ∧ (5 + Real.sqrt 2) / 2 ≤ sSup czValues ∧
    sSup czValues ≤ 1 + 2*c := by
  have hne : czValues.Nonempty := ⟨_,2,le_rfl,rfl⟩
  have hb : ∀ x ∈ czValues, x ≤ 1 + 2*c := by
    rintro _ ⟨d,_,rfl⟩
    obtain ⟨P,V,h,hp,hv⟩ := cz_decomp (d := d)
    rw [h]
    exact (thm_phase_certificate hc P V hp hv).2
  have hbd : BddAbove czValues := ⟨_,hb⟩
  have hu : ∀ d, 2 ≤ d → gammaLO (czGate d) ≤ sSup czValues :=
    fun d hd => le_csSup hbd ⟨d,hd,rfl⟩
  refine ⟨?_,?_,?_,csSup_le hne hb⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    apply tendsto_order.2
    constructor
    · intro u h
      obtain ⟨x,⟨d,hd,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup hne h
      exact cz_eventual hlt
    · intro u h
      filter_upwards [eventually_ge_atTop 1] with d hd
      exact (hu (d+1) (by omega)).trans_lt h
  · have h : (1.414212 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  · have ht := tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < Real.sqrt 2 + 1 by linarith [Real.sqrt_pos.mpr zero_lt_two])
    have h0 : Tendsto (fun d : ℕ => (Real.sqrt 2 / 2) / ((Real.sqrt 2 + 1)^d + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun d => le_add_of_nonneg_right zero_le_one) ht)
    have hlim := (tendsto_const_nhds (x := (5 + Real.sqrt 2)/2)).sub h0
    rw [sub_zero] at hlim
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 3] with d hd
    simpa using (thm_czd_chebyshev (d := d+1) (by omega)).trans (hu (d+1) (by omega))

/-- Theorem 4(d), limiting benchmarks. -/
theorem thm_cz_extent_limits :
    Tendsto (fun d : ℕ => (2 * (d : ℝ)^2 - d) * Real.sin (Real.pi / (2*d)) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 2)) ∧
    3 * Real.pi ^ 2 / 8 ≤ liminf (fun d => xiHL (czGate d)) atTop := by
  let x := fun d : ℕ => Real.pi / (2*(d : ℝ))
  let f := fun d : ℕ => (d : ℝ) * Real.sin (x d)
  have h0 : Tendsto x atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have h1 : Tendsto f atTop (𝓝 (Real.pi/2)) := by
    have h := ((Real.continuous_sinc.tendsto 0).comp h0).const_mul (Real.pi/2)
    rw [Real.sinc_zero, mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with d hd
    simp only [Function.comp_apply, Real.sinc_of_ne_zero (show x d ≠ 0 by unfold x; positivity)]
    unfold f x
    field_simp
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun d : ℕ => (2 * (d : ℝ)^2 - d) * Real.sin (x d) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 2)) := by
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).sub hi).mul (h1.pow 2)
    rw [show (2 - 0 : ℝ) * (Real.pi/2)^2 = Real.pi ^ 2 / 2 by ring] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with d hd
    simp only [Function.comp_apply,f]
    field_simp
  refine ⟨hu,?_⟩
  have hl := (h1.pow 2).const_mul (3/2 : ℝ)
  rw [show (3/2 : ℝ) * (Real.pi/2)^2 = 3 * Real.pi ^ 2 / 8 by ring] at hl
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun d => xiHL (czGate d)) :=
    hu.isBoundedUnder_le.mono_le ((eventually_ge_atTop 2).mono fun _ hd => (thm_czd_extent_bounds hd).2)
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  apply le_liminf_of_le hb.isCobounded_flip
  filter_upwards [eventually_ge_atTop 2,hl.eventually (lt_mem_nhds ha)] with d hd h
  exact le_trans (le_of_lt h) (thm_czd_extent_bounds hd).1

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
