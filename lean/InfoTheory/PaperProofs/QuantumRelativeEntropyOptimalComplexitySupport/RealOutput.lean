import Mathlib.MeasureTheory.Function.Floor
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.BasisAlignment
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Minimax

/-! Restrict arbitrary real-valued POVMs to a finite output alphabet.
Only the finite additivity consequences of countable additivity are used. -/
noncomputable section
open Matrix Finset Real InfoTheory MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker Classical
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Recovery (Op Hist power)
open Product Spectral Fresh Adaptive Simulate Observation Program
variable {D d m : ℕ} {κ ε B : ℝ}

def band (κ : ℝ) := √(4 / exp 1 ^ 2 + log (exp 1 + κ)^2)

theorem entropy_bound (A C : DensityMatrix D) (hk : 0 ≤ κ)
    (h : A.mat ≤ (κ:ℂ) • C.mat) : |entropyD A C| ≤ band κ := by
  let L := stateLog A-stateLog C
  let u := entropyD A C
  let H := L-(u:ℂ) • (1:Mat D)
  have hh : H.IsHermitian :=
    by
      unfold H L Matrix.IsHermitian
      simp [(stateLog_herm A).eq,(stateLog_herm C).eq]
  have ht := Matrix.posSemidef_conjTranspose_mul_self H
  rw [hh.eq] at ht
  have hv := Observation.expectation_nonneg A.posSemidef.nonneg ht
  have hu : (A.mat*L).trace.re=u := rfl
  have hw := (varentropy A C hk h).2
  change (A.mat*L^2).trace.re ≤ _ at hw
  rw [sq] at hw
  unfold H at hv
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul,
    A.trace_one,Complex.one_re,hu] at hv
  change |u| ≤ _
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith only [hv,hw])

structure RealPOVM (I : Type) [Fintype I] [DecidableEq I] where
  op : Set ℝ → Op I
  pos : ∀ A, MeasurableSet A → (op A).PosSemidef
  one : op Set.univ=1
  zero : op ∅=0
  add : ∀ A C, MeasurableSet A → MeasurableSet C → Disjoint A C →
    op (A ∪ C)=op A+op C

variable {I : Type} [Fintype I] [DecidableEq I]

lemma RealPOVM.mono (P : RealPOVM I) {A C : Set ℝ} (ha : MeasurableSet A)
    (hc : MeasurableSet C) (h : A ⊆ C) : P.op A ≤ P.op C := by
  have he := P.add A (C \ A) ha (hc.diff ha) Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel h] at he
  exact (le_add_of_nonneg_right (P.pos _ (hc.diff ha)).nonneg).trans_eq he.symm

lemma RealPOVM.cells (P : RealPOVM I) {J : Type} [Fintype J] [DecidableEq J]
    (f : ℝ → J) (hf : ∀ i, MeasurableSet {x | f x=i}) (s : Finset J) :
    P.op {x | f x ∈ s} = ∑ i ∈ s, P.op {x | f x=i} ∧ MeasurableSet {x | f x ∈ s} := by
  induction s using Finset.induction_on with
  | empty => simp [P.zero]
  | @insert i s hi ih =>
    have he : {x | f x ∈ insert i s} = {x | f x=i} ∪ {x | f x ∈ s} := by ext;simp
    have hd : Disjoint {x | f x=i} {x | f x ∈ s} := by
      rw [Set.disjoint_left]
      intro x hx hy
      exact hi ((show f x=i from hx) ▸ (show f x ∈ s from hy))
    rw [he, P.add _ _ (hf i) ih.2 hd,ih.1,sum_insert hi]
    exact ⟨rfl,(hf i).union ih.2⟩

def bins (B ε : ℝ) := ⌈(2*B+2*ε)/ε⌉₊
def bin (B ε x : ℝ) : Fin (bins B ε+1) :=
  ⟨min ⌊(x+B+ε)/ε⌋₊ (bins B ε), Nat.lt_succ_of_le (min_le_right _ _)⟩
def read (B ε : ℝ) (i : Fin (bins B ε+1)) := (i.val:ℝ)*ε-B-ε

lemma cell_meas (B ε : ℝ) (i : Fin (bins B ε+1)) :
    MeasurableSet {x | bin B ε x=i} := by
  have hm : Measurable (fun x : ℝ => min ⌊(x+B+ε)/ε⌋₊ (bins B ε)) :=
    (Measurable.nat_floor (by fun_prop)).min measurable_const
  simp only [← Fin.val_inj,bin]
  exact measurableSet_eq_fun hm measurable_const

lemma read_good (he : 0 < ε) {u x : ℝ} (hu : |u| ≤ B)
    (hx : x ∈ Set.Icc (u-ε) (u+ε)) :
    |read B ε (bin B ε x)-u| ≤ 2*ε := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have h₁ : 0 ≤ (x+B+ε)/ε := div_nonneg (by linarith [hx.1]) he.le
  have h₂ : (x+B+ε)/ε ≤ (2*B+2*ε)/ε :=
    div_le_div_of_nonneg_right (by linarith [hx.2]) he.le
  have h₃ : ⌊(x+B+ε)/ε⌋₊ ≤ bins B ε :=
    (Nat.floor_mono h₂).trans (Nat.floor_le_ceil _)
  unfold read bin
  simp only [min_eq_left h₃]
  have hl := (le_div_iff₀ he).mp (Nat.floor_le h₁)
  have hr := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one ((x+B+ε)/ε))
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem finite_output (P : RealPOVM I) (he : 0 < ε) (B : ℝ) :
    ∃ M : Fin (bins B ε+1) → Op I, (∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1 ∧
      ∀ (T : Op I), T.PosSemidef → ∀ u, |u| ≤ B →
        ((P.op ((Set.Icc (u-ε) (u+ε))ᶜ))*T).trace.re ≤ 1/3 →
        (∑ i, if 2*ε < |read B ε i-u| then (M i*T).trace.re else 0) ≤ 1/3 := by
  let f := bin B ε
  refine ⟨fun i => P.op {x | f x=i},fun i => P.pos _ (cell_meas _ _ _),?_,?_⟩
  · simpa [f,P.one] using (P.cells f (cell_meas _ _) univ).1.symm
  intro T hT u hu hs
  let s := univ.filter fun i => 2*ε < |read B ε i-u|
  have hc := P.cells f (cell_meas _ _) s
  have hu' : {x | f x ∈ s} ⊆ (Set.Icc (u-ε) (u+ε))ᶜ := by
    intro x hx he'
    change f x ∈ s at hx
    have hm := (mem_filter.mp hx).2
    exact (not_lt_of_ge (read_good he hu he')) hm
  have hw := P.mono hc.2 measurableSet_Icc.compl hu'
  have hv := Observation.expectation_nonneg (sub_nonneg.mpr hw) hT
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re,hc.1,Matrix.sum_mul,trace_sum,Complex.re_sum] at hv
  rw [← sum_filter]
  exact le_trans (sub_nonneg.mp hv) hs

theorem all_outputs {p : ℝ} (hf : FixedFloor d B κ (2*ε) p) (hd : 0 < d) (h : d+1 ≤ D)
    (hp : B ∈ Set.Icc (0:ℝ) 1) (he : 0 < ε) (hk : 0 ≤ κ)
    (P : RealPOVM (Hist m (Fin D × Fin D)))
    (success : ∀ A C : DensityMatrix D, A.mat.rank ≤ d+1 → C.mat.rank ≤ d+1 →
      A.mat ≤ (κ:ℂ) • C.mat →
      (P.op ((Set.Icc (entropyD A C-ε) (entropyD A C+ε))ᶜ) *
        power m (A.mat ⊗ₖ C.mat)).trace.re ≤ 1/3) : p ≤ m := by
  obtain ⟨M,hM,hs,hout⟩ := finite_output P he (band κ)
  refine copies hf hd h hp M (read (band κ) ε) hM hs ?_
  intro A C hA hC hAC
  exact hout _ (power_pos (A.posSemidef.kronecker C.posSemidef) _) _
    (entropy_bound A C hk hAC) (success A C hA hC hAC)
omit [Fintype I] [DecidableEq I] in
lemma run_laws {J H : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    {F : Op H → Op (J × H) → Op (J × H)} (hr : Run J H m F) (P : Op H) :
    Monotone (F P) ∧ ∀ (s : Finset I) (M : I → Op (J × H)),
      F P (∑ i ∈ s, M i)=∑ i ∈ s, F P (M i) := by
  have conj (U : Op (J × H)) : Monotone (fun X => Uᴴ*X*U) := by
    intro X Y h
    rw [← sub_nonneg] at h ⊢
    simp only [← Matrix.sub_mul,← Matrix.mul_sub]
    exact (h.posSemidef.conjTranspose_mul_mul_same _).nonneg
  induction hr with
  | start => exact ⟨monotone_id,fun _ _ => rfl⟩
  | step K _ _ ih =>
    refine ⟨fun _ _ h => ih.1 <| sum_le_sum fun i _ => conj (K i) h,?_⟩
    intro s M
    simp only [pull,Matrix.mul_sum,Matrix.sum_mul]
    rw [Finset.sum_comm,ih.2]
  | query T _ _ ih =>
    refine ⟨fun _ _ h => ih.1 (conj _ h),?_⟩
    intro s M
    simp only [Matrix.mul_sum,Matrix.sum_mul,ih.2]

theorem query_outputs {p : ℝ} (hf : FixedFloor d B κ (2*ε) p)
    (h : d+1 ≤ D+1) (he : 0 < ε) (hk : 0 ≤ κ)
    {Q : ℕ} {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {F : Op (Aux (Fin (D+1)) (Fin (D+1))) → Work J (Fin (D+1)) (Fin (D+1)) →
      Work J (Fin (D+1)) (Fin (D+1))}
    (hr : Run J (Aux (Fin (D+1)) (Fin (D+1))) Q F)
    (T : Work J (Fin (D+1)) (Fin (D+1))) (hT : T.PosSemidef) (hT1 : T.trace=1)
    (M : RealPOVM (J × Aux (Fin (D+1)) (Fin (D+1))))
    (success : ∀ A C : DensityMatrix (D+1), A.mat=Ambient.incl h * fixed d B * (Ambient.incl h)ᴴ →
      C.mat.rank ≤ d+1 → A.mat ≤ (κ:ℂ) • C.mat →
      ∀ P : Op (Aux (Fin (D+1)) (Fin (D+1))),
        validReflection (0 : Fin (D+1)) (0 : Fin (D+1)) C.mat P →
        (F P (M.op ((Set.Icc (entropyD A C-ε) (entropyD A C+ε))ᶜ)) * T).trace.re ≤ 1/3) :
    √(p/(41*24*(4*Real.pi^2+1))) ≤ Q := by
  let f := bin (band κ) ε
  refine queries hf h hr T hT hT1 (fun i => M.op {x | f x=i}) (read (band κ) ε)
    (fun i => M.pos _ (cell_meas _ _ _)) ?_ ?_
  · simpa [f,M.one] using (M.cells f (cell_meas _ _) univ).1.symm
  intro A C hA hC hAC P hP
  let u := entropyD A C
  let s := univ.filter fun i => 2*ε < |read (band κ) ε i-u|
  have hc := M.cells f (cell_meas _ _) s
  have hu' : {x | f x ∈ s} ⊆ (Set.Icc (u-ε) (u+ε))ᶜ := by
    intro x hx he'
    change f x ∈ s at hx
    have hm := (mem_filter.mp hx).2
    exact (not_lt_of_ge (read_good he (entropy_bound A C hk hAC) he')) hm
  obtain ⟨hm,hs⟩ := run_laws (I:=Fin (bins (band κ) ε+1)) hr P
  have hw := hm (M.mono hc.2 measurableSet_Icc.compl hu')
  have hv := Observation.expectation_nonneg (sub_nonneg.mpr hw) hT
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re,hc.1,hs,Matrix.sum_mul,trace_sum,Complex.re_sum] at hv
  rw [← sum_filter]
  exact le_trans (sub_nonneg.mp hv) (success A C hA hC hAC P hP)
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
