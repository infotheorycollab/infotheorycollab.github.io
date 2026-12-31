module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Comparison

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J : Type} [Fintype J] [DecidableEq J] {A B : Op J}

theorem fixed_zero (ht : A.trace = 1) (ht' : B.trace = 1) (s : ℝ) :
    0 ∈ fixedRates A B s := by
  refine ⟨1,one_pos,Unit,inferInstance,fun _ => 1,⟨fun _ => PosSemidef.one,by simp⟩,?_⟩
  have he (i : Bool) : (pair A B i).trace = 1 := by cases i <;> simp [pair,ht,ht']
  simp [blockCoeff,overlapCoeff,obs,trace_tensor,he,average]

theorem endpoint_overlap [Nonempty J] (hA : A.PosDef) (ht : A.trace = 1) (hB : B.PosDef)
    {E : Op J} (hE : E.PosSemidef) :
    overlapCoeff (binaryTilt 1) (fun i => obs (pair A B i) E) = obs A E := by
  have h₀ := obs_nonneg hA.posSemidef hE
  rcases h₀.eq_or_lt with h|h
  · rw [overlapCoeff,ite_eq_right (by intro hh; exact (ne_of_lt (hh true)) h),h]
  have hb : 0 < obs B E := by
    obtain ⟨r,hr,hb⟩ := spectral_floor hB
    have hc := tr_mono hE (state_contraction hA.posSemidef ht)
    have hu := tr_mono hE hb
    rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,trace_mul_comm] at hu
    rw [trace_mul_comm,Matrix.one_mul] at hc
    exact (mul_pos hr (h.trans_le hc)).trans_le hu
  rw [overlapCoeff,ite_eq_left (by intro i; cases i; exact hb; exact h)]
  simp [average,binaryTilt,pair,exp_log h]

theorem fixed_one [Nonempty J] (hA : A.PosDef) (hB : B.PosDef) (ht : A.trace = 1)
    (ht' : B.trace = 1) : IsLUB (fixedRates A B 1) (sandwichProfile A B 1) := by
  have he : sandwichProfile A B 1 = 0 := by
    simp [sandwichProfile,CFC.rpow_zero _ hB.posSemidef.nonneg,CFC.rpow_one _ hA.posSemidef.nonneg,ht]
  rw [he]
  refine ⟨?_,fun _ h => h (fixed_zero ht ht' _)⟩
  rintro R ⟨n,hn,Y,i,M,hM,h⟩
  let := i
  have ha : (tensor n A).trace = 1 := by rw [trace_tensor,ht,one_pow]
  have hx : blockCoeff (pair A B) n (binaryTilt 1) M = 1 := by
    have hy (j : Bool) : tensor n (pair A B j) = pair (tensor n A) (tensor n B) j := by
      cases j <;> rfl
    rw [blockCoeff]
    conv_rhs => rw [← (obs_law hM (tensor_pd (n := n) hA).posSemidef ha).2]
    exact sum_congr rfl fun y _ => by
      simp_rw [hy]
      exact endpoint_overlap (tensor_pd hA) ha (tensor_pd hB) (hM.1 y)
  rw [hx,one_le_exp_iff] at h
  by_contra! hh
  exact (mul_neg_of_neg_of_pos (by simpa : -(n:ℝ) < 0) hh).not_ge h

/-- The only external inputs are the fixed-order regularization
and strict comparison with Petz at orders strictly below one.
Mosonyi and Hiai (2023), Lemma III.10 and Remark III.12. -/
def renyiInput (A B : Op J) := ∀ s ∈ Set.Ico (1/2:ℝ) 1,
  IsLUB (fixedRates A B s) (sandwichProfile A B s) ∧ sandwichProfile A B s < petzProfile A B s

theorem faithful_dichotomy [Nonempty J] (hA : A.PosDef) (hB : B.PosDef)
    (ht : A.trace = 1) (ht' : B.trace = 1) (hAB : renyiInput A B) (hBA : renyiInput B A) :
    ∃ C E, IsGreatest (petzProfile A B '' Set.Icc (0:ℝ) 1) C ∧
      IsLUB (regularizedRates (pair A B)) E ∧ E < C ∧
      IsGreatest ((fun s => max (sandwichProfile A B s) (sandwichProfile B A s)) ''
        Set.Icc (1/2:ℝ) 1) E := by
  obtain ⟨t,ht₀,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (petz_continuous hA hB)
  let C := petzProfile A B t
  have hc : 0 < C := by
    have hh := hAB (1/2) (by constructor <;> norm_num)
    exact ((hh.1.1 (fixed_zero ht ht' _)).trans_lt hh.2).trans_le
      (hm (by constructor <;> norm_num))
  have hf {P Q : Op J} (hp : P.PosDef) (hq : Q.PosDef) (ht : P.trace = 1) (ht' : Q.trace = 1)
      (h : renyiInput P Q) (hu : ∀ s ∈ Set.Icc (0:ℝ) 1, petzProfile P Q s ≤ C)
      (s : ℝ) (hs : s ∈ Set.Icc (1/2:ℝ) 1) :
      IsLUB (fixedRates P Q s) (sandwichProfile P Q s) ∧ sandwichProfile P Q s < C := by
    rcases hs.2.eq_or_lt with rfl|he
    · exact ⟨fixed_one hp hq ht ht',by
        simpa [sandwichProfile,CFC.rpow_zero _ hq.posSemidef.nonneg,
          CFC.rpow_one _ hp.posSemidef.nonneg,ht] using hc⟩
    obtain ⟨h₁,h₂⟩ := h s ⟨hs.1,he⟩
    exact ⟨h₁,h₂.trans_le (hu s ⟨by linarith [hs.1],hs.2⟩)⟩
  have h₁ := hf hA hB ht ht' hAB (fun _ hs => hm hs)
  have h₂ := hf hB hA ht' ht hBA (by
    intro s hs
    have he : petzProfile B A s = petzProfile A B (1-s) := by
      rw [petzProfile,petzProfile,sub_sub_cancel,trace_mul_comm]
    exact he.le.trans (hm ⟨by linarith [hs.2],by linarith [hs.1]⟩))
  obtain ⟨E,hE⟩ := binary_regularization (fun s hs => (h₁ s hs).1) (fun s hs => (h₂ s hs).1)
    ((sandwich_continuous hA hB).sup (sandwich_continuous hB hA))
    (fun s hs => ⟨(h₁ s hs).2,(h₂ s hs).2⟩)
  refine ⟨C,E,⟨⟨t,ht₀,rfl⟩,?_⟩,hE⟩
  rintro _ ⟨s,hs,rfl⟩
  exact hm hs

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
