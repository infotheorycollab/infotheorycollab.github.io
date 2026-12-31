module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Smoothing

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}

theorem adj_inverse_equal (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hμ : 0 < μ)
    (he : Q (shifted (adjusted A a μ) 1)⁻¹ a = Q (shifted A 1)⁻¹ a) :
    Commute (ket a) A := by
  let R := shifted A 1
  let S := shifted (adjusted A a μ) 1
  have hr : R.PosDef := shifted_pd hA zero_le_one
  have hs : S.PosDef := shifted_pd (adj_pd ha hμ.le hA) zero_le_one
  have hk := Matrix.le_iff.mp (inverse_antitone hr hs (by unfold R S shifted; exact add_le_add_left (adj_ge ha hμ.le A) _))
  have hz : (R⁻¹ - S⁻¹) *ᵥ a = 0 := hk.dotProduct_mulVec_zero_iff.mp (by
    rw [sub_mulVec,dotProduct_sub,← quad,← quad,quad_real hr.inv.posSemidef,
      quad_real hs.inv.posSemidef,show Q S⁻¹ a = Q R⁻¹ a from he,sub_self])
  rw [sub_mulVec,sub_eq_zero] at hz
  have he' : S - R = (μ:ℂ) • perp a := by unfold S R shifted adjusted; abel
  have hv : (S-R) *ᵥ (R⁻¹ *ᵥ a) = 0 := by
    rw [sub_mulVec,inverse_apply hr,hz,inverse_apply hs,sub_self]
  rw [he',smul_mulVec,smul_eq_zero] at hv
  have hp := hv.resolve_left (by exact_mod_cast hμ.ne')
  rw [perp,sub_mulVec,one_mulVec,ket_act,sub_eq_zero] at hp
  change R⁻¹ *ᵥ a = quad R⁻¹ a • a at hp
  have hh : star a ᵥ* R⁻¹ = quad R⁻¹ a • star a := by
    have ht := congrArg star hp
    rwa [star_mulVec,hr.inv.isHermitian.eq,star_smul,quad_real hr.inv.posSemidef,Complex.star_def,
      Complex.conj_ofReal,← quad_real hr.inv.posSemidef] at ht
  have hc : Commute (ket a) R := (commute_inv_iff hr).mp (by
    change ket a * R⁻¹ = R⁻¹ * ket a
    rw [ket,vecMulVec_mul,mul_vecMulVec,hp,hh,vecMulVec_smul,smul_vecMulVec])
  simpa [Commute,SemiconjBy,R,shifted,Matrix.mul_add,Matrix.add_mul] using hc

theorem log_comparison (D : Spectral A) (B : Spectral (adjusted A a μ))
    (ha : star a ⬝ᵥ a = 1) (hA : A.PosDef) (hμ : 0 < μ)
    (hd : ∀ j, 0 < D.s j) (hb : ∀ j, 0 < B.s j) :
    Q B.hamiltonian a ≤ Q D.hamiltonian a ∧
      (Q B.hamiltonian a = Q D.hamiltonian a → Commute (ket a) A) := by
  rw [B.log_mean,D.log_mean]
  have hh := logMean_compare (B.weights_law ha) (D.weights_law ha) hb hd (fun t ht => by
    rw [← B.inverse_mean hb a ht,← D.inverse_mean hd a ht]
    exact Q_mono (inverse_antitone (shifted_pd hA ht) (shifted_pd (adj_pd ha hμ.le hA) ht)
      (by unfold shifted; exact add_le_add_left (adj_ge ha hμ.le A) _)) a)
  refine ⟨hh.1,fun he => adj_inverse_equal ha hA hμ ?_⟩
  rw [B.inverse_mean hb a zero_le_one,D.inverse_mean hd a zero_le_one]
  exact hh.2 he

def information (A : Op J) (a : J → ℂ) (M : X → Op J) :=
  divergence (fun x => Q (M x) a) (obs A ∘ M)

theorem information_log (A : Op J) (a : J → ℂ) (M : X → Op J) (hM : M ∈ fullPOVM X J)
    (hq : ∀ x, 0 < Q (M x) a → 0 < obs A (M x)) :
    information A a M = -logMean (fun x => Q (M x) a)
      (fun x => ratio (Q (M x) a) (obs A (M x))) 0 := by
  simp only [information,divergence,Function.comp_apply,logMean,add_zero,← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (Q_nonneg (hM.1 x) a).eq_or_lt with h|h
  · simp [← h]
  rw [ratio,ite_eq_left h,log_div (hq x h).ne' h.ne']
  ring

theorem measured_adjusted (B : Spectral (adjusted A a μ)) (ha : star a ⬝ᵥ a = 1)
    (hA : A.PosDef) (hμ : 0 < μ) (h : (μ:ℂ) • (1:Op J) ≤ A)
    (hb : ∀ j, 0 < B.s j) (hM : M ∈ fullPOVM X J) :
    information A a M ≤ Q B.hamiltonian a := by
  have hq x (hp : 0 < Q (M x) a) : 0 < obs A (M x) :=
    (mul_pos hμ hp).trans_le (likelihood_floor ha hμ.le h (hM.1 x))
  rw [information_log _ _ _ hM hq,B.log_mean]
  refine (logMean_compare (measured_pure_law hM ha) (B.weights_law ha) (fun x => ratio_pos (hq x)) hb ?_).1
  intro t ht
  rw [← B.inverse_mean hb a ht]
  exact (sum_le_sum (fun x _ => optimized_ratio (Q_nonneg (hM.1 x) a) (hq x) ht)).trans
    (quadratic_observed hM ha hA hμ.le h ht _)

def scores (A : Op J) (a : J → ℂ) :=
  {r : ℝ | ∃ (Y : Type) (i : Fintype Y), letI := i; ∃ N : Y → Op J, N ∈ fullPOVM Y J ∧ information A a N = r}

def measured (A : Op J) (a : J → ℂ) := sSup (scores A a)

theorem score_zero (ha : star a ⬝ᵥ a = 1) (ht : A.trace = 1) : 0 ∈ scores A a := by
  refine ⟨Unit,inferInstance,fun _ => 1,⟨fun _ => PosSemidef.one,by simp⟩,?_⟩
  simp [information,divergence,Q,quad,ha,obs,ht]

theorem measured_strict (D : Spectral A) (ha : star a ⬝ᵥ a = 1)
    (hA : A.PosDef) (ht : A.trace = 1) (hd : ∀ j, 0 < D.s j) :
    0 ≤ measured A a ∧ measured A a ≤ Q D.hamiltonian a ∧
      (¬ Commute (ket a) A → measured A a < Q D.hamiltonian a) := by
  let := anchor_nonempty ha
  obtain ⟨μ,hμ,h⟩ := spectral_floor hA
  let B := spectral (adj_pd ha hμ.le hA).posSemidef
  have hb : ∀ j, 0 < B.s j := (adj_pd ha hμ.le hA).eigenvalues_pos
  have hu : ∀ r ∈ scores A a, r ≤ Q B.hamiltonian a := by
    rintro r ⟨Y,i,N,hn,rfl⟩
    let := i
    exact measured_adjusted B ha hA hμ h hb hn
  have hk : measured A a ≤ Q B.hamiltonian a := csSup_le ⟨0,score_zero ha ht⟩ hu
  obtain ⟨hle,he⟩ := log_comparison D B ha hA hμ hd hb
  exact ⟨le_csSup ⟨_,hu⟩ (score_zero ha ht),hk.trans hle,
    fun hnc => hk.trans_lt (lt_of_le_of_ne hle (mt he hnc))⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
