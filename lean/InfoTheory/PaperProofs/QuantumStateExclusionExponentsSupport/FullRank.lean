module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Interior

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ε η θ t u v : ℝ}
variable {p : Option Bool → ℝ}


theorem reflected_noncommuting (ε x z : ℝ) (hz : 0 < 1/2-ε) (hx : 0 < x) (hn : z < 0) :
    ¬ Commute (noisy ε) (meridian (1/2) x z) ∧
    ¬ Commute (noisy ε) (meridian (1/2) (-x) z) ∧
    ¬ Commute (meridian (1/2) x z) (meridian (1/2) (-x) z) := by
  have hh (c x z d y w : ℝ) (h : Commute (meridian c x z) (meridian d y w)) :
      y*z = x*w := by
    have h' := congrArg (fun B : Op (Fin 2) => B 0 1) h.eq
    simp [Matrix.mul_apply,Fin.sum_univ_two,meridian] at h'
    apply Complex.ofReal_injective
    push_cast
    linear_combination h' / 2
  have he : noisy ε = meridian (1/2) 0 (1/2-ε) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [noisy,diagR,pairValues,meridian]; ring
  rw [he]
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  all_goals have hk := hh _ _ _ _ _ _ h
  · rw [zero_mul] at hk
    exact (mul_pos hx hz).ne' hk
  · rw [zero_mul] at hk
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hx) hz).ne hk
  · have h1 := mul_neg_of_pos_of_neg hx hn
    have h2 := mul_pos_of_neg_of_neg (neg_neg_of_pos hx) hn
    exact (h1.trans h2).ne hk.symm

theorem south_states (hε : ε ∈ Set.Ioo (0:ℝ) (1/2)) (hη : η ∈ Set.Ioo (0:ℝ) 1)
    (hc : cos θ < 0) (hs : 0 < sin θ) :
    (∀ i, (southFamily ε η θ i).PosDef ∧ (southFamily ε η θ i).trace = 1) ∧
    ¬ Commute (noisy ε) (polar η θ) ∧ ¬ Commute (noisy ε) (polar η (-θ)) ∧
    ¬ Commute (polar η θ) (polar η (-θ)) := by
  have hx := mul_pos (half_pos hη.1) hs
  have hz := sub_pos.mpr hε.2
  have hy := mul_neg_of_pos_of_neg (half_pos hη.1) hc
  constructor
  · rintro (_|(_|_))
    · exact ⟨noisy_pos ⟨hε.1,by linarith [hε.2]⟩,noisy_trace ε⟩
    all_goals exact ⟨polar_pd hη _,polar_trace _ _⟩
  simp only [polar, sin_neg, cos_neg, mul_neg]
  exact reflected_noncommuting _ _ _ hz hx hy

theorem south_converse (hε : ε ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioo (0:ℝ) 1)
    (hc : cos θ ≤ 0) (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1) :
    limsup (rate (errorProb (southFamily ε η θ) p)) atTop ≤
      baseline η + artanh (-η*cos θ) - log (1-ε) := by
  have hh (i : Bool) : (polarFamily η θ i).PosDef := by cases i <;> exact polar_pd hη _
  have ht (i : Bool) : (polarFamily η θ i).trace = 1 := by cases i <;> exact polar_trace _ _
  have he (i : Bool) : southFamily ε η θ (some i) = polarFamily η θ i := by cases i <;> rfl
  have hl (i : Option Bool) : ((1-ε:ℝ):ℂ) • anchored north (polarFamily η θ) i ≤ southFamily ε η θ i := by
    cases i
    · change ((1-ε:ℝ):ℂ) • ket north ≤ noisy ε
      rw [Matrix.le_iff]
      have hh : noisy ε - ((1-ε:ℝ):ℂ) • ket north = diagR (pairValues 0 ε) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.sub_apply,Matrix.smul_apply,ket,vecMulVec_apply,Pi.star_apply] <;>
          simp [north,noisy,diagR,pairValues]
      rw [hh]
      apply diag_positive
      intro j; fin_cases j <;> simp [pairValues,hε.1.le]
    · rename_i i
      rw [he,anchored,Matrix.le_iff]
      simpa [Complex.ofReal_sub,sub_smul] using
        (hh i).posSemidef.smul (Complex.zero_le_real.mpr hε.1.le)
  have hb (i : Bool) : polarFamily η θ i ≤ 1 := state_contraction (hh i).posSemidef (ht i)
  rw [sub_eq_add_neg,← Real.log_inv]
  apply domination_converse north (fun i => (hh i).posSemidef) (sub_pos.mpr hε.2) hl _ _ hp
    (polar_south hη hc ⟨one_pos,le_rfl⟩ (fun _ => ⟨one_pos,le_rfl⟩))
  · exact Eventually.of_forall fun n => (mul_pos (by simp; norm_num)
      (harmonic_pos hh north_unit n)).trans_le (harmonic_lower_bound hh hb north_unit n)
  · rintro (_|i)
    · exact (noisy_pos hε).posSemidef
    rw [he]; exact (hh i).posSemidef
  · rintro (_|i)
    · exact noisy_trace _
    rw [he]; exact ht i

theorem interior_separation (hε : ε ∈ Set.Ioo (0:ℝ) (1/2)) (hη : η ∈ Set.Ioo (0:ℝ) 1)
    (hc : cos θ < 0) (hs : 0 < sin θ) (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hu : 0 < upperSlope ε η θ) (hl : 0 < lowerSlope ε η θ)
    (ht : interiorPoint ε η θ ∈ Set.Ioo (0:ℝ) 1)
    (h₁ : baseline η + artanh (-η*cos θ) - log (1-ε) ≤ 3.335490)
    (h₂ : 3.672654 ≤ -log (exp (firstLog ε η θ (interiorPoint ε η θ)) +
        exp (secondLog ε η θ (interiorPoint ε η θ)))) :
    limsup (rate (errorProb (southFamily ε η θ) p)) atTop ≤ 3.335490 ∧
    3.672654 ≤ southLE ε η θ ∧
    ∃ s, law s ∧ (∀ i, 0 < s i) ∧ southLE ε η θ = southProfile ε η θ s ∧
      ∀ q, law q → q ≠ s → southProfile ε η θ q < southProfile ε η θ s := by
  have he := (south_converse ⟨hε.1,by linarith [hε.2]⟩ hη hc.le hp).trans h₁
  have hx : 0 < artanh η := by
    simpa using Real.artanh_lt_artanh (by norm_num : (-1:ℝ) < 0) hη.2 hη.1
  exact ⟨he,h₂.trans (southLE_lower ε η θ ⟨ht.1.le,ht.2.le⟩),
    _,interior_unique hu hl ht (mul_pos hx hs).ne'⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
