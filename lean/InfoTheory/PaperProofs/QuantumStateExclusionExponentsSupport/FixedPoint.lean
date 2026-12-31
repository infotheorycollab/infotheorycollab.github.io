module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Envelopes

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real Filter Topology
variable {J X : Type} [Fintype J] [Fintype X]
variable {P q : J → ℝ} {L : X → J → ℝ} {R S : ℝ}

/-- The printed primal inequality in disjunctive form. -/
def primal (P : J → ℝ) (L : X → J → ℝ) (R : ℝ) :=
  ∀ q, law q → supported q P → R ≤ divergence q P ∨
    ∃ x, F P (L x) R + penalty q (L x) R ≤ divergence q P

def safe (P : J → ℝ) (L : X → J → ℝ) (R : ℝ) :=
  ∀ q, law q → supported q P → R ≤ divergence q P ∨
    ∃ x, supported q (L x) →
      R + F P (L x) R + average q (fun j => log (L x j)) ≤ divergence q P

omit [Fintype X] in
theorem safe_iff (hp : law P) : safe P L R ↔ primal P L R := by
  unfold safe primal
  refine forall_congr' fun q => forall_congr' fun hq => forall_congr' fun hs =>
    or_congr Iff.rfl (exists_congr fun x => ?_)
  have he := F_le hp hq hs (L x) R
  by_cases hu : supported q (L x)
  · rw [penalty,ite_eq_left hu] at he ⊢
    simp only [average,hu,true_implies]
    rcases le_total (R + ∑ j, q j * log (L x j)) 0 with hh|hh
    · rw [max_eq_left hh] at he ⊢
      constructor <;> intro <;> linarith
    · rw [max_eq_right hh]
      constructor <;> intro <;> linarith
  · rw [penalty,ite_eq_right hu] at he ⊢
    simp [hu] at he ⊢
    exact he

def costs (P : J → ℝ) (L : X → J → ℝ) (R : ℝ) (i : Option X) (j : J) :=
  i.elim 0 (fun x => -F P (L x) R - log (L x j))

def gamma (P : J → ℝ) (L : X → J → ℝ) (R : ℝ) :=
  saddleValue (masked P L) (costs P L R)

omit [Fintype X] in
theorem cost_average (hq : law q) (P : J → ℝ) (L : X → J → ℝ) (R : ℝ) (x : X) :
    average q (costs P L R (some x)) =
    -F P (L x) R - average q (fun j => log (L x j)) := by
  simp [average,costs,mul_sub,sum_sub_distrib,← sum_mul,hq.2]

theorem gamma_iff (hp : law P) (h : commonLetter P L) :
    R ≤ gamma P L S ↔ ∀ q, law q → supported q P → (∀ x, supported q (L x)) →
      R ≤ divergence q P ∨ ∃ x, R + F P (L x) S + average q (fun j => log (L x j)) ≤ divergence q P := by
  rw [gamma,saddle_iff (masked_nonneg hp L) (masked_pos hp h)]
  simp only [supported_masked,and_imp]
  refine forall_congr' fun q => forall_congr' fun hq => forall_congr' fun _ =>
    forall_congr' fun hu => ?_
  rw [divergence_masked hq hu]
  constructor
  · rintro ⟨_|x,hx⟩
    · left; simpa [average,costs] using hx
    · right; rw [cost_average hq] at hx; exact ⟨x,by linarith⟩
  · rintro (hh|⟨x,hh⟩)
    · exact ⟨none,by simpa [average,costs] using hh⟩
    · exact ⟨some x,by rw [cost_average hq]; linarith⟩

theorem gamma_safe (hp : law P) (h : commonLetter P L) : safe P L R ↔ R ≤ gamma P L R := by
  rw [gamma_iff hp h]
  constructor
  · intro hs q hq hu hv
    exact (hs q hq hu).imp_right (fun ⟨x,hx⟩ => ⟨x,hx (hv x)⟩)
  · intro hs q hq hu
    by_cases hv : ∀ x, supported q (L x)
    · exact (hs q hq hu hv).imp_right (fun ⟨x,hx⟩ => ⟨x,fun _ => hx⟩)
    · obtain ⟨x,hx⟩ := not_forall.mp hv
      exact Or.inr ⟨x,fun hx' => (hx hx').elim⟩

omit [Fintype X] in
theorem safe_all (h : ¬commonLetter P L) (R : ℝ) : safe P L R := by
  intro q hq hs
  obtain ⟨j,hj⟩ : ∃ j, 0 < q j := by
    by_contra! he
    have ht := sum_nonpos (s := univ) (fun j _ => he j)
    linarith [hq.2]
  obtain ⟨x,hx⟩ := not_forall.mp (show ¬ ∀ x, supported q (L x) from
    fun hv => h ⟨j,hs j hj,fun x => hv x j hj⟩)
  exact Or.inr ⟨x,fun hx' => (hx hx').elim⟩

theorem gamma_shift (hp : law P) (h : commonLetter P L) (hrs : R ≤ S) :
    gamma P L S ≤ gamma P L R ∧ gamma P L R ≤ gamma P L S + (S-R) := by
  constructor
  · apply (gamma_iff hp h).mpr
    intro q hq hu hv
    have hh := (gamma_iff hp h (R := gamma P L S) (S := S)).mp le_rfl q hq hu hv
    exact hh.imp_right fun ⟨x,hx⟩ => ⟨x,by linarith [(F_shift hp (L x) hrs).1]⟩
  · rw [← sub_le_iff_le_add]
    apply (gamma_iff hp h).mpr
    intro q hq hu hv
    have hh := (gamma_iff hp h (R := gamma P L R) (S := R)).mp le_rfl q hq hu hv
    exact hh.imp (fun hh => by linarith) fun ⟨x,hx⟩ => ⟨x,by linarith [(F_shift hp (L x) hrs).2]⟩

theorem gamma_continuous (hp : law P) (h : commonLetter P L) : Continuous (gamma P L) := by
  suffices LipschitzWith 1 (gamma P L) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro R S
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total R S with he|he
  · obtain ⟨h₁,h₂⟩ := gamma_shift hp h he
    rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonpos (sub_nonpos.mpr he)]
    linarith
  · obtain ⟨h₁,h₂⟩ := gamma_shift hp h he
    rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonneg (sub_nonneg.mpr he)]
    linarith

theorem fixed_point (hp : law P) (h : commonLetter P L) :
    ∃ E : ℝ, 0 ≤ E ∧ gamma P L E = E ∧
      (∀ R, gamma P L R = R → R = E) ∧
      IsGreatest {R | 0 ≤ R ∧ primal P L R} E := by
  have h0 : 0 ≤ gamma P L 0 := (gamma_iff hp h).mpr fun _ hq hu _ =>
    Or.inl (divergence_nonneg hp hq hu)
  have h₁ := (gamma_shift hp h h0).1
  obtain ⟨E,he,hh⟩ := intermediate_value_Icc' h0
    ((gamma_continuous hp h).sub continuous_id).continuousOn
    (show (0:ℝ) ∈ Set.Icc (gamma P L (gamma P L 0) - gamma P L 0) (gamma P L 0 - 0)
      from ⟨sub_nonpos.mpr h₁,sub_nonneg.mpr h0⟩)
  have hf : gamma P L E = E := sub_eq_zero.mp hh
  have hu R (hR : R ≤ gamma P L R) : R ≤ E := by
    by_contra! hk
    linarith [(gamma_shift hp h hk.le).1]
  refine ⟨E,he.1,hf,fun R hR => ?_,⟨⟨he.1,(safe_iff hp).mp
    ((gamma_safe hp h).mpr hf.ge)⟩,fun R hR => hu R ((gamma_safe hp h).mp
      ((safe_iff hp).mpr hR.2))⟩⟩
  have hle := hu R hR.ge
  linarith [(gamma_shift hp h hle).1]

theorem unbounded_iff (hp : law P) :
    ¬BddAbove {R | 0 ≤ R ∧ primal P L R} ↔ ¬commonLetter P L := by
  constructor
  · intro hu h
    obtain ⟨_,_,_,_,hh⟩ := fixed_point hp h
    exact hu hh.bddAbove
  · rintro h ⟨c,hc⟩
    have hh := hc (show |c|+1 ∈ {R | 0 ≤ R ∧ primal P L R} from
      ⟨by positivity,(safe_iff hp).mp (safe_all h _)⟩)
    linarith [le_abs_self c]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
