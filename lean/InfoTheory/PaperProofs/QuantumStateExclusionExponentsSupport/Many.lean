module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Joint

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [Nonempty X]
variable {a : J → ℂ} {P : J → ℝ} {L : X → J → ℝ} {R S ε : ℝ}

theorem classicalHM_rate (hp : law P) (hl : ∀ x j, 0 < L x j) :
    Tendsto (rate (classicalHM P L)) atTop (𝓝 (jointValue P L)) := by
  apply rate_of_exponentials
  · intro R hr
    have hs : ∀ x, supported P (L x) := fun x j _ => hl x j
    obtain ⟨s,hs',he⟩ := (joint_dual hp (common_full hs hp)).1
    dsimp only at he
    rw [product_partition,full_mask hs hp] at he
    have hz := partition_pos hp.1 (by rw [hp.2]; norm_num) (blend (jointCost L) s) 1
    exact Eventually.of_forall fun n => by
      apply (classicalHM_upper hp hl hs' n).trans
      rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_pow]
      linarith only [mul_le_mul_of_nonneg_left (hr.trans_eq he.symm).le
        (Nat.cast_nonneg (α := ℝ) n)]
  · intro R hr
    obtain ⟨S,h₁,h₂⟩ := exists_between hr
    have hh := classicalHM_lower hp hl (sub_pos.mpr h₁)
    rw [add_sub_cancel] at hh
    filter_upwards [hh,strict_absorb h₂ 1] with n hn ht
    rw [one_mul] at ht
    exact ht.trans_le hn

variable [DecidableEq J] {U D : Op J} {ρ : X → Op J}

theorem commuting_harmonic (ha : star a ⬝ᵥ a = 1) (hu : Uᴴ * U = 1) (he : U * Uᴴ = 1)
    (h : ∀ x, Uᴴ * ρ x * U = diagR (L x)) (hl : ∀ x j, 0 < L x j) :
    Tendsto (rate (harmonic a ρ)) atTop (𝓝 (jointValue (weights (Uᴴ *ᵥ a)) L)) := by
  have hk : star (Uᴴ *ᵥ a) ⬝ᵥ (Uᴴ *ᵥ a) = 1 := by
    rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,he,one_mulVec,ha]
  have hh : rotate Uᴴ ∘ ρ = diagR ∘ L := by funext x; simp [rotate,h]
  rw [← funext (rotate_harmonic hu he ρ a),hh,funext (harmonic_diagonal hl _)]
  exact classicalHM_rate (weights_law hk) hl

theorem congruence_formula (ha : star a ⬝ᵥ a = 1) (hρ : ∀ x, (ρ x).PosDef)
    (hle : ∀ x, ρ x ≤ 1) (hD : D.PosDef) (hf : D *ᵥ a = a)
    (hu : Uᴴ * U = 1) (he : U * Uᴴ = 1)
    (h : ∀ x, Uᴴ * sandwich D (ρ x) * U = diagR (L x)) (hl : ∀ x j, 0 < L x j) :
    let P := weights (Uᴴ *ᵥ a)
    exponentInf (harmonic a ρ) = jointValue P L ∧
      IsGreatest ((fun s => -log (productMoment P L s)) '' probabilityLaws X)
        (exponentInf (harmonic a ρ)) := by
  have hk : star (Uᴴ *ᵥ a) ⬝ᵥ (Uᴴ *ᵥ a) = 1 := by
    rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,he,one_mulVec,ha]
  have hh := commuting_harmonic (ρ := sandwich D ∘ ρ) ha hu he h hl
  rw [funext (congruence_harmonic hD hf ρ)] at hh
  have hv := (rate_limit (harmonic_pos hρ ha) (harmonic_le_one hρ hle ha) (harmonic_mul hρ a)).2
  have ht := tendsto_nhds_unique hv hh
  rw [ht]
  exact ⟨rfl,joint_dual (weights_law hk) (common_full (fun x j _ => hl x j) (weights_law hk))⟩

theorem congruence_exact (ha : star a ⬝ᵥ a = 1) (hρ : ∀ x, (ρ x).PosDef)
    (hle : ∀ x, ρ x ≤ 1) (hD : D.PosDef) (hd : D ≤ 1) (hf : D *ᵥ a = a)
    (hu : Uᴴ * U = 1) (he : U * Uᴴ = 1)
    (h : ∀ x, Uᴴ * sandwich D (ρ x) * U = diagR (L x)) (hl : ∀ x j, 0 < L x j)
    (h₁ : ∀ x j, L x j ≤ 1)
    (hs : ∀ x, exponentInf (harmonic a ρ) ≤ average (weights (Uᴴ *ᵥ a)) (jointCost L x))
    {w : ℝ} {p : X → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1) (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (rate (optimal a ρ w p)) atTop (𝓝 (exponentInf (harmonic a ρ))) := by
  let P := weights (Uᴴ *ᵥ a)
  have hk : law P := weights_law (by
    rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,he,one_mulVec,ha])
  have hc : commonLetter P L := common_full (fun x j _ => hl x j) hk
  obtain ⟨E,_,hh,ht⟩ := commuting_basis (ρ := sandwich D ∘ ρ) ha hu he h
    (fun x j => (hl x j).le) hc hw hp
  have hg : gamma P L (exponentInf (harmonic a ρ)) = exponentInf (harmonic a ρ) := by
    refine (gamma_simple hk hc h₁ (fun x => ?_)).trans
      (congruence_formula ha hρ hle hD hf hu he h hl).1.symm
    have hv := hs x
    rw [joint_average] at hv
    exact F_vanish hk (by unfold P; linarith)
  obtain ⟨_,_,_,hx,_⟩ := fixed_point hk hc
  rw [(hx E hh).trans (hx _ hg).symm] at ht
  obtain ⟨_,hv,ho,_⟩ := harmonic_exponent hρ hle ha hw.1 hw.2 (fun i => (hp i).1)
  obtain ⟨x,_,hx'⟩ := exists_min_image univ p univ_nonempty
  let c := min w (p x)
  have hcp : 0 < c := lt_min hw.1 (hp x).1
  let d := c*((Fintype.card X:ℝ)/(Fintype.card X+1:ℝ))
  have hdp : 0 < d := by unfold d; positivity
  have hd' n : d*harmonic a ρ n ≤ optimal a ρ w p n := by
    unfold d
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (harmonic_lower_bound hρ hle ha n) hcp.le).trans
      (weighted_lower (fun x => (hρ x).posSemidef) hcp.le (min_le_left _ _)
        (fun i => (min_le_right _ _).trans (hx' i (mem_univ i))) n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht (scaled_limit hdp (harmonic_pos hρ ha) hv)
    (rate_reverse ho (congruence_optimal hD.posSemidef hd hf ρ w p))
    (rate_reverse (fun n => mul_pos hdp (harmonic_pos hρ ha n)) hd')

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
