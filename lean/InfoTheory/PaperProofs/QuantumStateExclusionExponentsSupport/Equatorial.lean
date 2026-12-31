module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Double

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem anchored_optimum {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
    (a : J → ℂ) (σ : X → Op J) (p : Option X → ℝ) :
    errorProb (anchored a σ) p = optimal a σ (p none) (p ∘ some) := by
  ext n
  let K := Fin n → J
  have hh (M : Option X → Op K) (hM : M ∈ fullPOVM (Option X) K) :
      exclusionCost (fun i => tensor n (anchored a σ i)) p M =
      risk (copies n a) (tensor n ∘ σ) (p none) (p ∘ some) (M ∘ some) := by
    have he : M none + ∑ x, M (some x) = 1 := by simpa [Fintype.sum_option] using hM.2
    have hr : remainder (M ∘ some) = M none := by simp [remainder,sub_eq_iff_eq_add,he]
    rw [exclusionCost,risk,hr,Fintype.sum_option,anchored,tensor_ket,trace_mul_comm,trace_ket]
    congr 1
    exact sum_congr rfl fun x _ => by rw [trace_mul_comm]; rfl
  unfold errorProb optimal
  congr 1
  ext r
  constructor
  · rintro ⟨M,hM,rfl⟩
    exact ⟨_,(full_anchor hM (copies n a) (tensor n ∘ σ)).1,(hh M hM).symm⟩
  rintro ⟨M,hM,rfl⟩
  rw [feasible_iff] at hM
  let E : Option X → Op K := fun i => i.elim (remainder M) M
  have he : E ∈ fullPOVM (Option X) K := by
    constructor
    · rintro (_|x)
      · exact hM.1
      · exact hM.2.1 x
    · rw [Fintype.sum_option]; exact hM.2.2
  exact ⟨E,he,hh E he⟩

variable {p : ℝ}
theorem equator_exchange (p : ℝ) :
    noiseLaw p 0 = polarFamily (1-2*(1-p)) (π/2) := by
  have he : signal (1-p) = perturb p 0 := by
    unfold signal perturb polar
    simp
    congr 1; ring
  have hf : perturb (1-p) 0 = signal p := by
    unfold signal perturb polar
    simp
    congr 1; ring
  rw [noiseLaw,← hf,← he]
  simp [polarFamily,signal,perturb]

theorem equator_exact (hp : p ∈ Set.Ioo (0:ℝ) 1) (hne : p ≠ 1/2)
    {w : Option Bool → ℝ} (hw : ∀ i, w i ∈ Set.Ioc (0:ℝ) 1)
    {e : ℕ → ℝ} (h : ∀ n, sepError (equator p) w n ≤ e n) (hu : ∀ n, e n ≤ 1) :
    limsup (rate e) atTop ≤ limsup (rate (sepError (equator p) w)) atTop ∧
    limsup (rate (sepError (equator p) w)) atTop < binaryD p ∧
    Tendsto (rate (errorProb (equator p) w)) atTop (𝓝 (binaryD p)) := by
  have he : equator p = anchored north (noiseLaw p 0) := by
    funext i; cases i; rfl
    rename_i i; cases i <;> rfl
  have hv : ∀ i, (noiseLaw p 0 i).PosDef := by
    rcases lt_or_gt_of_ne hne with hc|hc
    · exact noise_pos ⟨hp.1,hc⟩ 0
    have hq : 1-p ∈ Set.Ioo (0:ℝ) (1/2) := ⟨by linarith [hp.2],by linarith⟩
    rw [equator_exchange]
    intro i; cases i <;> exact polar_pd (bloch_radius hq) _
  obtain ⟨h₀,hg⟩ := measurement_gap_all hp hne
  have hs := separable_converse (ρ := equator p) north_unit hv (noise_trace _ _) one_pos
    (by intro i; simp [he]) (by
      rw [he]; rintro (_|x)
      · exact ket_pos _
      · exact (hv x).posSemidef)
    (equator_trace p) hw h₀ (by
      intro i; cases i
      · exact le_max_right _ _
      · exact le_max_left _ _) h hu
  refine ⟨hs.1,lt_of_le_of_lt hs.2 (by simpa using hg),?_⟩
  rw [he,anchored_optimum]
  rcases lt_or_gt_of_ne hne with hc|hc
  · have hh := polar_north (bloch_radius (p := p) ⟨hp.1,hc⟩)
      (θ := -(π/2)) (by simp) (hw none) (p := w ∘ some) (fun i => hw _)
    simpa [polarFamily,noiseLaw,signal,perturb,baseline_binary hp] using hh
  have hq : 1-p ∈ Set.Ioo (0:ℝ) (1/2) := ⟨by linarith [hp.2],by linarith⟩
  have hh := polar_north (bloch_radius hq) (θ := π/2) (by simp) (hw none)
    (p := w ∘ some) (fun i => hw _)
  rw [equator_exchange]
  have hk : binaryD (1-p) = binaryD p := by
    simp [binaryD,mul_comm]
  simpa [baseline_binary (p := 1-p) ⟨hq.1,by linarith [hq.2]⟩,hk] using hh

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
