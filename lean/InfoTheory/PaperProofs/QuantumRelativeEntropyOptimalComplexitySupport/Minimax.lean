import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.GrowingRank

/-! Convert both fixed-state lower bounds to ambient copy and purified-query budgets. -/
noncomputable section
open Matrix Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Recovery (Op Hist power)
open Spectral Toss RareBlock Fresh Adaptive Simulate Observation Program
variable {d D : ℕ} {ε κ p b : ℝ}

def FixedFloor (d : ℕ) (p κ ε b : ℝ) :=
  ∀ {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Op (Hist m (Fin (d+1)))) (val : ι → ℝ),
    (∀ i, (M i).PosSemidef) → ∑ i, M i=1 → accurate p κ ε M val → b ≤ m

theorem regime_one :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ κ ε : ℝ,
      2 ≤ κ → 0 < ε → ε ≤ 1/2000 → ε ≤ (κ-1)/(30000000*log ((d:ℝ)+1)^2) →
      FixedFloor d (1000*ε) κ ε (floorPrice d κ ε) := by
  obtain ⟨n,hn,hu⟩ := eventually_small
  refine ⟨n,hn,?_⟩
  intro d hd κ ε hk he he₁ he₂ m ι _ _ M val hp hs hacc
  exact growing_rank (hn.trans hd) (hu d hd) hk he he₁ he₂ M val hp hs hacc

theorem complement {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∃ e C : ℝ, 0 < e ∧ 0 < C ∧ ∀ d : ℕ, 2 ≤ d → Wang d η c → ∀ κ ε : ℝ,
      2 ≤ κ → 0 < ε → ε ≤ e/2 →
      FixedFloor d (ε/e) κ ε (C*κ*((d:ℝ)+1)^2/(ε*log ((d:ℝ)+1)^4)) := by
  obtain ⟨e,C,he,hC,hred⟩ := single_state_rare_block hη
  refine ⟨e,c/(4*C),he,by positivity,?_⟩
  intro d hd hw κ ε hk hε hε' m ι _ _ M val hp hs hacc
  obtain ⟨K,γ,_,_,N,out,hK,hp',hs',ha'⟩ :=
    hred (show 0<d by omega) hk hε hε' M val hp hs hacc
  exact rare_scale hd hc hC hk hε hw N out hK hp' hs' ha'

theorem copies (hf : FixedFloor d p κ ε b) (hd : 0 < d) (h : d+1 ≤ D)
    (hp : p ∈ Set.Icc (0:ℝ) 1) {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Op (Hist m (Fin D × Fin D))) (val : ι → ℝ)
    (hm : ∀ i, (M i).PosSemidef) (hs : ∑ i, M i = 1)
    (hEst : ∀ (A B : DensityMatrix D), A.mat.rank ≤ d+1 → B.mat.rank ≤ d+1 → A.mat ≤ (κ : ℂ) • B.mat →
      (∑ i, if ε < |val i - entropyD A B| then
        (M i * power m (A.mat ⊗ₖ B.mat)).trace.re else 0) ≤ 1 / 3) : b ≤ m := by
  have hv : (Ambient.incl h ⊗ₖ Ambient.incl h)ᴴ * (Ambient.incl h ⊗ₖ Ambient.incl h) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul,Ambient.iso,one_kronecker_one]
  obtain ⟨N,hn,hn',heval⟩ := Ambient.pull m _ hv M hm hs
  obtain ⟨hFpos,hFtr⟩ := base hd hp
  refine hf (fun i => contractFirst (fixed d p) (N i)) val
    (fun i => contractFirst_pos hFpos (hn i))
    (by rw [← contractFirst_sum, hn', contractFirst_one hFtr]) ?_
  intro A B hA hAB
  have hq := hEst _ _ (Ambient.rank h A) (Ambient.rank h B) (Ambient.order h hAB)
  rw [Ambient.entropy] at hq
  simp_rw [contractFirst_eval,← hA,heval,conjTranspose_kronecker,← mul_kronecker_mul]
  exact hq

theorem queries (hf : FixedFloor d p κ ε b) (h : d+1 ≤ D+1) :
      ∀ {Q : ℕ} {A_w ι : Type} [Fintype A_w] [DecidableEq A_w] [Nonempty A_w]
        [Fintype ι] [DecidableEq ι]
        {F : Op (Aux (Fin (D + 1)) (Fin (D + 1))) → Work A_w (Fin (D + 1)) (Fin (D + 1)) →
          Work A_w (Fin (D + 1)) (Fin (D + 1))}
        (hr : Run A_w (Aux (Fin (D + 1)) (Fin (D + 1))) Q F)
        (T : Work A_w (Fin (D + 1)) (Fin (D + 1))) (hT : T.PosSemidef) (hT1 : T.trace = 1)
        (M : ι → Work A_w (Fin (D + 1)) (Fin (D + 1))) (val : ι → ℝ),
        (∀ i, (M i).PosSemidef) → ∑ i, M i = 1 →
        (∀ (A B : DensityMatrix (D + 1)), A.mat = Ambient.incl h * fixed d p * (Ambient.incl h)ᴴ →
          B.mat.rank ≤ d+1 → A.mat ≤ (κ : ℂ) • B.mat →
          ∀ P : Op (Aux (Fin (D + 1)) (Fin (D + 1))),
            validReflection (0 : Fin (D + 1)) (0 : Fin (D + 1)) B.mat P →
            (∑ i, if ε < |val i - entropyD A B| then (F P (M i) * T).trace.re else 0) ≤ 1 / 3) →
        √(b/(41*24*(4*Real.pi^2+1))) ≤ Q := by
  intro Q A_w ι _ _ _ _ _ F hr T hT hT1 M val hMpos hMsum hEst
  obtain ⟨n,γ,_,_,N,out,hn,hp,hs,ha⟩ := query_to_fixed h κ ε p hr T hT hT1 M val hMpos hMsum hEst
  have hh := (hf N out hp hs ha).trans hn
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith only [hh])⟩

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
