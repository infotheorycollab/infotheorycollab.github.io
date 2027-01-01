import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Detector

noncomputable section
open Matrix Real Finset InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Window Batch
open Recovery (Op)
local instance decFunc (I : Type) [Fintype I] (M : ℕ) : DecidableEq (I → Fin M) := fun a b => Fintype.decidablePiFintype a b
variable {d L q N : ℕ} {I E : Type} [Fintype I] [DecidableEq I]
  [Fintype E] [DecidableEq E] {j : Fin d × E} {δ : ℝ}

abbrev Register (d : ℕ) (E I : Type) (L q : ℕ) :=
  Bool × Bool × flag d E (I → Fin (size L q))

def gridSum (B : I → Mat d) (x : I → Fin (size L q)) := ∑ i, abscissa (x i) • B i

def frequency (d : ℕ) (δ : ℝ) (L q : ℕ) :=
  (size L q:ℝ)/4*radius d ((δ/12)^2/2)

lemma ideal_amplitude (hl : 1≤L) (hq : 1≤q) (B : I → Mat d) (ρ : Mat d)
    {r : ℝ} (hr : 0 < r) (φ : I → ℝ) (y : I → Fin N) :
    ‖∑ k : I → Fin (size L q), qft φ y k *
      (z ((size L q/4:ℝ)*r*((gridSum B k*ρ).trace.re/r))*productKet L q k)‖^2 =
       ∏ i, Grover.prob N (size L q) (boxes L q) (φ i) ((B i*ρ).trace.re/2) (y i) := by
  unfold gridSum
  simp_rw [gradient B ρ hr]
  rw [← product_qft hl hq φ (fun i => (B i*ρ).trace.re/2) y]
  let c := z (shift (size L q) (fun i => (B i*ρ).trace.re))
  have he : ‖c‖=1 := norm_z _
  conv_rhs => rw [← one_mul ‖_‖,← he,← norm_mul,Finset.mul_sum]
  congr 2
  exact sum_congr rfl (fun _ _ => by unfold c;ring)

set_option maxHeartbeats 1400000 in
theorem physical (hl : 1≤L) (hq : 1≤q) (hd : 0<d) (hp : 0<δ) (hh : δ≤1)
    (ht : Tropp I d (spline hl hq).toMeasure) (A : Frame d I)
    (hs : ParityTransform (point (I:=I → Fin (size L q)) j))
    {m n : ℕ} (C : Approx (fun x => cos (frequency d δ L q*x)) m (δ/96))
    (S : Approx (fun x => sin (frequency d δ L q*x)) n (δ/96))
    (hn : 0<N) (hm : size L q ≤ N) :
    ∃ F : (Unit → Op (Fin d × E)) → Op (Register d E I L q),
      Circuit Unit (Fin d × E) (6*(n+m)) F ∧
      ∀ (u : Oracle d E j) (φ : I → ℝ) (s : Finset (I → Fin N)),
      let V := inject (extra (extra (point (I:=I → Fin (size L q)) j)))
      let a := F (fun _ => u.gate)*V*ket (productKet (I:=I) L q)
      ‖(1-V*Vᴴ)*a‖^2 + ‖detect V (qft φ) s*a‖^2 ≤
      2*(∑ y ∈ s, ∏ i, Grover.prob N (size L q) (boxes L q) (φ i)
        ((A.B i*u.state.mat).trace.re/2) (y i)) + δ/4 := by
  letI : NeZero (size L q) := ⟨by unfold size;omega⟩
  have hδ : (δ/12)^2/2 ≤ 1 := by nlinarith
  have hr := radius_pos hd (by positivity : 0<(δ/12)^2/2) hδ
  have hx (k : I → Fin (size L q)) : (gridSum A.B k).IsHermitian := by
    simp [gridSum,Matrix.IsHermitian,conjTranspose_sum,conjTranspose_smul,(A.herm _).eq]
  obtain ⟨F,hF,he⟩ := readout hr _ hx hs C S hp hh
  refine ⟨F,hF,?_⟩
  intro u φ s
  have ht' := input_tail hl hq ht A hd (by positivity : 0<(δ/12)^2/2) hδ
  have h := measurement (inject_ok (extra (extra (point (I:=I → Fin (size L q)) j)))) (qft_iso hn hm φ) _ _ _ (he u _ (product_norm (I:=I) hl hq) ht') s
  simp only [frequency,ideal_amplitude hl hq A.B u.state.mat hr] at h
  exact h
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
