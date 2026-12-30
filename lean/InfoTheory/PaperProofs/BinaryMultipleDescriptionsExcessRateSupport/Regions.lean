import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Converse3

/-!
# The closed El Gamal–Cover and Zhang–Berger regions (Section II-B)

Both are defined for the binary uniform source with binary reconstructions and Hamming
distortion, as closures of the sets of tuples `(R₁, R₂, D₀, D₁, D₂)` admitting a single-letter
law.  A law is given on a finite sample space `Ω` with random variables `X, Y₀, Y₁, Y₂ : Ω → Bool`
and an auxiliary (`W` for ZB, the time-sharing variable `Q` for EGC) with values in a finite type;
no cardinality bound is imposed (as in the paper).  Information quantities are in bits.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

/-- A tuple of the unclosed ZB set: inequalities (3) of the paper. -/
def ZBPoint (R1 R2 D0 D1 D2 : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (p : Ω → ℝ) (X Y0 Y1 Y2 : Ω → Bool) (W : Ω → V),
    IsLaw p ∧ (∀ b, push X p b = 1 / 2) ∧
    MIf p X (fun ω => (W ω, Y1 ω)) / Real.log 2 ≤ R1 ∧
    MIf p X (fun ω => (W ω, Y2 ω)) / Real.log 2 ≤ R2 ∧
    (2 * MIf p X W + CMIf p X (fun ω => (Y0 ω, Y1 ω, Y2 ω)) W + CMIf p Y1 Y2 W) / Real.log 2
      ≤ R1 + R2 ∧
    ∑ ω, p ω * ind (X ω) (Y0 ω) ≤ D0 ∧ ∑ ω, p ω * ind (X ω) (Y1 ω) ≤ D1 ∧
    ∑ ω, p ω * ind (X ω) (Y2 ω) ≤ D2

/-- A tuple of the unclosed EGC set: inequalities (2) of the paper, with a time-sharing variable
`Q` independent of `X`. -/
def EGCPoint (R1 R2 D0 D1 D2 : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (p : Ω → ℝ) (X Y0 Y1 Y2 : Ω → Bool) (Q : Ω → V),
    IsLaw p ∧ (∀ b, push X p b = 1 / 2) ∧
    (∀ b v, push (fun ω => (X ω, Q ω)) p (b, v) = push X p b * push Q p v) ∧
    CMIf p X Y1 Q / Real.log 2 ≤ R1 ∧ CMIf p X Y2 Q / Real.log 2 ≤ R2 ∧
    (CMIf p X (fun ω => (Y0 ω, Y1 ω, Y2 ω)) Q + CMIf p Y1 Y2 Q) / Real.log 2 ≤ R1 + R2 ∧
    ∑ ω, p ω * ind (X ω) (Y0 ω) ≤ D0 ∧ ∑ ω, p ω * ind (X ω) (Y1 ω) ≤ D1 ∧
    ∑ ω, p ω * ind (X ω) (Y2 ω) ≤ D2

/-- The closed ZB region. -/
def RZB : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  closure {x | ZBPoint x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}

/-- The closed EGC region. -/
def REGC : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  closure {x | EGCPoint x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}

/-- `σ_ZB(Δ)`: the infimum of `R₁ + R₂ - 1` over `R_ZB ∩ {D₀ = 0, (D₁+D₂)/2 ≤ D_*(0) - Δ}`. -/
noncomputable def sigZB (Δ : ℝ) : ℝ :=
  sInf {σ | ∃ R1 R2 D1 D2 : ℝ, (R1, R2, 0, D1, D2) ∈ RZB ∧ (D1 + D2) / 2 ≤ Dstar 0 - Δ ∧
    σ = R1 + R2 - 1}

/-- `σ_EGC(Δ)`. -/
noncomputable def sigEGC (Δ : ℝ) : ℝ :=
  sInf {σ | ∃ R1 R2 D1 D2 : ℝ, (R1, R2, 0, D1, D2) ∈ REGC ∧ (D1 + D2) / 2 ≤ Dstar 0 - Δ ∧
    σ = R1 + R2 - 1}

section
variable {Ω : Type} [Fintype Ω] {V : Type} [Fintype V] [DecidableEq V]

/-- Independence of `X` and `Q` gives `I(X;Q) = 0` and uniform slices. -/
lemma indep_slices (p : Ω → ℝ) (hp : IsLaw p) (X : Ω → Bool) (Q : Ω → V)
    (hX : ∀ b, push X p b = 1 / 2)
    (hind : ∀ b v, push (fun ω => (X ω, Q ω)) p (b, v) = push X p b * push Q p v) :
    (∀ v, 0 < push Q p v → ∀ b, push X (pc p Q v) b = 1 / 2) ∧ MIf p X Q = 0 := by
  have hsl : ∀ v, 0 < push Q p v → ∀ b, push X (pc p Q v) b = 1 / 2 := by
    intro v hv b
    have h := push_pair p Q hp.1 X b v
    rw [hind, hX] at h
    have := hv.ne'
    field_simp at h ⊢; linarith
  refine ⟨hsl, ?_⟩
  rw [MIf_decomp p Q hp X]
  have hHX : ∀ q : Ω → ℝ, (∀ b, push X q b = 1 / 2) → Hf q X = Real.log 2 := by
    intro q hq
    unfold Hf
    have : push X q = fun _ => (1 / 2 : ℝ) := funext hq
    rw [this, Hn_unif2]
  rw [hHX p hX]
  have : ∀ v, push Q p v * Hf (pc p Q v) X = push Q p v * Real.log 2 := by
    intro v
    rcases (push_nonneg Q p hp.1 v).lt_or_eq with hv | hv
    · rw [hHX _ (hsl v hv)]
    · rw [← hv]; simp
  simp only [this]
  rw [← Finset.sum_mul, sum_push_W p Q hp]; ring

end

/-- Every EGC tuple is a ZB tuple (take `W = Q`). -/
lemma egc_sub_zb {R1 R2 D0 D1 D2 : ℝ} (h : EGCPoint R1 R2 D0 D1 D2) : ZBPoint R1 R2 D0 D1 D2 := by
  obtain ⟨Ω, _, V, _, _, p, X, Y0, Y1, Y2, Q, hp, hX, hind, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨-, h0⟩ := indep_slices p hp X Q hX hind
  have c1 := MIf_chain p X Y1 Q
  have c2 := MIf_chain p X Y2 Q
  rw [h0, zero_add] at c1 c2
  have r : ∀ Y : Ω → Bool, MIf p X (fun ω => (Y ω, Q ω)) = MIf p X (fun ω => (Q ω, Y ω)) := by
    intro Y; unfold MIf
    rw [Hf_relabel p (fun ω => (Y ω, Q ω)) (fun ω => (Q ω, Y ω)) (fun t => (t.2, t.1))
        (Function.LeftInverse.injective (g := fun t => (t.2, t.1)) fun _ => rfl) fun _ => rfl,
      Hf_relabel p (fun ω => (X ω, (Y ω, Q ω))) (fun ω => (X ω, (Q ω, Y ω)))
        (fun t => (t.1, t.2.2, t.2.1))
        (Function.LeftInverse.injective (g := fun t => (t.1, t.2.2, t.2.1)) fun _ => rfl)
        fun _ => rfl]
  refine ⟨Ω, inferInstance, V, inferInstance, inferInstance, p, X, Y0, Y1, Y2, Q, hp, hX,
    ?_, ?_, ?_, h4, h5, h6⟩
  · rw [← r, ← c1]; exact h1
  · rw [← r, ← c2]; exact h2
  · rw [h0]; simpa using h3

lemma REGC_sub_RZB : REGC ⊆ RZB :=
  closure_mono fun x hx => egc_sub_zb hx

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
