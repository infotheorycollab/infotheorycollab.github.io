import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Law

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



/-- Markov kernel with the output indexing its columns. -/
structure Chan (X Y : Type) [Fintype Y] where
  W : Y → X → ℝ
  nn : ∀ y x, 0 ≤ W y x
  total : ∀ x, ∑ y, W y x = 1

def Generator (f : ℝ → ℝ) : Prop := ConvexOn ℝ (Ioi 0) f ∧ f 1 = 0
def FiniteZero (f : ℝ → ℝ) : Prop := ∃ z, Tendsto f (𝓝[>] 0) (𝓝 z)

/-- The generator is specified only at positive arguments. At a finite
endpoint we always take its right limit, regardless of the value supplied
at zero. Infinite contributions are handled separately in `MI`. -/
def extZero (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then limUnder (𝓝[>] 0) f else f t

theorem extZero_pos {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) : extZero f t = f t :=
  ite_eq_right ht.ne'

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]


namespace Chan

variable (W : Chan X Y)
def Strict : Prop := ∀ y x, 0 < W.W y x

def prod (V : Chan X Z) : Chan X (Y × Z) where
  W yz x := W.W yz.1 x * V.W yz.2 x
  nn yz x := mul_nonneg (W.nn _ _) (V.nn _ _)
  total x := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, V.total, W.total]

theorem strict_prod {V : Chan X Z} (hw : W.Strict) (hv : V.Strict) : (W.prod V).Strict :=
  fun yz x => mul_pos (hw _ _) (hv _ _)

def out (p : Law X) : Law Y where
  w y := p.E (W.W y)
  nn y := p.nonneg (W.nn y)
  total := by
    unfold Law.E
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, W.total, p.total]

def Regular (p : Law X) : Prop :=
  ∀ y, 0 < (W.out p).w y → ∀ x, 0 < p.w x → 0 < W.W y x

theorem strict_regular (p : Law X) (h : W.Strict) : W.Regular p := fun y _ x _ => h y x

theorem out_pos (p : Law X) (h : W.Strict) (y : Y) : 0 < (W.out p).w y :=
  p.positive (h y)

theorem regular_prod {p : Law X} {V : Chan X Z} (hw : W.Regular p) (hv : V.Regular p) :
    (W.prod V).Regular p := by
  rintro ⟨y,z⟩ h x hx
  have h' : ∃ x, 0 < p.w x * (W.W y x * V.W z x) := by
    by_contra! g
    exact (not_le_of_gt h) (Finset.sum_nonpos (fun i _ => g i))
  obtain ⟨i,hi⟩ := h'
  rw [← mul_assoc] at hi
  have hy := lt_of_lt_of_le (pos_of_mul_pos_left hi (V.nn _ _)) (p.term (W.nn y) i)
  rw [mul_right_comm] at hi
  have hz := lt_of_lt_of_le (pos_of_mul_pos_left hi (W.nn _ _)) (p.term (V.nn z) i)
  exact mul_pos (hw y hy x hx) (hv z hz x hx)

end Chan

def I (f : ℝ → ℝ) (p : Law X) (W : Chan X Y) : ℝ :=
  (W.out p).E fun y => p.E fun x => f (W.W y x / (W.out p).w y)

/-- Product-of-marginals mutual f-information. For a convex generator a
nonfinite right limit at zero is +∞. WithTop avoids subtracting infinities. -/
def MI (f : ℝ → ℝ) (p : Law X) (W : Chan X Y) : WithTop ℝ :=
  if FiniteZero f ∨ W.Regular p then ↑(I (extZero f) p W) else ⊤

def Subadd (f : ℝ → ℝ) : Prop :=
  ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z],
    ∀ (p : Law X) (W : Chan X Y) (V : Chan X Z),
      MI f p (W.prod V) ≤ MI f p W + MI f p V

def Binary (f : ℝ → ℝ) : Prop :=
  ∀ {X : Type} [Fintype X], Fintype.card X ≤ 4 →
    ∀ (p : Law X) (W V : Chan X Bool), W.Strict → V.Strict →
      MI f p (W.prod V) ≤ MI f p W + MI f p V

theorem Subadd.binary {f : ℝ → ℝ} (h : Subadd f) : Binary f :=
  by intro X inst hcard p W V hw hv; exact h p W V

open Lean in
run_cmd do
  for n in #[``Generator, ``FiniteZero, ``extZero, ``extZero_pos, ``Chan.Strict, ``Chan.prod, ``Chan.strict_prod, ``Chan.out, ``Chan.Regular, ``Chan.strict_regular, ``Chan.out_pos, ``Chan.regular_prod, ``I, ``MI, ``Subadd, ``Binary, ``Subadd.binary] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
