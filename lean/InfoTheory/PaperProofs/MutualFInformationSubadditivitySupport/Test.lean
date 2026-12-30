import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Columns

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def cross (p : Law X) (A B : X → ℝ) := p.E (fun x => A x*B x)
def d (p : Law X) (A B : X → ℝ) := cross p A B - 1

def J (f : ℝ → ℝ) (p : Law X) (A B : X → ℝ) :=
  cross p A B * p.E (fun x => f (A x*B x / cross p A B))

def F (f : ℝ → ℝ) (p : Law X) (A B : X → ℝ) :=
  J f p A B - p.E (fun x => f (A x)) - p.E (fun x => f (B x))

def T (f : ℝ → ℝ) (p : Law X) (A B : X → ℝ) :=
  p.E (fun x => A x*(B x-1)*deriv f (A x)) +
    d p A B * p.E (fun x => f (A x)-A x*deriv f (A x))

def K (f : ℝ → ℝ) (p : Law X) (A B : X → ℝ) := F f p A B - T f p B A

def R (f : ℝ → ℝ) (p : Law X) (A B : X → ℝ) :=
  F f p A B ≤ T f p A B + T f p B A - deriv (deriv f) 1 * d p A B

def Four (f : ℝ → ℝ) := ∀ {X : Type} [Fintype X], Fintype.card X ≤ 4 →
  ∀ (p : Law X) (A B : X → ℝ), Column p A → Column p B → R f p A B

def All (f : ℝ → ℝ) := ∀ {X : Type} [Fintype X],
  ∀ (p : Law X) (A B : X → ℝ), Column p A → Column p B → R f p A B

theorem cross_pos (ha : Column p A) (hb : Column p B) : 0 < cross p A B :=
  p.positive (fun i => mul_pos (ha.1 i) (hb.1 i))

theorem F_sym (f : ℝ → ℝ) (p : Law X) (A B : X → ℝ) : F f p A B = F f p B A := by
  have h : cross p A B = cross p B A := by simp [cross,mul_comm]
  unfold F J
  simp_rw [h, fun x => mul_comm (A x) (B x)]
  ring

theorem F_one (hf : f 1 = 0) (ha : p.E A = 1) : F f p A (fun _ => 1) = 0 := by
  simp [F,J,cross,ha,hf]

theorem K_one (hf : f 1 = 0) (ha : p.E A = 1) : K f p A (fun _ => 1) = 0 := by
  rw [K,F_one hf ha]
  simp [T,d,cross,ha,Law.mul',Law.sub]

open Lean in
run_cmd do
  for n in #[``cross, ``d, ``J, ``F, ``T, ``K, ``R, ``Four, ``All, ``cross_pos, ``F_sym, ``F_one, ``K_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
