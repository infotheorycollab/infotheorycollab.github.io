import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReflectionCrossing

/-! Consecutive terms of the integer recurrence for the Regime 1 breakpoints.
The unimodular identity permits exact integer decompositions at every scale. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof.Reflection

variable {K M N i : ℕ}

def term (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i+2 => (K-1)*term K (i+1)-term K i

theorem term_lt (hK : 3 ≤ K) (i : ℕ) : term K i < term K (i+1) := by
  induction i with
  | zero => simp [term]
  | succ i ih =>
    rw [term]
    have hh := Nat.mul_le_mul_right (term K (i+1)) (show 2 ≤ K-1 by omega)
    omega

theorem term_pos (hK : 3 ≤ K) (i : ℕ) : 0 < term K (i+1) :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (term_lt hK i)

theorem term_rec (hK : 3 ≤ K) (i : ℕ) :
    term K i + term K (i+2) = (K-1)*term K (i+1) := by
  rw [term]
  exact Nat.add_sub_of_le ((term_lt hK i).le.trans
    (Nat.le_mul_of_pos_left _ (by omega)))

theorem determinant (hK : 3 ≤ K) (i : ℕ) :
    term K (i+1)*term K (i+1) = term K i*term K (i+2)+1 := by
  induction i with
  | zero => simp [term]
  | succ i ih =>
    linarith only [ih,congrArg (· * term K (i+2)) (term_rec hK i),
      congrArg (· * term K (i+1)) (term_rec hK (i+1))]

theorem term_family (hK : 3 ≤ K) (i : ℕ) :
    Family K (term K (i+1)) (term K (i+2)) (term K i) := by
  induction i with
  | zero => simpa [term] using base_family (K:=K) (by omega)
  | succ i ih => exact step_family (by omega) ih (term_rec hK i) (term_rec hK (i+1))

def Interval (K M N i : ℕ) : Prop :=
  term K i*N < term K (i+1)*M ∧ term K (i+2)*M ≤ term K (i+1)*N

theorem decomposition {a b c : ℕ} (h : a*a = c*b+1)
    (h₁ : c*N ≤ a*M) (h₂ : b*M ≤ a*N) :
    ∃ L H : ℕ, M = a*L + c*H ∧ N = b*L + a*H := by
  let L := a*M-c*N
  let H := a*N-b*M
  have hl : L+c*N = a*M := Nat.sub_add_cancel h₁
  have hh : H+b*M = a*N := Nat.sub_add_cancel h₂
  refine ⟨L,H,?_,?_⟩
  · linarith only [congrArg (· * M) h,congrArg (a * ·) hl,congrArg (c * ·) hh]
  · linarith only [congrArg (· * N) h,congrArg (b * ·) hl,congrArg (a * ·) hh]

theorem interval_hull (hK : 3 ≤ K) (hi : Interval K M N i) :
    ∃ L H, Hull K M N (term K (i+1)) (term K (i+2)) (term K i) L H := by
  obtain ⟨L,H,h₁,h₂⟩ := decomposition (determinant hK i) hi.1.le hi.2
  exact ⟨L,H,by rw [h₁,h₂]; exact term_family hK i L H⟩

theorem interval_exists (hK : 3 ≤ K) (hM : 0 < M) (hMN : M ≤ N)
    (hr : (K-1)*M*N < M*M + N*N) : ∃ i, Interval K M N i := by
  induction M using Nat.strong_induction_on generalizing N with
  | ind M ih =>
    by_cases h : (K-1)*M ≤ N
    · exact ⟨0,by simpa [Interval,term] using And.intro hM h⟩
    let D := (K-1)*M-N
    have he : D+N = (K-1)*M := Nat.sub_add_cancel (by omega)
    have hd : 0 < D := by omega
    have ht : D*N < M*M := by linarith only [hr,congrArg (· * N) he]
    have hdm : D < M := by
      by_contra! hn
      exact ht.not_ge (Nat.mul_le_mul hn hMN)
    have hr' : (K-1)*D*M < D*D+M*M := by linarith only [ht,congrArg (· * D) he]
    obtain ⟨i,h₁,h₂⟩ := ih D hdm hd hdm.le hr'
    refine ⟨i+1,?_,?_⟩
    · linarith only [h₁,congrArg (· * term K (i+1)) he,congrArg (· * M) (term_rec hK i)]
    · linarith only [h₂,congrArg (· * term K (i+2)) he,congrArg (· * M) (term_rec hK (i+1))]

open Lean in
run_cmd do
  for decl in #[``term_lt,``term_pos,``term_rec,``determinant,``term_family,``decomposition,
    ``interval_hull,``interval_exists] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
