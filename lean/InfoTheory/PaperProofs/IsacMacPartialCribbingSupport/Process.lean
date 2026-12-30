import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Tangent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset

/-- A finite law of posterior paths. The two balance identities express
the martingale test against a function of the current posterior pair.
Only one coordinate can change at a time. -/
structure Process (L : Type) [Fintype L] (t : ℕ) where
  w : L → ℝ
  nn : ∀ l, 0 ≤ w l
  mass : ∑ l, w l = 1
  p : ℕ → L → ℝ
  q : ℕ → L → ℝ
  p0 : ∀ l, p 0 l = 1/2
  q0 : ∀ l, q 0 l = 1/2
  rangeP : ∀ i l, p i l ∈ Icc (0:ℝ) 1
  rangeQ : ∀ i l, q i l ∈ Icc (0:ℝ) 1
  turn : ∀ i < t, ∀ l, p (i+1) l = p i l ∨ q (i+1) l = q i l
  balanceP : ∀ i < t, ∀ f : ℝ → ℝ → ℝ,
    ∑ l, w l * (f (p i l) (q i l) * (p (i+1) l - p i l)) = 0
  balanceQ : ∀ i < t, ∀ f : ℝ → ℝ → ℝ,
    ∑ l, w l * (f (p i l) (q i l) * (q (i+1) l - q i l)) = 0

variable {L : Type} [Fintype L] {t : ℕ}

theorem freeze {p r w : L → ℝ} (hn : ∀ l, 0 ≤ w l)
    (hr : ∀ l, r l ∈ Icc (0:ℝ) 1)
    (hb : ∀ f : ℝ → ℝ, ∑ l, w l * (f (p l) * (r l - p l)) = 0)
    {l : L} (hw : 0 < w l) (he : p l = 0 ∨ p l = 1) : r l = p l := by
  let f := fun x : ℝ => if x = 0 then (1:ℝ) else if x = 1 then -1 else 0
  have h (k : L) (_ : k ∈ (univ : Finset L)) : 0 ≤ w k * (f (p k) * (r k - p k)) := by
    apply mul_nonneg (hn k)
    unfold f
    split_ifs with h₁ h₂ <;> linarith [(hr k).1,(hr k).2]
  have hz := (sum_eq_zero_iff_of_nonneg h).mp (hb f) l (mem_univ _)
  have hu := (mul_eq_zero.mp hz).resolve_left hw.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (by rcases he with h|h <;> simp [f,h]))

namespace Process
variable (P : Process L t)

def E (f : L → ℝ) := ∑ l, P.w l*f l

theorem add (f g : L → ℝ) :
    P.E (fun l => f l+g l) = P.E f+P.E g := by simp [E,mul_add,sum_add_distrib]

theorem const (a : ℝ) : P.E (fun _ => a) = a := by rw [E,← sum_mul,P.mass,one_mul]

theorem scale (a : ℝ) (f : L → ℝ) :
    P.E (fun l => a*f l) = a*P.E f := by
  simp only [E,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mono {f g : L → ℝ} (h : ∀ l, 0 < P.w l → f l ≤ g l) : P.E f ≤ P.E g := by
  apply sum_le_sum
  intro l _
  rcases (P.nn l).eq_or_lt with hz|hp
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (h l hp) hp.le

end Process
open Lean in
run_cmd do
  for n in #[``freeze, ``Process.add, ``Process.const, ``Process.scale, ``Process.mono] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
