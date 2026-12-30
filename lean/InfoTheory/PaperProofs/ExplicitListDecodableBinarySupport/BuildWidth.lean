import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildSlack
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeIntegers

/-! One common multiplier for the folded widths and enough slack for
all interpolation constraints. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Decode

variable {p η : ℝ} {D : Step p} {M w : ℕ}

def Step.W (D : Step p) (M : ℕ) := dim M D.e - dim M D.b

lemma Step.add (D : Step p) (M : ℕ) : dim M D.b + D.W M = dim M D.e :=
  Nat.add_sub_of_le (dim_mono M (by exact_mod_cast D.width.le))

def Fits (D : Step p) (η : ℝ) (w M : ℕ) : Prop :=
  (dim M D.b:ℝ) = (D.b:ℝ)*M ∧ (dim M D.e:ℝ) = (D.e:ℝ)*M ∧
    w ≤ D.W M ∧ (w:ℝ)*3 < η*D.W M

lemma Fits.exact_width (h : Fits D η w M) : (D.W M:ℝ) = ((D.e:ℝ)-D.b)*M := by
  have he := congrArg (fun n : ℕ => (n:ℝ)) (D.add M)
  rw [Nat.cast_add,h.1,h.2.1] at he
  linarith

lemma Fits.ratio (h : Fits D η w M) (hp : p ∈ Set.Ioo (0:ℝ) (1/2))
    (hs : Slack D η) (hη : 0 < η) :
    (D.r:ℝ)*D.W M/((D.W M:ℝ)-w+1) < (D.r:ℝ)+η/3 := by
  have hh : (w:ℝ) ≤ D.W M := Nat.cast_le.mpr h.2.2.1
  rw [div_lt_iff₀ (by linarith : 0 < (D.W M:ℝ)-w+1)]
  have hr := (hs.cut hp hη).2
  linarith [h.2.2.2,D.rate.1,mul_le_mul_of_nonneg_right
    (show (D.r:ℝ)+η/3 ≤ 1 by linarith) (Nat.cast_nonneg w)]

lemma width_threshold (D : Step p) (hη : 0 < η) (w : ℕ) :
    ∃ n : ℕ, ∀ M, n ≤ M → D.e.den ∣ M → D.b.den ∣ M → Fits D η w M := by
  obtain ⟨n,hn⟩ := exists_nat_gt
    ((max (w:ℝ) (w*3/η))/((D.e:ℝ)-D.b))
  refine ⟨n,?_⟩
  intro M hm he hb
  have h₁ := dim_exact D.nonneg hb
  have h₂ := dim_exact (D.nonneg.trans D.width.le) he
  have ht := congrArg (fun n : ℕ => (n:ℝ)) (D.add M)
  rw [Nat.cast_add,h₁,h₂] at ht
  have hw := (div_lt_iff₀ (sub_pos.mpr D.width)).mp
    (hn.trans_le (Nat.cast_le.mpr hm))
  have hs : max (w:ℝ) (w*3/η) < D.W M := by linarith
  refine ⟨h₁,h₂,Nat.cast_le.mp ((le_max_left _ _).trans hs.le),?_⟩
  rw [mul_comm η]
  exact (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hs)

lemma widths (L : List (Step p)) (hη : 0 < η) (w : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ D ∈ L, Fits D η w M := by
  have aux : ∃ B n : ℕ, 0 < B ∧ ∀ M, B ∣ M → n ≤ M → ∀ D ∈ L, Fits D η w M := by
    induction L with
    | nil => exact ⟨1,0,one_pos,by simp⟩
    | cons D L ih =>
      obtain ⟨B,n,hB,hh⟩ := ih
      obtain ⟨k,hk⟩ := width_threshold D hη w
      refine ⟨B*(D.e.den*D.b.den),n+k,mul_pos hB (mul_pos D.e.den_pos D.b.den_pos),?_⟩
      intro M hm hn T hT
      rcases List.mem_cons.mp hT with rfl|h
      · have hd := (dvd_mul_left _ _).trans hm
        exact hk _ (by omega) ((dvd_mul_right _ _).trans hd) ((dvd_mul_left _ _).trans hd)
      · exact hh M ((dvd_mul_right _ _).trans hm) (by omega) T h
  obtain ⟨B,n,hB,hh⟩ := aux
  exact ⟨B*(n+1),by positivity,hh _ (dvd_mul_right _ _) (by nlinarith)⟩

open Lean in
run_cmd do
  for n in #[``Step.W, ``Step.add, ``Fits, ``Fits.exact_width, ``Fits.ratio,
      ``width_threshold, ``widths] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
