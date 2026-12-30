import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Useful
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Dyadic

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {v : V}
  {r t u α : ℝ}

def offsetMass (r : ℝ) := dyadic r ^ 2 + 3*(r-dyadic r)^2
def offsetBias (r : ℝ) := threeBias r (offsetMass r)
def psi (r : ℝ) := max (D4 r) (offsetBias r)

lemma usefulFirst (hv : v ≠ 0) (hr : 0 < r) (hr' : r ≤ 1/4) :
    ∃ P, Useful v r (offsetBias r) P := by
  obtain ⟨hd,hp,hp'⟩ := dyadic_bounds hr hr'
  have hpos := dyadic_pos r
  have hc : 0 ≤ (r-dyadic r)/dyadic r ∧ (r-dyadic r)/dyadic r ≤ 1 :=
    ⟨div_nonneg (by linarith) hpos.le,(div_le_iff₀ hpos).mpr (by linarith)⟩
  apply usefulOffset hv hd (by norm_num : (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1) hc
  · unfold dyadic
    field_simp <;> ring
  · unfold offsetMass dyadic
    field_simp <;> ring

lemma usefulSecond (hv : v ≠ 0) (hr : 0 < r) (hr' : r < 1/4) :
    ∃ t, 0 < t ∧ ∃ P, Useful v r t P := by
  have hb : 0 ≤ 2*r ∧ 2*r ≤ 1 := by constructor <;> linarith
  refine ⟨threeBias r (2*r^3), ?_, usefulOffset hv (by decide : 2 ≤ 2) hb hb (by ring) (by ring)⟩
  have hx := pow_lt_pow_left₀ (by linarith : 2*r < 1-2*r) hb.1 (by decide : (3:ℕ) ≠ 0)
  unfold threeBias
  linarith

def Law.blend {X : Type} (P Q : Law X) {α : ℝ} (h : 0 ≤ α ∧ α ≤ 1) : Law X where
  avg f := α * P.avg f + (1-α)*Q.avg f
  const c := by rw [P.const,Q.const]; ring
  add f g := by rw [P.add,Q.add]; ring
  scale a f := by rw [P.scale,Q.scale]; ring
  mono hfg := add_le_add (mul_le_mul_of_nonneg_left (P.mono hfg) h.1)
    (mul_le_mul_of_nonneg_left (Q.mono hfg) (sub_nonneg.mpr h.2))

lemma Useful.blend {P Q : Law (V → Bool)} (hp : Useful v r t P)
    (hq : Useful v r u Q) (ha : 0 ≤ α ∧ α ≤ 1) :
    Useful v r (α*t + (1-α)*u) (P.blend Q ha) := by
  constructor
  · intro S h
    simp only [Law.blend,hp.low S h,hq.low S h]; ring
  · intro S h hs
    simp only [Law.blend,hp.triple S h hs,hq.triple S h hs]
  · intro S h hs
    simp only [Law.blend,hp.quad S h hs,hq.quad S h hs]; ring

theorem usefulNoise (hv : v ≠ 0) (hr : 0 < r) (hr' : r < 1/4) :
    ∃ P, Useful v r (max (offsetBias r) 0) P := by
  obtain ⟨P,hp⟩ := usefulFirst hv hr hr'.le
  rcases le_or_gt 0 (offsetBias r) with h|h
  · rw [max_eq_left h]; exact ⟨P,hp⟩
  obtain ⟨t,ht,Q,hq⟩ := usefulSecond hv hr hr'
  have hh : 0 < t-offsetBias r := by linarith
  have ha : 0 ≤ t/(t-offsetBias r) ∧ t/(t-offsetBias r) ≤ 1 :=
    ⟨by positivity,(div_le_iff₀ hh).mpr (by linarith)⟩
  have hb := hp.blend hq ha
  have he : t/(t-offsetBias r)*offsetBias r + (1-t/(t-offsetBias r))*t = 0 := by
    field_simp; ring
  rw [max_eq_right h.le,← he]
  exact ⟨_,hb⟩

open Lean in
run_cmd do
  for nm in #[``usefulFirst, ``usefulSecond, ``Useful.blend, ``usefulNoise] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
