module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SharpComplexityPurePfOde

def drift (z r x : ℝ) := ((z-1)/(z+r))*x
def jump (r s : ℝ) := (r-s)/(1+s)
def score (s m x : ℝ) := (m-x)/s

theorem rk_affine (c d M W h x : ℝ) :
    let v := fun a : ℝ => c*a+d
    (h+W)*v x - 2*W*v (x+M*v x) + W*v (x+2*M*v x) = h*v x := by
  dsimp
  ring

theorem advance {z r s : ℝ} (hr : z+r ≠ 0) (hs : z+s ≠ 0)
    (ht : 1+s ≠ 0) (x : ℝ) :
    drift z s (x+jump r s*drift z r x) = (1+jump r s)*drift z r x := by
  unfold drift jump
  field_simp
  ring

def beta (b c h : ℝ) := (c-b-h)/b

theorem second (x b c h v : ℝ) (hb : b ≠ 0) :
    x+b*v + (h-beta b c h)*v + beta b c h*((1+b)*v) = x+c*v := by
  unfold beta
  field_simp
  ring

theorem distinct_times {z r s u : ℝ} (hr : r > s) (hs : s > u)
    (hu : 0 ≤ u) (hz : 0 < z+u) (x h W h₂ : ℝ) :
    let b := jump r s
    let c := jump r u
    let a := beta b c h
    let v₀ := drift z r x
    let x₁ := x+b*v₀
    let v₁ := drift z s x₁
    let x₂ := x₁+(h-a)*v₀+a*v₁
    let v₂ := drift z u x₂
    0 < b ∧ b < c ∧ (h-a)+a = h ∧ h₂+W*((c-b)-c+b) = h₂ ∧
      x₂ + h₂*v₂ + W*((c-b)*v₀-c*v₁+b*v₂) = x₂+h₂*v₂ := by
  have hb : 0 < jump r s := div_pos (by linarith) (by linarith)
  have hc : jump r s < jump r u := by
    unfold jump
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith only [mul_pos (show 0 < 1+r by linarith) (sub_pos.mpr hs)]
  have hr' : z+r ≠ 0 := by linarith
  have first := advance hr' (show z+s ≠ 0 by linarith) (by linarith) x
  have last := advance hr' hz.ne' (by linarith) x
  dsimp only
  refine ⟨hb, hc, by ring, by ring, ?_⟩
  rw [first, second _ _ _ _ _ hb.ne', last]
  ring

theorem score_shift (x m k ρ s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0)
    (h : t = ρ*s - (ρ-1)) :
    score t k (ρ*x + (ρ-1)*score s m x) - score s m x = (k-ρ*m)/t := by
  unfold score
  subst t
  field_simp
  ring

theorem pair_cancel (x y m k ρ s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0)
    (h : t = ρ*s - (ρ-1)) :
    score t k (ρ*x+(ρ-1)*score s m x) - score s m x =
    score t k (ρ*y+(ρ-1)*score s m y) - score s m y := by
  rw [score_shift _ _ _ _ _ _ hs ht h, score_shift _ _ _ _ _ _ hs ht h]

end InfoTheory.PaperProofs.SharpComplexityPurePfOde
