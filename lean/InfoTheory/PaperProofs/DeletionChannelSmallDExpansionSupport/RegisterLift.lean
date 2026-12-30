import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PressureDisk
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.InterpolationEnergy

/-! Lifting potentials to a larger register by reading a suffix preserves the shift eigenvalue and controls the interpolation energy. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Context Reset Matrix Stretch

variable {m : ℕ}

def lastSites (h : m ≤ n) (i : Fin m) : Fin n := ⟨n-m+i.val,by omega⟩

def suffix (h : m ≤ n) (x : Word n) : Word m := x ∘ lastSites h

theorem lastSites_inj (h : m ≤ n) : Function.Injective (lastSites h) := by
  intro i j he
  have hh : n-m+i.val = n-m+j.val := congrArg (@Fin.val n) he
  exact Fin.ext (by omega)

theorem suffix_list (h : m ≤ n) (x : Word n) :
    List.ofFn (suffix h x) = (List.ofFn x).drop (n-m) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_drop]; omega
  · intro i hi hi'
    simp [suffix,lastSites]

theorem suffix_shift (h : m ≤ n) (x : Word n) (a : Bool) :
    suffix h (shift x a) = shift (suffix h x) a := by
  apply List.ofFn_injective
  rw [suffix_list,shift_list,shift_list,suffix_list,
    ← List.drop_append_of_le_length (by simp),List.drop_drop,List.drop_drop,Nat.add_comm 1]

theorem suffix_perron (h : m ≤ n) {v r : Word m → ℝ} {t : ℝ}
    (he : transition shift (base v) *ᵥ r = t • r) :
    transition shift (base (v ∘ suffix h)) *ᵥ (r ∘ suffix h) = t • (r ∘ suffix h) := by
  funext x
  have hh := congrFun he (suffix h x)
  rw [transition_apply] at hh ⊢
  simpa only [base,Function.comp_apply,suffix_shift,Pi.smul_apply] using hh

def lifted {L : ℕ} (h : 7*L ≤ n) (z : ℂ) (x : Word n) :=
  potential L (padded (suffix h x)) z

theorem small_lift {L : ℕ} (hl : 6 ≤ L) (h : 7*L ≤ n) {z : ℂ}
    (hz : ‖z‖ * n ≤ 7/100000000) : Small (lifted h z) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : ‖z‖ ≤ (1/1000:ℝ)/L := by
    rw [le_div_iff₀ (by positivity : 0 < (L:ℝ))]
    have hh : (L:ℝ) ≤ n := by exact_mod_cast (show L ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_left hh (norm_nonneg z)]
  intro p hp
  change n * normP p (fun x : Word n => potential L (padded (x ∘ lastSites h)) z) ≤ p/4096
  rw [coord_norm _ (lastSites_inj h) (fun y => potential L (padded y) z)]
  refine (mul_le_mul_of_nonneg_left (potential_norm hl hp hd) hn.le).trans ?_
  linarith [mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ p)]

open Lean in
run_cmd do
  for nm in #[``lastSites_inj,``suffix_list,``suffix_shift,``suffix_perron,``small_lift] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
