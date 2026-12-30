import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileKnots
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

def node (P : Cell m) (j : ℕ) := knot P ⟨min j (m+1),by omega⟩

def corr (R : ℕ) (P : Cell m) (d : ℕ) :=
  (1-((d%R:ℕ):ℝ)/R)*node P (d/R)+((d%R:ℕ):ℝ)/R*node P (d/R+1)

theorem node_off (P : Cell m) {j : ℕ} (hj : m+1 ≤ j) : node P j = 0 := by
  unfold node
  rw [show (⟨min j (m+1),by omega⟩ : Fin (m+2)) = Fin.last (m+1) by
    ext; exact min_eq_right hj,knot_end]

theorem corr_off (P : Cell m) {d : ℕ} (hR : 0 < R) (hd : (m+1)*R ≤ d) :
    corr R P d = 0 := by
  have hj : m+1 ≤ d/R := (Nat.le_div_iff_mul_le hR).mpr hd
  rw [corr,node_off P hj,node_off P (show m+1 ≤ d/R+1 by omega)]
  ring

theorem corr_on (P : Cell m) (hR : 0 < R) (j : Fin (m+1)) {d : ℕ}
    (hd : d/R = j.val) : corr R P d = interpolate P j ((d:ℝ)/R-j.val) := by
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  have he : ((d%R:ℕ):ℝ) + R*(j.val:ℝ) = d := by
    rw [← hd]
    exact_mod_cast Nat.mod_add_div d R
  have he' : (d:ℝ)/R-j.val = ((d%R:ℕ):ℝ)/R := by field_simp; linarith
  have h1 : (⟨min j.val (m+1),by omega⟩ : Fin (m+2)) = j.castSucc :=
    Fin.ext (min_eq_left j.isLt.le)
  have h2 : (⟨min (j.val+1) (m+1),by omega⟩ : Fin (m+2)) = j.succ :=
    Fin.ext (min_eq_left j.isLt)
  simp only [corr,hd,node,h1,h2,interpolate,he']

theorem split_sum (R a : ℕ) (ha : a ≤ R) (x y : ℝ) :
    ∑ r : Fin R, (if r.val+a < R then x else y) = ((R:ℝ)-a)*x+a*y := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r+a < R then x else y)]
  nth_rw 1 [show R = R-a+a by omega]
  rw [Finset.sum_range_add]
  have h₁ : (∑ r ∈ Finset.range (R-a), if r+a < R then x else y) =
      ∑ _ ∈ Finset.range (R-a), x :=
    Finset.sum_congr rfl fun r hr => if_pos (by have := Finset.mem_range.mp hr; omega)
  have h₂ : (∑ r ∈ Finset.range a, if R-a+r+a < R then x else y) =
      ∑ _ ∈ Finset.range a, y :=
    Finset.sum_congr rfl fun _ _ => if_neg (by omega)
  rw [h₁,h₂]
  simp [Nat.cast_sub ha]

def within (P : Cell m) (i j : ℕ) :=
  if h : i+j < m+1 then pair P ⟨i,by omega⟩ ⟨i+j,h⟩ else 0

theorem within_sum (P : Cell m) (j : ℕ) :
    ∑ i : Fin (m+1), within P i.val j = (m+1:ℝ)*node P j := by
  by_cases hj : j < m+1
  · let r := pair P 0 ⟨j,hj⟩
    have he (i : Fin (m+1)) : within P i.val j = if i.val+j < m+1 then r else 0 := by
      unfold within
      split_ifs with h
      · exact pair_lag P _ _ h
      rfl
    have hn : node P j = (1-(j:ℝ)/(m+1))*r := by
      unfold node
      rw [show (⟨min j (m+1),by omega⟩ : Fin (m+2)) =
        (⟨j,hj⟩ : Fin (m+1)).castSucc by ext; exact min_eq_left hj.le]
      exact knot_left _ _
    simp_rw [he]
    rw [split_sum _ _ hj.le,hn,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [node_off P (le_of_not_gt hj),mul_zero]
  exact Finset.sum_eq_zero fun _ _ => dif_neg (by omega)

end

run_cmd do
  for result in #[``node_off, ``corr_off, ``corr_on, ``split_sum, ``within_sum] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
