import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RawIntegral
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory MeasureTheory Filter Topology
variable {b m k R L : ℕ} {δ s H h : ℝ}
noncomputable section

theorem band_tile (hH : 0 < H) (R i : ℕ) {x : ℝ} :
    x ∈ bandCell (R/H) i ↔ ∃ r : Fin R, x ∈ tile H (i*R+r.val) := by
  have hi : bandCell (R/H) i = Set.Ico (((i*R:ℕ):ℝ)/H) (((i*R+R:ℕ):ℝ)/H) := by
    unfold bandCell
    push_cast
    rw [add_mul,one_mul,mul_div_assoc,add_div,mul_div_assoc]
  rw [hi]
  constructor
  · intro hx
    have hz : 0 ≤ x := le_trans (by positivity) hx.1
    have h0 := (Nat.le_floor_iff (mul_nonneg hz hH.le)).mpr ((div_le_iff₀ hH).mp hx.1)
    have h1 := (Nat.floor_lt (mul_nonneg hz hH.le)).mpr ((lt_div_iff₀ hH).mp hx.2)
    exact ⟨⟨⌊x*H⌋₊-i*R,by omega⟩,(tile_iff hH).mpr ⟨hz,(Nat.add_sub_of_le h0).symm⟩⟩
  rintro ⟨r,hr⟩
  obtain ⟨hz,he⟩ := (tile_iff hH).mp hr
  rw [Set.mem_Ico,div_le_iff₀ hH,lt_div_iff₀ hH,
    ← Nat.le_floor_iff (mul_nonneg hz hH.le),← Nat.floor_lt (mul_nonneg hz hH.le)]
  omega

theorem decomposed_box (z : Word k) (hH : 0 < H) (hh : 0 < h)
    (R L : ℕ) (u : Bins b m) (t : ℝ × ℝ) :
    (boxSet (R/H) (L/h) u).indicator (tileSigns z H h) t =
      ∑ r : Fin R, ∑ d : Fin L, (box H h (u.1.val*R+r.val) (u.2.val*L+d.val)).indicator
        (fun _ => signs z (u.1.val*R+r.val) (u.2.val*L+d.val)) t := by
  have hi : t ∈ boxSet (R/H) (L/h) u ↔ ∃ r : Fin R, ∃ d : Fin L,
      t ∈ box H h (u.1.val*R+r.val) (u.2.val*L+d.val) := by
    simp only [boxSet,box,Set.mem_prod,band_tile hH,band_tile hh]
    aesop
  by_cases ht : t ∈ boxSet (R/H) (L/h) u
  · obtain ⟨r,d,hr,hd⟩ := hi.mp ht
    rw [Set.indicator_of_mem ht,Finset.sum_eq_single r,Finset.sum_eq_single d,
      Set.indicator_of_mem (show t ∈ box H h _ _ from ⟨hr,hd⟩)]
    · exact signs_on z hH hh _ _ ⟨hr,hd⟩
    · intro j _ hj
      apply Set.indicator_of_notMem
      intro hv
      exact hj (Fin.ext (Nat.add_left_cancel (((tile_iff hh).mp hv.2).2.symm.trans
        ((tile_iff hh).mp hd).2)))
    · simp
    · intro i _ hi'
      apply Finset.sum_eq_zero
      intro j _
      apply Set.indicator_of_notMem
      intro hv
      exact hi' (Fin.ext (Nat.add_left_cancel (((tile_iff hH).mp hv.1).2.symm.trans
        ((tile_iff hH).mp hr).2)))
    · simp
  rw [Set.indicator_of_notMem ht]
  exact (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Set.indicator_of_notMem (fun h => ht (hi.mpr ⟨i,j,h⟩)) _).symm

def idealStat (δ s : ℝ) (R L : ℕ) (z : Word k) : EuclideanSpace ℝ (Bins b m) :=
  WithLp.toLp 2 fun u => √(δ*s)/(R*(L:ℝ)) *
    ∑ r : Fin R, ∑ d : Fin L, signs z (u.1.val*R+r.val) (u.2.val*L+d.val)

def idealGrid (H h δ s : ℝ) (R L : ℕ) (u : Bins b m) :=
  (boxSet (R/H) (L/h) u).indicator (fun _ => √(δ*s)/(R/H*(L/h)))

theorem ideal_integral (z : Word k) (hH : 0 < H) (hh : 0 < h)
    (R L : ℕ) (u : Bins b m) :
    Integrable (fun t => idealGrid H h δ s R L u t * tileSigns z H h t) ∧
    (∫ t, idealGrid H h δ s R L u t * tileSigns z H h t) =
      idealStat δ s R L z u := by
  let f (r : Fin R) (d : Fin L) := (box H h (u.1.val*R+r.val) (u.2.val*L+d.val)).indicator
      (fun _ => signs z (u.1.val*R+r.val) (u.2.val*L+d.val))
  let c := √(δ*s)/(R/H*(L/h))
  have he : (fun t => idealGrid H h δ s R L u t * tileSigns z H h t) =
      (fun t => c * ∑ r, ∑ d, f r d t) := by
    ext t
    rw [← show (boxSet (R/H) (L/h) u).indicator (tileSigns z H h) t =
      ∑ r, ∑ d, f r d t from decomposed_box z hH hh R L u t]
    by_cases h : t ∈ boxSet (R/H) (L/h) u <;> simp [idealGrid,h,c]
  have hi (r d) : Integrable (f r d) :=
    (integrable_indicator_iff (box_meas _ _ _ _)).mpr
      (integrableOn_const (box_finite H h _ _).ne)
  have hr (r) : Integrable (fun t => ∑ d, f r d t) :=
    integrable_finsetSum _ fun d _ => hi r d
  rw [he]
  refine ⟨(integrable_finsetSum _ fun r _ => hr r).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun r _ => hr r)]
  change _ = √(δ*s)/(R*(L:ℝ)) *
    ∑ r : Fin R, ∑ d : Fin L, signs z (u.1.val*R+r.val) (u.2.val*L+d.val)
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_finsetSum _ fun d _ => hi r d,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold f c
  rw [integral_indicator_const _ (box_meas _ _ _ _),box_mass hH hh,smul_eq_mul]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

end

run_cmd do
  for result in #[``band_tile, ``decomposed_box, ``ideal_integral] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
