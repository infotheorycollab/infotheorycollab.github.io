import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Tiles

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open MeasureTheory
variable {d : ℕ}

def Separated (b : PeriodBasis d) (X : Set (Source d)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x-y ∈ periodGroup b → x = y

noncomputable def density (b : PeriodBasis d) (X : Set (Source d)) :=
  (X.ncard : ℝ) / detVol b

variable {b c : PeriodBasis d} (r : Reps b c)
def expand (X : Set (Source d)) := (fun u : Source d × Source d => u.1 + u.2) '' (X ×ˢ r.pts)

theorem Reps.pt {z : Source d} (hz : z ∈ r.pts) : z ∈ periodGroup b := r.mem ⟨z,hz⟩

theorem reps_cancel {X : Set (Source d)} (h : Separated b X)
    {x y u v : Source d} (hx : x ∈ X) (hy : y ∈ X) (hu : u ∈ r.pts) (hv : v ∈ r.pts)
    (he : (x+u)-(y+v) ∈ periodGroup c) : x = y ∧ u = v := by
  have h₁ : x-y ∈ periodGroup b := by
    rw [show x-y = ((x+u)-(y+v))-(u-v) by abel]
    exact (periodGroup b).sub_mem (r.sub he) ((periodGroup b).sub_mem (r.pt hu) (r.pt hv))
  have h₂ := h x hx y hy h₁
  exact ⟨h₂,r.sep u hu v hv (by simpa [h₂] using he)⟩

theorem expand_separated {X : Set (Source d)} (h : Separated b X) :
    Separated c (expand r X) := by
  rintro _ ⟨⟨x,u⟩,⟨hx,hu⟩,rfl⟩ _ ⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩ he
  obtain ⟨rfl,rfl⟩ := reps_cancel r h hx hy hu hv he
  rfl

theorem expand_density {X : Set (Source d)} (h : Separated b X) :
    density c (expand r X) = density b X := by
  have inj : Set.InjOn (fun u : Source d × Source d => u.1+u.2) (X ×ˢ r.pts) := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩ ⟨y,v⟩ ⟨hy,hv⟩ (he : x+u = y+v)
    exact Prod.ext_iff.mpr (reps_cancel r h hx hy hu hv (by rw [he]; simp))
  have pos : 0 < (r.pts.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos r.fin).mpr r.ne
  unfold density expand
  rw [inj.ncard_image, Set.ncard_prod, Nat.cast_mul, volume_index r, mul_comm,
    mul_div_mul_left _ _ pos.ne']

theorem expand_sites (X : Set (Source d)) : sites c (expand r X) = sites b X := by
  ext p
  constructor
  · rintro ⟨_,⟨⟨x,u⟩,⟨hx,hu⟩,rfl⟩,he⟩
    change p-(x+u) ∈ periodGroup c at he
    refine ⟨x,hx,?_⟩
    rw [← sub_sub] at he
    simpa using (periodGroup b).add_mem (r.sub he) (r.pt hu)
  · rintro ⟨x,hx,he⟩
    have hu : p-x ∈ sites c r.pts := by rw [r.spans]; exact he
    obtain ⟨u,h₁,h₂⟩ := hu
    exact ⟨x+u,⟨(x,u),⟨hx,h₁⟩,rfl⟩,by rw [← sub_sub]; exact h₂⟩


theorem period_enlargement (b : PeriodBasis d) (X : Set (Source d))
    (hx : X.Finite) (hn : X.Nonempty) (hsep : Separated b X) (K : ℝ) :
    let L := K * coverRadius (sites b X)
    ∃ (k : ℕ) (hk : 0 < k) (Y : Set (Source d)),
      let c := enlarged b k hk
      2 ≤ k ∧ Y.Finite ∧ Y.Nonempty ∧ Separated c Y ∧ sites c Y = sites b X ∧
      density c Y = density b X ∧ spatialMean c (sites c Y) = spatialMean b (sites b X) ∧
      (∀ z ∈ periodGroup c, z ≠ 0 → L < ‖z‖) ∧
      (∀ x y, dist x y ≤ L → x-y ∈ periodGroup c → x = y) := by
  obtain ⟨k,hk,h₂,hsub,hgap,hfree⟩ := enlarged_separation b (K * coverRadius (sites b X))
  obtain ⟨r⟩ := reps_exist _ _ hsub
  refine ⟨k,hk,expand r X,h₂,(hx.prod r.fin).image _,(hn.prod r.ne).image _,
    expand_separated r hsep,expand_sites r X,expand_density r hsep,?_,hgap,hfree⟩
  rw [expand_sites r]
  exact mean_index r X

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
