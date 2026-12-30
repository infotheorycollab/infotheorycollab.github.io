import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CellGeometry
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.InputMoments
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Profile (Cell Space knot knot_bound knot_left knot_end prob pair pair_lag interpolate intensity)
open Quadratic (sign)
variable {b m k n R L : ℕ}
noncomputable section

open Translation (row cost energyAt avgEnergy retained coupled mix_energy)
open InfoTheory.Bridge (sum_pmf_mul_comp)
variable [NeZero b] [NeZero L] [NeZero R] {ρ q : ℝ}

open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Quadratic (lagMesh tScale timeMesh meshes)
variable {s T δ : ℝ}

open Quadratic (profileCurve curve_on corner_limit rankPair)
variable {x y : ℝ}

def observed (p : Path) (T x y : ℝ) (a : MaskIndex p T) (u : Word (sites p T a.1)) :=
  rankPair (timeMesh p T a.1) (lagMesh p a.1) (extract a.2 u) (x,y)

def startSite (p : Path) (T x : ℝ) (a : MaskIndex p T) :=
  location a.2 (initial p T x a.1)

theorem located_pair (p : Path) (hT : 0 < T) (hd : 0 < δ) (ht : (b:ℝ)*δ = T)
    (hx : x ∈ Set.Ico 0 T) (hy : 0 ≤ y) (i : Fin b) (hi : inside δ i.val x) :
    ∀ᶠ a : MaskIndex p T in typical p T, ∃ u v : Fin (sites p T a.1),
      u.val = startSite p T x a ∧ u.val + gap p T x y a = v.val ∧
      cellAt b u = i ∧ cellAt b v = i ∧ observed p T x y a = rawSigns u v := by
  have h₁ : Tendsto (fun j => ((initial p T x j:ℝ)+1)/timeMesh p T j) atTop (𝓝 x) :=
    corner_limit hx.1 (meshes p hT).1
  have h₂ := final_limit p hT hx.1 hy
  filter_upwards [(present_limit p hT hx.2 _ h₂).1,location_cell p hT hd ht i hx.2 hi _ h₁,
    location_cell p hT hd ht i hx.2 hi _ h₂] with a ha hu hv
  have hl : initial p T x a.1 < finalRank p T x y a.1 := by unfold finalRank; omega
  have hm := hl.trans ha
  refine ⟨siteAt a.2 ⟨_,hm⟩,siteAt a.2 ⟨_,ha⟩,?_,?_,hu hm,hv ha,?_⟩
  · rw [startSite,location,dif_pos hm]
  · rw [gap,location,dif_pos ha,location,dif_pos hm,Nat.add_sub_of_le]
    exact (siteAt a.2).monotone (Fin.mk_le_mk.mpr hl.le)
  funext z
  change ⌊x*timeMesh p T a.1⌋₊ + ⌊y*lagMesh p a.1⌋₊ + 1 < count a.2 at ha
  change ⌊x*timeMesh p T a.1⌋₊ < count a.2 at hm
  simp only [observed,rankPair,hx.1,hy,ha,and_self,ite_true,Quadratic.tileSigns,Quadratic.signs,
    Translation.bit,dif_pos hm,dif_pos ha,extract_site,rawSigns] <;> rfl

theorem block_distance (a : Fin L) (u v : Fin n) (h : blockAt a u = blockAt a v) :
    |(u.val:ℝ)-v.val| < L := by
  have hl (x y : Fin n) (hh : blockAt a x = blockAt a y) : (x.val:ℝ) < y.val+L := by
    suffices x.val < y.val+L by exact_mod_cast this
    by_cases hxy : y.val ≤ x.val
    · have := (block_iff a y x (Nat.add_sub_of_le hxy)).mp hh.symm
      omega
    omega
  rw [abs_lt]
  constructor <;> linarith [hl u v h,hl v u h.symm]

theorem separate (p : Path) (hT : 0 < T) (hx : x ∈ Set.Ico 0 T)
    (hy : y ∈ Set.Ico 0 T) (hne : x ≠ y) :
    ∀ᶠ a : MaskIndex p T in typical p T, ∀ u v : Fin (sites p T a.1),
      u.val = startSite p T x a → v.val = startSite p T y a →
      ∀ r : Fin (span p a.1), blockAt r u ≠ blockAt r v := by
  have hh := meshes p hT
  have h (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
      Tendsto (fun a : MaskIndex p T => (startSite p T t a:ℝ)*p.q a.1/timeMesh p T a.1)
        (typical p T) (𝓝 t) :=
    (present_limit p hT ht.2 (initial p T t) (corner_limit ht.1 hh.1)).2
  have hi := likely_index (samples p T)
  have he := ((h x hx).sub (h y hy)).abs.sub ((span_small p hT).comp hi)
  rw [sub_zero] at he
  filter_upwards [he.eventually (lt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hne))),
    hi.eventually p.survival,hi.eventually (hh.1.eventually (eventually_gt_atTop 0))]
    with a ha hq hm u v hu hv r hr
  dsimp only [Function.comp_apply] at ha
  rw [← hu,← hv,← sub_div,← sub_mul,abs_div,abs_mul,abs_of_pos hq.1,abs_of_pos hm] at ha
  exact (sub_pos.mp ha).not_ge (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (block_distance r u v hr).le hq.1.le) hm.le)

end

run_cmd do
  for result in #[``located_pair, ``block_distance, ``separate] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
