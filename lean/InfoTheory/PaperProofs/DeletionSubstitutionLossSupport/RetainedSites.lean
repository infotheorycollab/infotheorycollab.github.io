import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankPrefix
import Mathlib.Data.Finset.Sort
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
open Translation (bit rank rank_end selected_bit)
variable {b m k n R L : ℕ}
noncomputable section

def kept (u : Word n) := Finset.univ.filter (fun i => u i = true)

theorem kept_card (u : Word n) : (kept u).card = count u := by
  rw [kept,Bridge.count_sum,Finset.card_filter]

def siteAt (u : Word n) := (kept u).orderEmbOfFin (kept_card u)

theorem site_selected (u : Word n) (i : Fin (count u)) : u (siteAt u i) = true :=
  (Finset.mem_filter.mp ((kept u).orderEmbOfFin_mem _ i)).2

theorem rank_mono (u : Word n) : Monotone (rank u) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [rank,rank,Finset.sum_range_succ]
  exact Nat.le_add_right _ _

theorem rank_strict (u : Word n) {i : Fin n} (h : u i = true) {j : ℕ} (hj : i.val < j) :
    rank u i.val < rank u j := by
  refine lt_of_lt_of_le ?_ (rank_mono u (show i.val+1 ≤ j from hj))
  rw [rank,rank,Finset.sum_range_succ,Translation.bit,dif_pos i.isLt]
  simp [h]

theorem rank_site (u : Word n) (i : Fin (count u)) : rank u (siteAt u i).val = i.val := by
  let f (j : Fin (count u)) := rank u (siteAt u j).val
  have hf (j) : f j ∈ Finset.range (count u) := by
    rw [Finset.mem_range,← rank_end]
    exact rank_strict _ (site_selected u j) (siteAt u j).isLt
  have hm : StrictMono f := fun j k hjk =>
    rank_strict _ (site_selected u j) ((siteAt u).strictMono hjk)
  have hh := Finset.orderEmbOfFin_unique (Finset.card_range _) hf hm
  have ht := Finset.orderEmbOfFin_unique (Finset.card_range (count u))
    (fun j => Finset.mem_range.mpr j.isLt) (show StrictMono Fin.val from fun _ _ h => h)
  exact congrFun (hh.trans ht.symm) i

theorem site_lt (u : Word n) (i : Fin (count u)) (j : ℕ) :
    (siteAt u i).val < j ↔ i.val < rank u j := by
  rw [← rank_site u i]
  exact ⟨rank_strict _ (site_selected u i),fun h => lt_of_not_ge (fun h' => h.not_ge (rank_mono u h'))⟩

theorem extract_site (u x : Word n) (i : Fin (count u)) : extract u x i = x (siteAt u i) := by
  have h := selected_bit x u (siteAt u i).isLt (site_selected u i)
  rw [rank_site,Translation.bit,dif_pos i.isLt] at h
  exact h

theorem site_range (u : Word n) :
    Finset.univ.image (siteAt u) = kept u := Finset.image_orderEmbOfFin_univ _ _

end

run_cmd do
  for result in #[``kept_card, ``site_selected, ``rank_mono, ``rank_strict, ``rank_site, ``site_lt, ``extract_site, ``site_range] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
