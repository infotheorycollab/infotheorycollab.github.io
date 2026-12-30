import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GroupEnergy
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {n m k R : ℕ} {ρ q : ℝ}
noncomputable section

open Translation (row cost energyAt avgEnergy retained)
variable (hr : ρ ∈ Interior) (hq : q ∈ Interior)

theorem pick_iff (g : Fin n → ι) (i : ι) (x : Fin n) :
    x ∈ Set.range (pick g i) ↔ g x = i := by
  erw [pick,Finset.range_orderEmbOfFin]
  simp [fiber]

theorem site_iff (u : Word n) (x : Fin n) :
    x ∈ Set.range (siteAt u) ↔ u x = true := by
  rw [siteAt,Finset.range_orderEmbOfFin]
  simp [kept]

theorem common_sites (g : Fin n → ι) (i : ι) (u : Word n) :
    Set.range (siteAt u ∘ pick (g ∘ siteAt u) i) =
      Set.range (pick g i ∘ siteAt (partitions g u i)) := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨l,hl⟩ := (pick_iff g i _).mpr
      (show g (siteAt u (pick (g ∘ siteAt u) i j)) = i from pick_group (g ∘ siteAt u) i j)
    have hu : partitions g u i l = true := by
      rw [partitions_apply,Function.comp_apply,hl,site_selected u]
    obtain ⟨v,hv⟩ := (site_iff _ _).mpr hu
    exact ⟨v,by rw [Function.comp_apply,hv,hl] <;> rfl⟩
  rintro ⟨j,rfl⟩
  have hu : u (pick g i (siteAt (partitions g u i) j)) = true :=
    site_selected (partitions g u i) j
  obtain ⟨v,hv⟩ := (site_iff _ _).mpr hu
  have he : (g ∘ siteAt u) v = i := by rw [Function.comp_apply,hv,pick_group g]
  obtain ⟨l,hl⟩ := (pick_iff _ _ _).mpr he
  exact ⟨l,by rw [Function.comp_apply,hl,hv] <;> rfl⟩

theorem energy_reindex (P : ProbDist α) (w : α → Word n)
    {e : Fin k → Fin n} {f : Fin m → Fin n} (he : StrictMono e) (hf : StrictMono f)
    (h : Set.range e = Set.range f) :
    energyAt hr P (fun a => w a ∘ e) = energyAt hr P (fun a => w a ∘ f) := by
  have hm : k = m := by
    have eh := congrArg Set.ncard h
    simpa [Set.ncard_range_of_injective he.injective,Set.ncard_range_of_injective hf.injective] using eh
  subst m
  rw [(he.range_inj_of_wellFoundedLT hf).mp h]

theorem retained_groups (g : Fin n → ι) (w : ι → α → Word n) (P : ι → ProbDist α) (u : Word n) :
    energyAt hr (arrayLaw P) (retained u (joinGroups g w)) =
      ∑ i, energyAt hr (P i) (retained (partitions g u i) (subword g w i)) := by
  let v (i : ι) (a : α) := w i a ∘ siteAt u
  have he : retained u (joinGroups g w) = joinGroups (g ∘ siteAt u) v := by
    funext a j
    exact extract_site u (joinGroups g w a) j
  rw [he,energy_groups]
  apply Finset.sum_congr rfl
  intro i _
  have ht : retained (partitions g u i) (subword g w i) =
      fun a => w i a ∘ (pick g i ∘ siteAt (partitions g u i)) := by
    funext a j
    exact extract_site _ _ _
  rw [ht]
  exact energy_reindex hr _ (w i)
    ((siteAt u).strictMono.comp (pick _ i).strictMono)
    ((pick g i).strictMono.comp (siteAt _).strictMono) (common_sites g i u)

theorem mask_groups (g : Fin n → ι) (u : Word n) :
    (masks hq n).pmf u = ∏ i, (masks hq (size g i)).pmf (partitions g u i) := by
  simp only [masks,InfoTheory.Bridge.iidDist,partitions_apply,Function.comp_apply]
  rw [group_prod g]

theorem avg_groups (g : Fin n → ι) (w : ι → α → Word n) (P : ι → ProbDist α) :
    avgEnergy hr hq (arrayLaw P) (joinGroups g w) =
      ∑ i, avgEnergy hr hq (P i) (subword g w i) := by
  let Q := fun i => masks hq (size g i)
  let f := fun i (u : Word (size g i)) => energyAt hr (P i) (retained u (subword g w i))
  unfold avgEnergy
  simp_rw [retained_groups,mask_groups hq g]
  rw [Equiv.sum_comp (partitions g) (fun y => (∏ i, (Q i).pmf (y i)) * ∑ i, f i (y i))]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => marginal Q f i

end

run_cmd do
  for result in #[``pick_iff, ``site_iff, ``common_sites, ``energy_reindex, ``retained_groups, ``mask_groups, ``avg_groups] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
