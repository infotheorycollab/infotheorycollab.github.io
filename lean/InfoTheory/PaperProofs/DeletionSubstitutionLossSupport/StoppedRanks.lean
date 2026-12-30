import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RetainedSites
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {n m k R : ℕ} {ρ q : ℝ}
noncomputable section

open Translation (rank rank_left rank_end)
open Bridge (count_sum)

theorem site_unique (u : Word n) (i : Fin n) (hi : u i = true)
    (r : Fin (count u)) (hr : rank u i.val = r.val) : siteAt u r = i := by
  rcases lt_trichotomy (siteAt u r) i with h|h|h
  · have hs := rank_strict u (site_selected u r) (show (siteAt u r).val < i.val from h)
    rw [rank_site,hr] at hs
    exact (lt_irrefl _ hs).elim
  · exact h
  have hs := rank_strict u hi (show i.val < (siteAt u r).val from h)
  rw [rank_site,hr] at hs
  exact (lt_irrefl _ hs).elim

def stop (q : ℝ) (j : ℕ) (u : Word n) :=
  if h : j < count u then (j:ℝ)+1-((siteAt u ⟨j,h⟩).val+1)*q
  else (count u:ℝ)-n*q

theorem stop_early (u : Word n) (v : Word m) {j : ℕ} (hj : j < count u) :
    stop q j (Fin.append u v) = stop q j u := by
  have hp : j < count (Fin.append u v) := by rw [count_append]; omega
  let i := siteAt u ⟨j,hj⟩
  have hi : Fin.append u v (i.castAdd m) = true := by
    rw [Fin.append_left]
    exact site_selected _ _
  have he : rank (Fin.append u v) (i.castAdd m).val = j := by
    rw [Fin.val_castAdd,rank_left u v i.isLt.le]
    exact rank_site _ _
  rw [stop,dif_pos hp,stop,dif_pos hj,site_unique _ _ hi ⟨j,hp⟩ he]
  rfl

theorem stop_late (u : Word n) (z : Bool) {j : ℕ} (hj : count u ≤ j) :
    stop q j (Fin.append u (bit z)) = stop q j u + ((if z then (1:ℝ) else 0)-q) := by
  let v := Fin.append u (bit z)
  have hv : count v = count u + if z then 1 else 0 := by
    rw [show v = Fin.append u (bit z) from rfl,count_append,count_sum (bit z),Fin.sum_univ_one]
    rfl
  rw [stop.eq_def q j u,dif_neg (not_lt.mpr hj)]
  change stop q j v = _
  unfold stop
  split_ifs with h h' hz
  · have he : j = count u := by rw [hv] at h; split at h <;> omega
    let i := Fin.natAdd n (0 : Fin 1)
    have hi : v i = true := by
      rw [show v = Fin.append u (bit z) from rfl,show i = Fin.natAdd n (0 : Fin 1) from rfl,
        Fin.append_right]
      exact h'
    have hr : rank v i.val = j := by
      change rank (Fin.append u (bit z)) n = j
      rw [rank_left u _ le_rfl,rank_end,he]
    rw [site_unique v i hi ⟨j,h⟩ hr,show i.val = n by simp [i],he]
    ring
  · simp [hv,h'] at h
    omega
  · rw [hv,if_pos hz]
    push_cast
    ring
  · rw [hv,if_neg hz]
    push_cast
    ring

end

run_cmd do
  for result in #[``site_unique, ``stop_early, ``stop_late] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
