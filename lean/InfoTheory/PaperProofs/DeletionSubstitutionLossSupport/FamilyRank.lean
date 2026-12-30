import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Observed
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

open MeasureTheory
open Quadratic (domain rank_abs)
variable {B : ℝ}

theorem inside_ae (hd : 0 < δ) (ht : (k:ℝ)*δ = T) :
    ∀ᵐ x : ℝ ∂volume, x ∈ Set.Ico 0 T → ∃ i : Fin k, inside δ i.val x := by
  have he : ∀ᵐ x : ℝ ∂volume, ∀ i : ℕ, x ≠ i*δ :=
    ae_all_iff.mpr fun i => Measure.ae_ne volume _
  filter_upwards [he] with x hx h
  have hx' := div_nonneg h.1 hd.le
  have hu : ⌊x/δ⌋₊ < k :=
    (Nat.floor_lt hx').mpr ((div_lt_iff₀ hd).mpr (ht.symm ▸ h.2))
  exact ⟨⟨_,hu⟩,lt_of_le_of_ne (Nat.floor_le hx')
    (fun e => hx _ ((div_eq_iff hd.ne').mp e.symm)),Nat.lt_floor_add_one _⟩

theorem interior_ae (hd : 0 < δ) (hs : 0 < s) (ht : (b:ℝ)*δ = T)
    (hB : ((m:ℝ)+1)*s = B) :
    ∀ᵐ z : ℝ × ℝ ∂volume, z ∈ domain T B →
      ∃ i : Fin b, ∃ j : Fin (m+1), inside δ i.val z.1 ∧ inside s j.val z.2 := by
  have h₁ : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ∈ Set.Ico 0 T → ∃ i : Fin b, inside δ i.val z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (inside_ae hd ht)
  have h₂ : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ∈ Set.Ico 0 B → ∃ j : Fin (m+1), inside s j.val z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (inside_ae hs (by push_cast; exact hB))
  filter_upwards [h₁,h₂] with z hx hy hz
  obtain ⟨i,hi⟩ := hx hz.1
  obtain ⟨j,hj⟩ := hy hz.2
  exact ⟨i,j,hi,hj⟩

theorem distinct_ae :
    ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ)), z.1.1 ≠ z.2.1 := by
  apply (Measure.ae_prod_iff_ae_ae _).mpr
  · filter_upwards with z
    have h : ∀ᵐ w : ℝ × ℝ ∂volume, w.1 ≠ z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume _)
    exact h.mono fun _ hw => Ne.symm hw
  exact (measurableSet_eq_fun (measurable_fst.comp measurable_fst)
    (measurable_fst.comp measurable_snd)).compl

theorem inside_curve (hd : 0 < δ) (hs : 0 < s) (P : Space b m) (i : Fin b) (j : Fin (m+1))
    (hi : inside δ i.val x) (hj : inside s j.val y) :
    profileCurve δ s P (x,y) = interpolate (P i) j (y/s-j.val) :=
  curve_on hd hs P (i,j) ⟨⟨(le_div_iff₀ hd).mp hi.1.le,(div_lt_iff₀ hd).mp hi.2⟩,
    ⟨(le_div_iff₀ hs).mp hj.1.le,(div_lt_iff₀ hs).mp hj.2⟩⟩

theorem family_rank (p : Path) (hT : 0 < T) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B) (P : Space b m) :
    Translation.RankInput p T B (family p T s P) (profileCurve δ s P) := by
  unfold Translation.RankInput Quadratic.RankMoments
  have hi := interior_ae hd hs ht hB
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hi,Measure.quasiMeasurePreserving_snd.ae hi,
    distinct_ae] with z hz hw hne h₁ h₂
  obtain ⟨i,j,hi,hj⟩ := hz h₁
  obtain ⟨i',j',hi',hj'⟩ := hw h₂
  have hu := likely_mean (samples p T) _ (C := 1)
    (fun _ => unit_mean _ _ fun _ => rank_abs _ _ _ _)
    (observed_limit p hT hd hs ht P h₁.1 h₁.2.1 i j hi hj)
  have hv := likely_mean (samples p T) _ (C := 1)
    (fun _ => unit_mean _ _ fun _ => rank_abs _ _ _ _)
    (observed_limit p hT hd hs ht P h₂.1 h₂.2.1 i' j' hi' hj')
  have ha := likely_mean (samples p T) _ (C := 1)
    (fun _ => unit_mean _ _ fun _ => by
      rw [abs_mul]
      exact mul_le_one₀ (rank_abs _ _ _ _) (abs_nonneg _) (rank_abs _ _ _ _))
    (observed_product p hT hd hs ht P h₁.1 h₁.2.1 h₂.1 h₂.2.1 hne i i' j j' hi hj hi' hj')
  rw [← inside_curve hd hs P i j hi hj] at hu ha
  rw [← inside_curve hd hs P i' j' hi' hj'] at hv ha
  simp only [ProbDist.prod,Fintype.sum_prod_type,mul_assoc (Translation.maskLaw _ _ |>.pmf _),← Finset.mul_sum]
  exact ⟨hu,hv,ha⟩

end

run_cmd do
  for result in #[``inside_ae, ``interior_ae, ``distinct_ae, ``inside_curve, ``family_rank] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
