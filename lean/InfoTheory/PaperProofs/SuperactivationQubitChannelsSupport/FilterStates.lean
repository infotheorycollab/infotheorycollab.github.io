import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterAxes

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical


variable {J : Joint} {U V : Single}

lemma unit_of_left (hu : Uᴴ * U = 1) : IsUnit U :=
  ⟨⟨U,Uᴴ,mul_eq_one_comm.mp hu,hu⟩,rfl⟩

lemma Ext.of_normalize (hj : IsState (normalize J)) (hp : J.PosSemidef)
    (he : Ext (normalize J)) : Ext J := by
  have ht : J.trace ≠ 0 := by
    intro hz
    have hh := hj.2
    simp [normalize,hz] at hh
  have h := he.scale hp.trace_nonneg
  rwa [normalize,smul_smul,mul_inv_cancel₀ ht,one_smul] at h

lemma not_extendible (c : Chen) (hj : IsState J) (hk : ¬ K J)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hd : Diagonal (loc U V (witness (mix J (margin J))))) :
    ¬ Ext (twist (U * F (mix J (margin J))) V J) := by
  obtain ⟨ht,hp,_,_,hn,hs⟩ := at_margin c hj hk
  have he := hn 0 ht.1
  simp only [mix,sub_zero,Complex.ofReal_one,one_smul,Complex.ofReal_zero,zero_smul,
    add_zero] at he
  exact twist_excludes hp hu hv hd hs he

/-- Part 1 of the filtered Pauli reduction, quantifying over all nonsingular
reference filters and local unitaries. -/
theorem states (c : Chen) (a : Axes) (hj : IsState J) :
    K J ↔ ∀ G U V : Single, IsUnit G → Uᴴ * U = 1 → Vᴴ * V = 1 →
      K (normalize (twist (U*G) V J)) := by
  constructor
  · intro h G U V hg hu hv
    exact (h.2.twist_mem (U*G) hv).normalize_K (twist_ne hj ((unit_of_left hu).mul hg) hv)
  · intro h
    by_contra hk
    have hp := (at_margin c hj hk).2.1
    obtain ⟨hh,hr,hl⟩ := balanced hp
    obtain ⟨U,V,hu,hv,hd⟩ := a _ hh _ hr hl
    have he := h _ U V (F_spec hp).1.isUnit hu hv
    exact not_extendible c hj hk hu hv hd
      (Ext.of_normalize he.1 (dephase_psd (loc_psd hj.1 _ _)) he.2)

/-- The chosen normalization gives the same depolarizing margin when
the reference marginal is maximally mixed. -/
theorem preserve (c : Chen) (hj : IsState J) (hk : ¬ K J)
    (hm : trR J = (2:ℂ)⁻¹ • (1:Single))
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hd : Diagonal (loc U V (witness (mix J (margin J))))) :
    let Y := twist (U * F (mix J (margin J))) V J
    IsState Y ∧ ¬ K Y ∧ margin Y = margin J := by
  obtain ⟨ht,hp,he,_,hn,hs⟩ := at_margin c hj hk
  have ha := filter_norm hp hu
  have hy := twist_state ha hv hj hm
  refine ⟨hy,fun h => not_extendible c hj hk hu hv hd h.2,margin_eq ht ?_ ?_⟩
  · refine ⟨mix_state hy (Set.Ioo_subset_Icc_self ht),?_⟩
    rw [← twist_mix ha hv]
    exact he.2.twist_mem _ hv
  · intro s hs' h
    rw [← twist_mix ha hv] at h
    exact twist_excludes hp hu hv hd hs (hn s hs'.2) h.2

open Lean in
run_cmd do
  for n in #[``unit_of_left, ``Ext.of_normalize, ``not_extendible, ``states, ``preserve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
