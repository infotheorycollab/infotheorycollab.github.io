import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ProxyAnalytic
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialPerron

/-! The analytic proxy equals the finite deficit on the physical axis. At negative arguments, finite positivity and the Perron inequality keep its real part nonnegative. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Spectral Context Matrix

variable {W : ℂ → List Bool → ℂ} {τ c R d : ℝ} {L : ℕ}

theorem ProxyWindow.real (h : ProxyWindow W τ c R L) (hd : |d| ≤ R) :
    (proxy W L d).re = (finitePressure L d).re -
      ((1-d)*(trialH (trialLaw W d) (7*L+1) - trialH (trialLaw W d) (7*L) +
        trialMean (trialLaw W d) (V L d)) - log 2) := by
  have ht : |d| < τ := by linarith [h.narrow,h.pos]
  have hv : trialPotential W L d = (trialMean (trialLaw W d) (V L d):ℂ) := by
    rw [trialPotential,trialMean,Complex.ofReal_sum]
    apply sum_congr rfl
    intro x _
    rw [(h.real_axis ht).2,V,Complex.ofReal_mul,real_potential]
  rw [proxy,h.kl_real (by omega : 7*L ≤ 7*L+1) hd,h.kl_real le_rfl hd,hv]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.sub_im,Complex.one_im,Nat.cast_add,Nat.cast_one]
  ring

theorem ProxyWindow.match_real (h : ProxyWindow W τ c R L)
    (hd : 0 ≤ d) (hu : d < 1) (hs : d ≤ R) {X : StationaryLaw} (hx : Source d X) :
    (proxy W L d).re = finiteDeficit L d (X.thinned hd hu) := by
  have he : trialLaw W d = (X.thinned hd hu).prob := by
    ext w
    simp [trialLaw,h.channel d hd hu X hx,cylinders]
  rw [h.real (by rwa [abs_of_nonneg hd]),he]
  rfl

theorem ProxyWindow.positive_real (h : ProxyWindow W τ c R L) (hd : |d| ≤ R) :
    0 ≤ (proxy W L d).re := by
  have hm : 0 < 7*L := by have := h.large; omega
  have hp (i : Word (7*L)) (a : Bool) : 0 < base (V L d) i a := by unfold base; positivity
  obtain ⟨t,r,ht,hr,he⟩ := perron_positive _ (transition_nonneg shift hp) _ hm
    (positive_power (shift_memory hm) hp)
  have hh : perturbation L d = defect (fun x => (V L d x:ℂ)) := by
    simp only [perturbation,V,real_potential]
  have ha := deletion_energy h.large (z := d) (by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (hd.trans h.radius).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  rw [hh] at ha
  have hu : 0 ≤ 1-d := sub_nonneg.mpr ((le_abs_self _).trans (hd.trans h.tiny.le))
  have hw := h.perron hd (V L d) ht hr he
  rw [h.real hd,finitePressure,hh,pressure_match hm ha ht hr he,Complex.ofReal_re,pressure]
  linarith [mul_le_mul_of_nonneg_left hw hu]

open Lean in
run_cmd do
  for nm in #[``ProxyWindow.real,``ProxyWindow.match_real,``ProxyWindow.positive_real] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
