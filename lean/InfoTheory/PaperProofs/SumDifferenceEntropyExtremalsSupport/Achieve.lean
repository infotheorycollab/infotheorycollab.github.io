import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Witness
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}
open Filter
open scoped Topology

theorem achieve_rates {e : α → ℤ} {s : Bool} {f g : α × α → β} {D : ℤ}
    (he : Function.Injective e) (hd : ∀ x, 0 ≤ e x ∧ e x ≤ D) (hD : 0 ≤ D)
    (hf : Represents e s f) (hg : Represents e (!s) g)
    {P : ProbDist α} {l u v w r V W : ℝ}
    (hl : l < nats P) (hu : u < nats ((P.prod P).map f) - nats P)
    (hv : nats ((P.prod P).map g) - nats P < v)
    (hw : ∀ U : ProbDist (α × α), U.fst = P → U.snd = P → nats (U.map g) - nats P < w)
    (hr : 0 < r) (hrl : r < l) (hru : r < u)
    (hv₀ : 0 ≤ v) (hw₀ : 0 ≤ w) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hv' : v < r*V) (hw' : w < r*W) :
    Achieves s V W := by
  intro ε hε
  obtain ⟨d,hd',hreg⟩ := exists_regular hl hu hv hw
  have ht := length_grows hr
  filter_upwards [ht.eventually hreg,ht.eventually (eventually_tuned D hD α β hr hrl hru hd'),
    ht.eventually (eventually_label α β hv₀ hV hv'),
    ht.eventually (eventually_label α β hw₀ hW hw'),
    ht.eventually (eventually_diameter hε hr),ht.eventually (eventually_rows (r := r) hε),
    eventually_gt_atTop 1] with N hx h₁ h₂ h₃ h₄ h₅ hn
  have hn' : 1 < (N:ℝ) := by exact_mod_cast hn
  have h := length_window hr hn'.le
  obtain ⟨hn₀,R,hR⟩ := hx
  obtain ⟨X⟩ := type_data he hd hf hg hR
  obtain ⟨C⟩ := X.prescribed hD (h₁ N h)
  have hL := h.log_bounds.1
  have herr := h₅ N hn' h
  refine ⟨⟨C.A,C.B,C.size,?_,C.inside,rare_increase C.unique herr,
    rare_increase C.typical herr,C.small.trans (h₂ N hn'.le hL),
    C.full.trans (h₃ N hn'.le hL)⟩⟩
  intro z hz
  exact ⟨(C.interval z hz).1,(C.interval z hz).2.trans
    (h₄ N (by linarith) hL)⟩

open Lean in
run_cmd do
  for n in #[``achieve_rates] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
