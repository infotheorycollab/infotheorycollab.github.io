import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputDisk
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RawConvolution
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunStart
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SelectFamily
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FairLaw

/-! The frequency of output runs per input symbol. Comparing the first change at adjacent retained symbols avoids differentiating a parameterized infinite sum. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open scoped Topology
open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {X : StationaryLaw} {p q : RunLaw} {μ ν d t : ℝ}

theorem frequency (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) :
    (1-d)/ν = 2*(1-p.pgf d) / (2*μ*(1+p.pgf d)) := by
  have hm := h.pos
  have hp := (p.pgf_bound hd hu.le).1
  have hr := h.changed_zero hd hu false []
  rw [show changed (X.thinned hd hu) false [] 0 = q.tail 0/(2*ν) from hq.first false 0,
    q.tail_zero] at hr
  have hf := h.observe_first hd hu (!false)
  apply (eq_div_iff (by positivity : 2*μ*(1+p.pgf d) ≠ 0)).mpr
  calc
    _ = (2*((1-d)*transform d p.tail)) * (2*μ*((1+p.pgf d)*observe X d (!false) [!false])) := by
      rw [show (1-d)/ν = 2 * (1-d) * (1/(2*ν)) by ring,hr]
      ring
    _ = _ := by rw [hf,p.tail_transform hd hu]; field_simp

def factor (T : ℂ → ℂ) (z : ℂ) :=
  let u := rawC center (T z) z 0
  2*(1-u) / (normalizer (affine center) (T z)*(1+u))

theorem factor_real {T : ℂ → ℂ} (ht : T d = (t:ℂ)) (hm : Matches (affine center) t p)
    (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) : factor T d = (((1-d)/ν:ℝ):ℂ) := by
  simp only [factor,ht,raw_real hm,raw_zero p hd hu,normalizer_real hm h,frequency h hd hu hq]
  push_cast
  rfl

theorem factor_zero {T : ℂ → ℂ} (ht : T 0 = 0) : factor T 0 = 1/2 := by
  have hm := normalizer_real (affine_zero center) fair_residual
  simp [factor,ht,hm,rawC,rawCTerm]

theorem factor_analytic {T : ℂ → ℂ} (ht : T 0 = 0) (ha : AnalyticAt ℂ T 0) :
    AnalyticAt ℂ (factor T) 0 := by
  obtain ⟨δ,b,h⟩ := disk_exists ha ht (by norm_num : (1:ℝ) < 3/2) (by norm_num)
  obtain ⟨r,hr,hv⟩ := affine_envelope center
  have hu := (h.raw_diff center 0).analyticAt
    ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using h.rad) : region δ ∈ 𝓝 0)
  have hn := hv.norm_diff.analyticAt
    ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa [ht] using hr) : region r ∈ 𝓝 (T 0))
  have hm := normalizer_real (affine_zero center) fair_residual
  exact (analyticAt_const.mul (analyticAt_const.sub hu)).div
    ((hn.comp ha).mul (analyticAt_const.add hu)) (by norm_num [ht,hm,raw_at_zero])

open Lean in
run_cmd do
  for nm in #[``frequency,``factor_real,``factor_zero,``factor_analytic] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
