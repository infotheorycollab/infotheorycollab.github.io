import Mathlib.MeasureTheory.Function.Floor
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Disc
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Filter Topology Finset

def cell (n i : ℕ) := {c : ℝ | ⌊(c-1)*n⌋₊ = i}
def node (n i : ℕ) := 1+(i:ℝ)/n
def quant (n : ℕ) (c : ℝ) := node n ⌊(c-1)*n⌋₊
def weight (μ : Measure ℝ) (n i : ℕ) := μ.real (cell n i)

variable {n i : ℕ} {c : ℝ} {μ : Measure ℝ}
theorem index_le (hc : c ∈ Set.Icc (1:ℝ) 2) (n : ℕ) : ⌊(c-1)*n⌋₊ ≤ n := by
  have h : (c-1)*n ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [hc.2])
  exact Nat.floor_le_of_le h

theorem node_mem (hn : 0 < n) (hi : i ≤ n) : node n i ∈ Set.Icc (1:ℝ) 2 := by
  have he : (i:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hi)
  unfold node
  constructor <;> linarith [show (0:ℝ) ≤ i/n by positivity]

theorem quant_le (hc : 1 ≤ c) (hn : 0 < n) : quant n c ≤ c := by
  unfold quant node
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  exact Nat.floor_le (mul_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg _))

theorem quant_limit (hc : 1 ≤ c) : Tendsto (fun n => quant n c) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ => c-1/(n:ℝ)) atTop (𝓝 c) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_sub c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    unfold quant node
    have hd := Nat.lt_floor_add_one ((c-1)*n)
    field_simp
    rw [mul_comm (c-1)] at hd
    linarith
  exact (eventually_gt_atTop 0).mono fun _ hn => quant_le hc hn

theorem cell_meas (n i : ℕ) : MeasurableSet (cell n i) :=
  measurableSet_eq_fun (by apply Measurable.nat_floor;fun_prop) measurable_const

theorem quadrature [IsFiniteMeasure μ]
    (hμ : ∀ᵐ c ∂μ, c ∈ Set.Icc (1:ℝ) 2) (n : ℕ) (g : ℝ → ℝ) :
    Integrable (fun c => g (quant n c)) μ ∧
      ∫ c, g (quant n c) ∂μ = ∑ i ∈ range (n+1), weight μ n i * g (node n i) := by
  let φ (i : ℕ) := (cell n i).indicator (fun _ => g (node n i))
  have he : (fun c => g (quant n c)) =ᵐ[μ] (fun c => ∑ i ∈ range (n+1), φ i c) := by
    filter_upwards [hμ] with c hc
    rw [sum_eq_single_of_mem _ (mem_range_succ_iff.mpr (index_le hc n) : ⌊(c-1)*n⌋₊ ∈ range (n+1))]
    · unfold φ;rw [Set.indicator_of_mem (by exact rfl)];rfl
    intro i _ hne
    exact Set.indicator_of_notMem (show c ∉ cell n i from Ne.symm hne) _
  have hi (i : ℕ) (_ : i ∈ range (n+1)) : Integrable (φ i) μ :=
    (integrable_const _).indicator (cell_meas n i)
  refine ⟨(integrable_finsetSum _ hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ hi]
  apply sum_congr rfl
  intro i _
  unfold φ; rw [integral_indicator (cell_meas n i),setIntegral_const,smul_eq_mul,weight]

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.index_le, ``Carleman.node_mem, ``Carleman.quant_le, ``Carleman.quant_limit, ``Carleman.cell_meas, ``Carleman.quadrature] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
