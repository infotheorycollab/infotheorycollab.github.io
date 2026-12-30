import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RationalTable
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteMesh

/-! Exact rational representation of the disk mesh. -/

open Finset
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

def tableEnergy (b : Fin 2 → ℚ) : ℚ := b 0 ^ 2 + b 1 ^ 2

def rationalAlphabet (η L : ℚ) : Finset (Fin 2 → ℚ) :=
  let d := η/2
  let M := (⌊L/d⌋₊ : ℤ)
  (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).image
    (fun i : ℤ × ℤ => ![d*i.1, d*i.2]) |>.filter (fun b => tableEnergy b ≤ L^2)

theorem tableSymbol_injective : Function.Injective tableSymbol := by
  intro b c he
  have h := planeParts.symm.injective he
  funext i
  exact Rat.cast_injective (α := ℝ) (congrFun h i)

theorem tableSymbol_norm (b : Fin 2 → ℚ) : ‖tableSymbol b‖ ^ 2 = (tableEnergy b:ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_apply,tableEnergy]
  change (b 0:ℝ)*(b 0:ℝ)+(b 1:ℝ)*(b 1:ℝ) = _
  push_cast
  ring

private theorem rational_nat_floor (x : ℚ) (hx : 0 ≤ x) : ⌊(x:ℝ)⌋₊ = ⌊x⌋₊ := by
  have hx' : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  apply le_antisymm
  · rw [Nat.le_floor_iff hx]
    exact_mod_cast Nat.floor_le hx'
  · rw [Nat.le_floor_iff hx']
    exact_mod_cast Nat.floor_le hx

theorem rationalAlphabet_exact {η L : ℚ} (hη : 0 < η) (hL : 0 ≤ L) :
    (rationalAlphabet η L).image tableSymbol = fadingMeshAlphabet η L := by
  classical
  have hf : ⌊(L:ℝ)/((η:ℝ)/2)⌋₊ = ⌊L/(η/2)⌋₊ := by
    simpa using rational_nat_floor (L/(η/2)) (by positivity)
  have he (i : ℤ × ℤ) : tableSymbol ![(η/2)*i.1, (η/2)*i.2] =
      Complex.mk (((η:ℝ)/2)*i.1) (((η:ℝ)/2)*i.2) := by
    change Complex.mk ((↑((η/2)*i.1:ℚ)):ℝ) ((↑((η/2)*i.2:ℚ)):ℝ) = _
    push_cast
    rfl
  have hm (b) : tableEnergy b ≤ L^2 ↔ ‖tableSymbol b‖ ≤ (L:ℝ) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (show 0 ≤ (L:ℝ) by exact_mod_cast hL),tableSymbol_norm]
    norm_cast
  ext x
  simp only [rationalAlphabet,fadingMeshAlphabet,hf,mem_image,mem_filter]
  constructor
  · rintro ⟨b,⟨⟨i,hi,rfl⟩,hb⟩,rfl⟩
    exact ⟨⟨i,hi,(he i).symm⟩,(hm _).mp hb⟩
  · rintro ⟨⟨i,hi,rfl⟩,hb⟩
    refine ⟨_,⟨⟨i,hi,rfl⟩,(hm _).mpr ?_⟩,he i⟩
    rwa [he]

open Lean in
run_cmd do
  for decl in [``tableEnergy,``rationalAlphabet,``tableSymbol_injective,``tableSymbol_norm,
      ``rationalAlphabet_exact] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
