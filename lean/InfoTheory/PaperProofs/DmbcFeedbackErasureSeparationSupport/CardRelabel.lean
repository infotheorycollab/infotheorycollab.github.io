import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardInfo
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Model

/-! Faithful recoding of a private alphabet as a dependent tuple.
This also transports between different finite enumeration instances. -/
namespace InfoTheory.PaperProofs.Dmbc
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {X Z U W I : Type} [Fintype X] [Fintype Z] [Fintype U] [Fintype W]
  {Y : I → Type} [∀ i, Fintype (Y i)]

def recode (μ : ProbDist (Z × X)) (g : X → W) : ProbDist (Z × W) :=
  μ.map (fun t => (t.1,g t.2))

private theorem recode_cell (μ : ProbDist (Z × X)) {g : X → W} (hg : Function.Injective g)
    (z : Z) (x : X) : (recode μ g).pmf (z,g x) = μ.pmf (z,x) := by
  simp only [recode,ProbDist.map,Fintype.sum_prod_type,Prod.mk.injEq,hg.eq_iff]
  rw [sum_eq_single z]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem recode_null (μ : ProbDist (Z × X)) {g : X → W}
    (z : Z) (w : W) (hw : w ∉ Set.range g) : (recode μ g).pmf (z,w) = 0 := by
  apply sum_eq_zero
  intro t _
  exact if_neg (fun h => hw ⟨t.2,congrArg Prod.snd h⟩)

theorem entVec_recode (μ : ProbDist (Z × X)) {g : X → W} (hg : Function.Injective g)
    (f : ∀ i, W → Y i) (z : Z) (k : W → ℝ) :
    entVec f (fun w => (recode μ g).pmf (z,w) * k w) =
    entVec (fun i => f i ∘ g) (fun x => μ.pmf (z,x) * k (g x)) := by
  let q (w : W) := (recode μ g).pmf (z,w) * k w
  let r (x : X) := μ.pmf (z,x) * k (g x)
  have h (x : X) : r x = q (g x) := by simp only [q,r,recode_cell μ hg]
  have h0 (w : W) (hw : w ∉ Set.range g) : q w = 0 := by
    unfold q; rw [recode_null μ z w hw,zero_mul]
  refine Prod.ext ?_ (funext fun i => ?_)
  · change rowEnt q = rowEnt r
    have hs := Fintype.sum_of_injective g hg r q h0 h
    have he := Fintype.sum_of_injective g hg (fun x => negPLogP (r x)) (fun w => negPLogP (q w))
      (fun w hw => by rw [h0 w hw]; simp [negPLogP]) (fun x => by rw [h])
    rw [rowEnt,rowEnt,he,hs]
  · change rowEnt (pushRow (f i) q) = rowEnt (pushRow (f i ∘ g) r)
    congr 1
    funext y
    exact (Fintype.sum_of_injective g hg _ _
      (fun w hw => by rw [h0 w hw]; simp) (fun x => by rw [h]; rfl)).symm

theorem base_recode (μ : ProbDist (Z × X)) {g : X → W} (hg : Function.Injective g)
    (f : ∀ i, W → Y i) :
    base (recode μ g) f = base μ (fun i => f i ∘ g) := by
  apply sum_congr rfl
  intro z _
  simpa using entVec_recode μ hg f z (fun _ => 1)

theorem gains_recode (μ : ProbDist (Z × X)) {g : X → W} (hg : Function.Injective g)
    (f : ∀ i, W → Y i) (L : Z → W → U → ℝ) :
    gains (recode μ g) f L = gains μ (fun i => f i ∘ g) (fun z x => L z (g x)) := by
  rw [gains,gains,base_recode μ hg f]
  congr 1
  exact sum_congr rfl fun z _ => sum_congr rfl fun u _ =>
    entVec_recode μ hg f z (fun w => L z w u)

theorem tuples_recode (μ : ProbDist (Z × X)) {g : X → W} (hg : Function.Injective g)
    (f : ∀ i, W → Y i) :
    tuples (recode μ g) f = tuples μ (fun i => f i ∘ g) := by
  have : Nonempty X := by by_contra! h; simpa using μ.snd.sum_one
  ext a
  constructor
  · rintro ⟨V,hV,L,hL,rfl⟩
    exact ⟨V,hV,fun z x => L z (g x),fun z x => hL z (g x),(gains_recode μ hg f L).symm⟩
  · rintro ⟨V,hV,K,hK,rfl⟩
    refine ⟨V,hV,fun z w => K z (Function.invFun g w),fun z w => hK z _,?_⟩
    rw [gains_recode μ hg f]
    simp only [Function.leftInverse_invFun hg _]

variable [Fintype I] (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)

def pack : ProbDist (Bundle Z Y) := recode μ fun x i => f i x

theorem pack_tuples (hf : Function.Injective (fun x i => f i x)) :
    tuples (pack μ f) (fun i v => v i) = tuples μ f :=
  tuples_recode μ hf (fun i v => v i)

theorem pack_common : common (pack μ f) = log2 (Fintype.card Z) - shannonEntropy μ.fst := by
  rw [common,pack,recode,fst_map_pair,Known.Operational.map_fst_eq_fst]

theorem pack_baseline (i : I) :
    baseline (pack μ f) i = log2 (Fintype.card (Y i)) - (base μ f).2 i := by
  have h := base_eq μ Prod.fst Prod.snd f
  rw [map_identity] at h
  rw [h,baseline,pack,recode,fst_map_pair,Known.Operational.map_fst_eq_fst,map_comp_eq]
  congr 1
  change _ = Hc μ (fun w => f i w.2) Prod.fst
  rw [Hc_eq,H_swap,H,H,Known.Operational.map_fst_eq_fst]
  rfl

open Lean in
run_cmd do
  for decl in [``tuples_recode, ``pack_tuples, ``pack_common, ``pack_baseline] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc
