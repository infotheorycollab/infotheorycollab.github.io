import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Topsoe

/-! Compression by statistics with constant rows on every fiber.
Use the image of the multiset map to avoid a choice of ordering. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open Classical InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def compress (W : DMC X Y) (f : Y → Z) : DMC X Z where
  trans x z := ((dmcRow W x).map f).pmf z
  nonneg x := ((dmcRow W x).map f).nonneg
  sum_one x := ((dmcRow W x).map f).sum_one

def OnFibers (f : Y → Z) (P : ProbDist Y) :=
  ∀ i j, f i = f j → P.pmf i = P.pmf j

theorem mass_on_fiber (f : Y → Z) (P : ProbDist Y) (h : OnFibers f P) (y : Y) :
    (P.map f).pmf (f y) = (Fintype.card {i // f i = f y} : ℝ) * P.pmf y := by
  classical
  have hh (i : Y) : (if f i = f y then P.pmf i else 0) =
      (if f i = f y then P.pmf y else 0) := by
    split
    · exact h i y ‹_›
    · rfl
  simp only [ProbDist.map,hh]
  rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype]

theorem ratio_on_fiber (f : Y → Z) (P Q : ProbDist Y) (hp : OnFibers f P)
    (hq : OnFibers f Q) (y : Y) :
    (P.map f).pmf (f y) / (Q.map f).pmf (f y) = P.pmf y / Q.pmf y := by
  classical
  have : Nonempty {i // f i = f y} := ⟨⟨y,rfl⟩⟩
  rw [mass_on_fiber _ _ hp, mass_on_fiber _ _ hq]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := {i // f i = f y})).ne')

theorem kl_compressed (f : Y → Z) (P Q : ProbDist Y) (hp : OnFibers f P)
    (hq : OnFibers f Q) : klDivergence (P.map f) (Q.map f) = klDivergence P Q := by
  rw [row_kl_sum,row_kl_sum,← sum_pmf_mul_comp P f
    (fun z => log2 ((P.map f).pmf z / (Q.map f).pmf z))]
  simp_rw [ratio_on_fiber f P Q hp hq]

theorem renyi_compressed (W : DMC X Y) (f : Y → Z) (Q : ProbDist Y)
    (hw : ∀ x, OnFibers f (dmcRow W x)) (hq : OnFibers f Q) (α : ℝ) (x : X) :
    renyiRow (compress W f) (Q.map f) α x = renyiRow W Q α x := by
  have he : renyiMoment (compress W f) (Q.map f) α x = renyiMoment W Q α x := by
    change (∑ z, (Q.map f).pmf z * (((dmcRow W x).map f).pmf z / (Q.map f).pmf z)^α) = _
    rw [← sum_pmf_mul_comp Q f (fun z => (((dmcRow W x).map f).pmf z / (Q.map f).pmf z)^α)]
    simp_rw [ratio_on_fiber f _ Q (hw x) hq]
    rfl
  rw [renyiRow,renyiRow,he]

theorem compressed_output (W : DMC X Y) (f : Y → Z) (P : ProbDist X) :
    ((compress W f).joint P).snd = (W.joint P).snd.map f := by
  classical
  suffices he : ∀ z, ((compress W f).joint P).snd.pmf z = ((W.joint P).snd.map f).pmf z by
    have ext {A B : ProbDist Z} (hh : ∀ z, A.pmf z = B.pmf z) : A = B := by
      cases A; cases B; congr; exact funext hh
    exact ext he
  intro z
  simp only [Known.joint_snd_pmf,compress,ProbDist.map,dmcRow,Finset.mul_sum,
    mul_ite,mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : f i = z <;> simp [h]

theorem information_compressed [Nonempty Y] (W : DMC X Y) (f : Y → Z)
    (hw : ∀ x, OnFibers f (dmcRow W x)) (P : ProbDist X) :
    (compress W f).mutualInfo P = W.mutualInfo P := by
  classical
  let Q : ProbDist Y := ProbDist.uniform
  have hq : OnFibers f Q := fun _ _ _ => rfl
  have hp : OnFibers f (W.joint P).snd := by
    intro y z h
    rw [Known.joint_snd_pmf,Known.joint_snd_pmf]
    exact Finset.sum_congr rfl fun x _ => congrArg (P.pmf x * ·) (hw x y z h)
  have hc (x : X) : AbsCont (dmcRow (compress W f) x) (Q.map f) := by
    intro z hz
    by_cases hy : ∃ y, f y = z
    · obtain ⟨y,rfl⟩ := hy
      have : Nonempty {i // f i = f y} := ⟨⟨y,rfl⟩⟩
      rw [mass_on_fiber f Q hq] at hz
      have hQ : 0 < Q.pmf y := by simp [Q,ProbDist.uniform]; positivity
      exact False.elim ((mul_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := {i // f i = f y}))) hQ).ne' hz)
    · push Not at hy
      simp [dmcRow,compress,ProbDist.map,hy]
  rw [topsoe _ _ _ hc, topsoe W P Q (fun x => absCont_uniform _),compressed_output,
    kl_compressed f _ _ hp hq]
  congr 1
  exact Finset.sum_congr rfl fun x _ => congrArg (P.pmf x * ·) (kl_compressed f _ Q (hw x) hq)

def traceBag {m T : ℕ} (y : Fin T → Trace m) : Multiset (Trace m) := List.ofFn y
abbrev TraceBags (m T : ℕ) := Set.range (@traceBag m T)
instance (m T : ℕ) : Fintype (TraceBags m T) := Fintype.ofFinite _
def bag {m T : ℕ} (y : Fin T → Trace m) : TraceBags m T := ⟨traceBag y,y,rfl⟩

theorem trace_fibers (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (T m : ℕ) (x : Fin m → Bool) :
    OnFibers bag (dmcRow (traceDMC q hq hq' T m) x) := by
  intro i j he
  have h : (List.ofFn i).Perm (List.ofFn j) := Quotient.exact (congrArg Subtype.val he)
  have hh := (h.map ((deletionDMC q hq hq' m).trans x)).prod_eq
  simp only [List.map_ofFn,Fin.prod_ofFn,Function.comp_def] at hh
  exact hh

theorem trace_bag_sufficient (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (T m : ℕ)
    (P : ProbDist (Fin m → Bool)) (Q : ProbDist (Fin T → Trace m))
    (hQ : OnFibers bag Q) (α : ℝ) :
    let W := traceDMC q hq hq' T m
    (compress W bag).mutualInfo P = W.mutualInfo P ∧
    ∀ x, renyiRow (compress W bag) (Q.map bag) α x = renyiRow W Q α x := by
  intro W
  have : Nonempty (Trace m) := ⟨⟨0, Fin.elim0⟩⟩
  exact ⟨information_compressed W bag (trace_fibers q hq hq' T m) P,
    renyi_compressed W bag Q (trace_fibers q hq hq' T m) hQ α⟩

end
end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``mass_on_fiber,``ratio_on_fiber,``kl_compressed,``renyi_compressed,
      ``compressed_output,``information_compressed,``trace_fibers,``trace_bag_sufficient] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
