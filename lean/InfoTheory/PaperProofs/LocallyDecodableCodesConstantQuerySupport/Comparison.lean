import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Averages
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Transfer

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

def LinearTest.diff (P Q : Law (Word n)) : LinearTest n where
  run f := (P.avg f - Q.avg f) / 2
  add f g := by rw [P.add,Q.add]; ring
  scale a f := by rw [P.scale,Q.scale]; ring

def LinearTest.combine (N F G : LinearTest n) (x y : ℝ) : LinearTest n where
  run f := N.run f - (x * F.run f + y * G.run f)
  add f g := by rw [N.add,F.add,G.add]; ring
  scale a f := by rw [N.scale,F.scale,G.scale]; ring

def masked (J : Finset (Fin n)) (b : Bool) (z : Word n) : Word n :=
  fun j => if j ∈ J then false else xor b (z j)

lemma mono_masked (U J : Finset (Fin n)) (b : Bool) (z : Word n) :
    monoSign U (masked J b z) = (bitSign b)^(U \ J).card * monoSign (U \ J) z := by
  unfold monoSign
  have h := prod_subset (sdiff_subset (s := U) (t := J))
    (f := fun j => bitSign (masked J b z j))
    (by
      intro j hj hn
      have hm : j ∈ J := by by_contra he; exact hn (mem_sdiff.mpr ⟨hj,he⟩)
      simp [masked,hm])
  rw [← h,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  simp [masked,(mem_sdiff.mp hj).2,bitSign_xor]

def cleanTest (P Q : Law (Word n)) (J : Finset (Fin n)) (b : Bool) :=
  LinearTest.diff (P.map (masked J b)) (Q.map (masked J b))

lemma cleanTest_moment (P Q : Law (Word n)) (J U : Finset (Fin n)) (b : Bool) :
    (cleanTest P Q J b).run (monoSign U) =
      bitSign b ^ (U \ J).card * (LinearTest.diff P Q).run (monoSign (U \ J)) := by
  simp only [cleanTest,LinearTest.diff,Law.map,mono_masked,Law.scale]
  ring

lemma cleanTest_bound (P Q : Law (Word n)) (J : Finset (Fin n)) (b : Bool)
    (t : DecisionTree n) : |(cleanTest P Q J b).run (treeSign t)| ≤ 1 := by
  let g := fun y => treeSign t (masked J b y)
  have h : ∀ y, |g y| ≤ 1 := fun _ => (abs_bitSign _).le
  change |(P.avg g - Q.avg g)/2| ≤ 1
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (P.bound h),abs_le.mp (Q.bound h)]

def multiplier (x y : ℝ) (d : ℕ) := x + y * (-1)^d

/-- The two comparison measures encode the two highest degrees with independent
multipliers. The signed cost of the comparison is bounded by |x|+|y|. -/
theorem transfer (N : LinearTest n) (P Q : Law (Word n)) (J : Finset (Fin n))
    {x y err θ : ℝ} (he : 0 ≤ err) (hθ : |x| + |y| ≤ θ)
    (h : ∀ U : Finset (Fin n), U.card ≤ q →
      |N.run (monoSign U) - multiplier x y (U \ J).card *
        (LinearTest.diff P Q).run (monoSign (U \ J))| ≤ err)
    (t : DecisionTree n) (hd : t.depth ≤ q) :
    |N.run (treeSign t)| ≤ θ + 2^q * err := by
  let L := N.combine (cleanTest P Q J false) (cleanTest P Q J true) x y
  have ht : ∀ U : Finset (Fin n), U.card ≤ q → |L.run (monoSign U)| ≤ err := by
    intro U hu
    simpa only [L,LinearTest.combine,cleanTest_moment,bitSign_false,bitSign_true,
      one_pow,one_mul,multiplier,add_mul,mul_assoc] using h U hu
  have hl := L.tree he ht t hd
  change |N.run (treeSign t) - (x * (cleanTest P Q J false).run (treeSign t) +
    y * (cleanTest P Q J true).run (treeSign t))| ≤ _ at hl
  have ha : ∀ (b : Bool) (z : ℝ), |z * (cleanTest P Q J b).run (treeSign t)| ≤ |z| := by
    intro b z
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (cleanTest_bound P Q J b t)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hl,abs_le.mp (ha false x),abs_le.mp (ha true y)]

open Lean in
run_cmd do
  for nm in #[``mono_masked, ``cleanTest_moment, ``cleanTest_bound, ``transfer] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
