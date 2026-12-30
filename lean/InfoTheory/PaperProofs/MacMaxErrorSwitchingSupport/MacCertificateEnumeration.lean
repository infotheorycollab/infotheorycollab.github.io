import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.FiniteErrorTables
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.OuterRateComparison
import Mathlib.Computability.Partrec

/-! Uniform primitive-recursive enumeration of finite MAC certificates. -/

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

open FiniteErrorTables

/-- The weight table, its three alphabet sizes, and the two rational ray
coordinates. A rational pair `(p,q)` encodes `p/(q+1)`. -/
abbrev RationalMacRay := WeightTable × (ℕ × ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- Predecessors of blocklength and message counts, the three code tables,
and rational upper-error and positive margin parameters. The margin numerator
is stored as its predecessor. -/
abbrev MacCodeWitness :=
  (ℕ × ℕ × ℕ) × EncoderTable × EncoderTable × DecoderTable × (ℕ × ℕ) × (ℕ × ℕ)

/-- Check the rational error bound for every message pair of the finite code. -/
def codeErrorTest (v : WeightTable) (ks : ℕ × ℕ × ℕ) (w : MacCodeWitness) : Bool :=
  let t := w.1.1 + 1
  let M₁ := w.1.2.1 + 1
  let M₂ := w.1.2.2 + 1
  let f₁ := w.2.1
  let f₂ := w.2.2.1
  let dec := w.2.2.2.1
  let e := w.2.2.2.2.1
  (List.range M₁).all fun m₁ =>
    (List.range M₂).all fun m₂ =>
      decide (numerator v f₁ f₂ dec ks.1 ks.2.1 ks.2.2 t M₁ M₂ m₁ m₂ * (e.2 + 1) ≤
        e.1 * denominator v f₁ f₂ ks.1 ks.2.1 ks.2.2 t m₁ m₂)

/-- The fraction for twice the sum of the error bound and the positive margin. -/
def flipFraction (e ξ : ℕ × ℕ) : ℕ × ℕ :=
  (2 * (e.1 * (ξ.2 + 1) + (ξ.1 + 1) * (e.2 + 1)), (e.2 + 1) * (ξ.2 + 1))

/-- Check the strict outer-rate bound when the ray coordinate is positive. -/
def rayRateTest (p r ρ : ℕ × ℕ) (t M : ℕ) : Bool :=
  decide (ρ.1 = 0) ||
    outerRateCheck M p.1 p.2 (r.1 * ρ.1 * t) ((r.2 + 1) * (ρ.2 + 1))

/-- The finite-code certificate test. The two strict outer-rate comparisons
are done by integer powers. -/
def macCertificateTest (x : RationalMacRay) (r : ℕ × ℕ) (w : MacCodeWitness) : Bool :=
  let p := flipFraction w.2.2.2.2.1 w.2.2.2.2.2
  ((decide (2 * p.1 < p.2) && codeErrorTest x.1 x.2.1 w) &&
    rayRateTest p r x.2.2.1 (w.1.1 + 1) (w.1.2.1 + 1)) &&
    rayRateTest p r x.2.2.2 (w.1.1 + 1) (w.1.2.2 + 1)

private theorem codeErrorTest_primrec :
    Primrec (fun x : (WeightTable × (ℕ × ℕ × ℕ)) × MacCodeWitness =>
      codeErrorTest x.1.1 x.1.2 x.2) := by
  let D := (WeightTable × (ℕ × ℕ × ℕ)) × MacCodeWitness
  let T := (D × ℕ) × ℕ
  have a : Primrec (fun x : T => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have w : Primrec (fun x : T => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have k : Primrec (fun x : T => x.1.1.1.2) := Primrec.snd.comp a
  have k₁ := Primrec.fst.comp k
  have k₂ := Primrec.fst.comp (Primrec.snd.comp k)
  have kY := Primrec.snd.comp (Primrec.snd.comp k)
  have t := Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp w))
  have M₁ := Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp w)))
  have M₂ := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp w)))
  have f₁ := Primrec.fst.comp (Primrec.snd.comp w)
  have f₂ := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp w))
  have dec := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp w)))
  have e := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp w))))
  have m₁ : Primrec (fun x : T => x.1.2) := Primrec.snd.comp Primrec.fst
  have m₂ : Primrec (fun x : T => x.2) := Primrec.snd
  have num := numerator_primrec (Primrec.fst.comp a) f₁ f₂ dec k₁ k₂ kY t M₁ M₂ m₁ m₂
  have den := denominator_primrec (Primrec.fst.comp a) f₁ f₂ k₁ k₂ kY t m₁ m₂
  have hp := (Primrec.nat_le.comp
    (Primrec.nat_mul.comp num (Primrec.succ.comp (Primrec.snd.comp e)))
    (Primrec.nat_mul.comp (Primrec.fst.comp e) den)).decide
  have bound₁ : Primrec (fun x : D => x.2.1.2.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have bound₂ : Primrec (fun x : D × ℕ => x.1.2.1.2.2 + 1) :=
    Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
  exact Primrec.list_all (Primrec.list_range.comp bound₁)
    (Primrec.list_all (Primrec.list_range.comp bound₂) hp.to₂).to₂

private theorem flipFraction_primrec : Primrec₂ flipFraction := by
  have e₁ : Primrec (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1) := Primrec.fst.comp Primrec.fst
  have e₂ := Primrec.succ.comp (Primrec.snd.comp
    (Primrec.fst : Primrec (Prod.fst : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ)))
  have ξ₁ := Primrec.succ.comp (Primrec.fst.comp
    (Primrec.snd : Primrec (Prod.snd : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ)))
  have ξ₂ := Primrec.succ.comp (Primrec.snd.comp
    (Primrec.snd : Primrec (Prod.snd : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ)))
  exact ((Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp e₁ ξ₂) (Primrec.nat_mul.comp ξ₁ e₂))).pair
    (Primrec.nat_mul.comp e₂ ξ₂)).to₂

private theorem rayRateTest_primrec {A : Type*} [Primcodable A]
    {p r ρ : A → ℕ × ℕ} {t M : A → ℕ}
    (hp : Primrec p) (hr : Primrec r) (hρ : Primrec ρ) (ht : Primrec t) (hM : Primrec M) :
    Primrec (fun a => rayRateTest (p a) (r a) (ρ a) (t a) (M a)) := by
  have hb := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.fst.comp hr) (Primrec.fst.comp hρ)) ht
  have hc := Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp hr))
    (Primrec.succ.comp (Primrec.snd.comp hρ))
  exact Primrec.or.comp ((Primrec.eq.comp (Primrec.fst.comp hρ) (Primrec.const 0)).decide)
    (outerRateCheck_primrec.comp (hM.pair ((Primrec.fst.comp hp).pair ((Primrec.snd.comp hp).pair
      (hb.pair hc)))))

theorem macCertificateTest_primrec :
    Primrec (fun a : (RationalMacRay × (ℕ × ℕ)) × MacCodeWitness =>
      macCertificateTest a.1.1 a.1.2 a.2) := by
  let A := (RationalMacRay × (ℕ × ℕ)) × MacCodeWitness
  have x : Primrec (fun a : A => a.1.1) := Primrec.fst.comp Primrec.fst
  have r : Primrec (fun a : A => a.1.2) := Primrec.snd.comp Primrec.fst
  have w : Primrec (fun a : A => a.2) := Primrec.snd
  have margins := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp w)))
  have p := flipFraction_primrec.comp (Primrec.fst.comp margins) (Primrec.snd.comp margins)
  have hflip := (Primrec.nat_lt.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp p)) (Primrec.snd.comp p)).decide
  have herr := codeErrorTest_primrec.comp
    (((Primrec.fst.comp x).pair (Primrec.fst.comp (Primrec.snd.comp x))).pair w)
  have rays := Primrec.snd.comp (Primrec.snd.comp x)
  have sizes := Primrec.fst.comp w
  have t := Primrec.succ.comp (Primrec.fst.comp sizes)
  have M₁ := Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp sizes))
  have M₂ := Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp sizes))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hflip herr)
    (rayRateTest_primrec p r (Primrec.fst.comp rays) t M₁))
    (rayRateTest_primrec p r (Primrec.snd.comp rays) t M₂)

private def testCode (a : (RationalMacRay × (ℕ × ℕ)) × ℕ) : Bool :=
  macCertificateTest a.1.1 a.1.2 (Denumerable.ofNat MacCodeWitness a.2)

/-- Dovetailing over all finite code tables and rational certificate parameters. -/
def macCertificateSearch (x : RationalMacRay × (ℕ × ℕ)) : Part Unit :=
  (Nat.rfind (fun n => Part.some (testCode (x, n)))).map fun _ => ()

theorem macCertificateSearch_partrec : Partrec macCertificateSearch := by
  have hdecode : Primrec (fun a : (RationalMacRay × (ℕ × ℕ)) × ℕ =>
      Denumerable.ofNat MacCodeWitness a.2) :=
    (Primrec.ofNat MacCodeWitness).comp Primrec.snd
  have htest : Computable testCode :=
    (macCertificateTest_primrec.comp (Primrec.fst.pair hdecode)).to_comp
  exact Partrec.map (Partrec.rfind (Partrec.some.comp htest)) (Computable.const ()).partrec

theorem macCertificateSearch_dom (x : RationalMacRay) (r : ℕ × ℕ) :
    (macCertificateSearch (x, r)).Dom ↔ ∃ w, macCertificateTest x r w = true := by
  let trial : ℕ →. Bool := fun n => Part.some (testCode ((x, r), n))
  change (Nat.rfind trial).Dom ↔ _
  refine (Nat.rfind_dom (p := trial)).trans ?_
  constructor
  · rintro ⟨n, hn, _⟩
    exact ⟨Denumerable.ofNat MacCodeWitness n, (Part.mem_some_iff.mp hn).symm⟩
  · rintro ⟨w, hw⟩
    refine ⟨Encodable.encode w, Part.mem_some_iff.mpr ?_, fun _ => Part.some_dom _⟩
    change true = macCertificateTest x r (Denumerable.ofNat MacCodeWitness (Encodable.encode w))
    rw [Denumerable.ofNat_encode, hw]

run_cmd do
  for result in #[``macCertificateTest_primrec, ``macCertificateSearch_partrec,
      ``macCertificateSearch_dom] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacMaxErrorSwitching
