import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.ListenerLaw
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.PrivateCapacity

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

private noncomputable def tapeIndex (n N : ℕ) :
    (Fin n × (Fin N → Bool)) ≃ Fin (Fintype.card (Fin n × (Fin N → Bool))) :=
  Fintype.equivFin _

/-- Equip each original independent tape with its own independent array of
receiver-side discard coins. -/
noncomputable def PrivateSimulation.repeatWith {X Y : Type*} {T N : ℕ}
    (s : PrivateSimulation X Y T N) (k : ℕ) (Q : ProbDist (Fin N → Bool)) :
    PrivateSimulation X Y T (N * k) where
  schedule t := s.schedule (slotBlock t)
  aliceTapes := Fintype.card (Fin s.aliceTapes × (Fin N → Bool))
  bobTapes := Fintype.card (Fin s.bobTapes × (Fin N → Bool))
  aliceLaw := (s.aliceLaw.prod Q).map (tapeIndex s.aliceTapes N)
  bobLaw := (s.bobLaw.prod Q).map (tapeIndex s.bobTapes N)
  alice r :=
    let (u, coins) := (tapeIndex s.aliceTapes N).symm r
    ⟨fun t x hist => (s.alice u).encode (slotBlock t) x (compressPrior t coins hist),
      fun x hist => (s.alice u).decode x (compressAll coins hist)⟩
  bob r :=
    let (u, coins) := (tapeIndex s.bobTapes N).symm r
    ⟨fun t y hist => (s.bob u).encode (slotBlock t) y (compressPrior t coins hist),
      fun y hist => (s.bob u).decode y (compressAll coins hist)⟩

private theorem repeat_fixed {X Y : Type*} {T N k : ℕ} (s : PrivateSimulation X Y T N)
    (Q : ProbDist (Fin N → Bool)) (u : Fin s.aliceTapes × (Fin N → Bool))
    (v : Fin s.bobTapes × (Fin N → Bool)) :
    (s.repeatWith k Q).fixed (tapeIndex s.aliceTapes N u) (tapeIndex s.bobTapes N v) =
      (s.fixed u.1 v.1).repeatStrategy u.2 v.2 := by
  simp [PrivateSimulation.repeatWith, PrivateSimulation.fixed, OrderedStrategy.repeatStrategy]

private theorem repeat_error_given_tapes {X Y : Type*} {T N k : ℕ}
    (s : OrderedStrategy X Y T N) {ε a : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (ha : a ≤ 1) (hk : 0 < k) (hle : ε ^ k ≤ a)
    (x : X) (y : Y) (loss : (Fin T → Bool) × (Fin T → Bool) → ℝ) :
    let hd := discardRate_valid hε hε' ha hk hle
    let Q := Bridge.iidDist (ProbDist.bernoulli (discardRate ε a k) hd.1 hd.2) N
    (∑ u : Fin N → Bool, ∑ v : Fin N → Bool, Q.pmf u * Q.pmf v *
      maskExpect ε hε hε'.le (fun e => loss ((s.repeatStrategy (k := k) u v).outputs x y e))) =
      maskExpect a ((pow_nonneg hε k).trans hle) ha (fun e => loss (s.outputs x y e)) := by
  let hd := discardRate_valid hε hε' ha hk hle
  let Q := Bridge.iidDist (ProbDist.bernoulli (discardRate ε a k) hd.1 hd.2) N
  let erasure := Bridge.iidDist (ProbDist.bernoulli ε hε hε'.le) (N * k)
  have h := Bridge.sum_pmf_mul_comp (erasure.prod (Q.prod Q))
    (fun z => effectiveMask s.schedule z.2.1 z.2.2 z.1) (fun e => loss (s.outputs x y e))
  rw [effective_mask_law s.schedule hε hε' ha hk hle] at h
  dsimp only
  simp only [OrderedStrategy.repeat_outputs, maskExpect, Finset.mul_sum]
  rw [← h]
  simp only [Fintype.sum_prod_type, ProbDist.prod]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  exact Finset.sum_congr rfl fun e _ => by ring

theorem repeat_error {X Y : Type*} {T N k : ℕ} (s : PrivateSimulation X Y T N)
    {ε a : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1) (ha : a ≤ 1) (hk : 0 < k)
    (hle : ε ^ k ≤ a) (p : AlternatingProtocol X Y T) (x : X) (y : Y) :
    let hd := discardRate_valid hε hε' ha hk hle
    let Q := Bridge.iidDist (ProbDist.bernoulli (discardRate ε a k) hd.1 hd.2) N
    (s.repeatWith k Q).error ε hε hε'.le p x y =
      s.error a ((pow_nonneg hε k).trans hle) ha p x y := by
  classical
  let hd := discardRate_valid hε hε' ha hk hle
  let Q := Bridge.iidDist (ProbDist.bernoulli (discardRate ε a k) hd.1 hd.2) N
  let z := p.transcript x y
  let loss (out : (Fin T → Bool) × (Fin T → Bool)) : ℝ := if out = (z, z) then 0 else 1
  let ea := tapeIndex s.aliceTapes N
  let eb := tapeIndex s.bobTapes N
  change (s.repeatWith k Q).error ε hε hε'.le p x y = _
  unfold PrivateSimulation.error
  dsimp only
  conv_lhs =>
    change ∑ a : Fin (Fintype.card (Fin s.aliceTapes × (Fin N → Bool))),
      ∑ b : Fin (Fintype.card (Fin s.bobTapes × (Fin N → Bool))),
        (s.repeatWith k Q).aliceLaw.pmf a * (s.repeatWith k Q).bobLaw.pmf b *
          maskExpect ε hε hε'.le (fun e => loss (((s.repeatWith k Q).fixed a b).outputs x y e))
    rw [← ea.sum_comp]
    enter [2, i]
    rw [← eb.sum_comp]
  simp only [show (s.repeatWith k Q).aliceLaw = (s.aliceLaw.prod Q).map ea from rfl,
    show (s.repeatWith k Q).bobLaw = (s.bobLaw.prod Q).map eb from rfl, map_equiv_pmf,
    Equiv.symm_apply_apply, ProbDist.prod]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = s.aliceLaw.pmf u * s.bobLaw.pmf v *
        (∑ c : Fin N → Bool, ∑ d : Fin N → Bool, Q.pmf c * Q.pmf d *
          maskExpect ε hε hε'.le (fun e =>
            loss (((s.fixed u v).repeatStrategy (k := k) c d).outputs x y e))) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        have hf : (s.repeatWith k Q).fixed (ea (u, c)) (eb (v, d)) =
            (s.fixed u v).repeatStrategy (k := k) c d :=
          repeat_fixed s Q (u, c) (v, d)
        rw [hf]
        ring
    _ = _ := by rw [repeat_error_given_tapes (s.fixed u v) hε hε' ha hk hle]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
