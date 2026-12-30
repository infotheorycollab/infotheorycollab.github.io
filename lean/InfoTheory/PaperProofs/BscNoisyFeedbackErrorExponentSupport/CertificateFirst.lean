import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateUpper
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CertificateFloor

/-! Exact scalar coupling witnesses, projected from the conditional laws in
the supplementary numerical certificates. All logarithm bounds and all
feasibility conditions are checked by kernel reduction on rationals. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def witness0 : Witness :=
  ⟨109267/250000, 232619063024000588792553/250000000000000000000000, 14059524625008060597292/25846562558222287643617, -17268721625072545375628/17380936975999411207447, 5056071899428127351439/12500000000000000000000,
   ⟨(-620083887/10000000000),969541649/500000000⟩, ⟨(-2283367151/10000000000),20282335489/10000000000⟩, ⟨(-11146493951/5000000000),54451741/2000000000⟩,
   ⟨(-1707742111/2500000000),19560115029/5000000000⟩, ⟨(-52078327/1000000000),9710708449/10000000000⟩, ⟨28454734189/10000000000,(-6958128413/10000000000)⟩⟩

theorem upper0 : couplingUpper (1/100) (3/100) (1/2) ≤ (1270011/1000000:ℝ) := by
  have h : witness0.valid (1/100) (3/100) (1/2) (1270011/1000000) = true := by decide +kernel
  simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using Witness.upper h

theorem lower0 : (1346053/1000000:ℝ) ≤ noiselessThree (1/100) := by
  have h : floorCheck (1/100) (53501193673/250000000000) (11565162523/250000000000) (1346053/1000000) = true := by decide +kernel
  simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using floor_bound h

def witness1 : Witness :=
  ⟨14779/62500, 11929472495239213631/12500000000000000000, 2196617427081804803372/7455920309524508519375, -116414142360601601124/118859896825163826875, 921957688994764904961/1953125000000000000000,
   ⟨(-22916431/625000000),15182476429/10000000000⟩, ⟨(-3623640179/10000000000),505344673/312500000⟩, ⟨(-9587394777/5000000000),622290097/10000000000⟩,
   ⟨(-1707742111/2500000000),19560115029/5000000000⟩, ⟨(-424784929/5000000000),458359903/625000000⟩, ⟨16974771299/10000000000,(-204518669/500000000)⟩⟩

theorem upper1 : couplingUpper (1/100) (7/100) (2/3) ≤ (334667/250000:ℝ) := by
  have h : witness1.valid (1/100) (7/100) (2/3) (334667/250000) = true := by decide +kernel
  simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using Witness.upper h

open Lean Elab Command in
run_cmd do
  for result in #[``upper0,``lower0,``upper1] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Certificate
