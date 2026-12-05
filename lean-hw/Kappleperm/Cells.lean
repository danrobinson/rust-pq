import Spec.ShakeWords
open Spec.Keccak
namespace slhdsa.Kappleperm
set_option maxRecDepth 8192
/-! Each output word of one FIPS 202 round, written over the 25 input words.
The right-hand sides are the coordinates of `Spec.Keccak.round` that
`scripts/check-apple-hybrid.py` projects (`projected_round`); each is checked
here against `roundAt` by definitional unfolding. -/

theorem roundCell0 (a : State) (c : Lane) :
    (round a c)[0]! = (((BitVec.rotateLeft (a[0]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 0) ^^^ ((~~~(BitVec.rotateLeft (a[6]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 44)) &&& (BitVec.rotateLeft (a[12]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 43))) ^^^ c) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell1 (a : State) (c : Lane) :
    (round a c)[1]! = ((BitVec.rotateLeft (a[6]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 44) ^^^ ((~~~(BitVec.rotateLeft (a[12]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 43)) &&& (BitVec.rotateLeft (a[18]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 21))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell2 (a : State) (c : Lane) :
    (round a c)[2]! = ((BitVec.rotateLeft (a[12]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 43) ^^^ ((~~~(BitVec.rotateLeft (a[18]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 21)) &&& (BitVec.rotateLeft (a[24]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 14))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell3 (a : State) (c : Lane) :
    (round a c)[3]! = ((BitVec.rotateLeft (a[18]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 21) ^^^ ((~~~(BitVec.rotateLeft (a[24]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 14)) &&& (BitVec.rotateLeft (a[0]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 0))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell4 (a : State) (c : Lane) :
    (round a c)[4]! = ((BitVec.rotateLeft (a[24]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 14) ^^^ ((~~~(BitVec.rotateLeft (a[0]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 0)) &&& (BitVec.rotateLeft (a[6]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 44))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell5 (a : State) (c : Lane) :
    (round a c)[5]! = ((BitVec.rotateLeft (a[3]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 28) ^^^ ((~~~(BitVec.rotateLeft (a[9]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 20)) &&& (BitVec.rotateLeft (a[10]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 3))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell6 (a : State) (c : Lane) :
    (round a c)[6]! = ((BitVec.rotateLeft (a[9]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 20) ^^^ ((~~~(BitVec.rotateLeft (a[10]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 3)) &&& (BitVec.rotateLeft (a[16]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 45))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell7 (a : State) (c : Lane) :
    (round a c)[7]! = ((BitVec.rotateLeft (a[10]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 3) ^^^ ((~~~(BitVec.rotateLeft (a[16]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 45)) &&& (BitVec.rotateLeft (a[22]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 61))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell8 (a : State) (c : Lane) :
    (round a c)[8]! = ((BitVec.rotateLeft (a[16]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 45) ^^^ ((~~~(BitVec.rotateLeft (a[22]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 61)) &&& (BitVec.rotateLeft (a[3]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 28))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell9 (a : State) (c : Lane) :
    (round a c)[9]! = ((BitVec.rotateLeft (a[22]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 61) ^^^ ((~~~(BitVec.rotateLeft (a[3]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 28)) &&& (BitVec.rotateLeft (a[9]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 20))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell10 (a : State) (c : Lane) :
    (round a c)[10]! = ((BitVec.rotateLeft (a[1]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 1) ^^^ ((~~~(BitVec.rotateLeft (a[7]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 6)) &&& (BitVec.rotateLeft (a[13]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 25))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell11 (a : State) (c : Lane) :
    (round a c)[11]! = ((BitVec.rotateLeft (a[7]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 6) ^^^ ((~~~(BitVec.rotateLeft (a[13]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 25)) &&& (BitVec.rotateLeft (a[19]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 8))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell12 (a : State) (c : Lane) :
    (round a c)[12]! = ((BitVec.rotateLeft (a[13]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 25) ^^^ ((~~~(BitVec.rotateLeft (a[19]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 8)) &&& (BitVec.rotateLeft (a[20]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 18))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell13 (a : State) (c : Lane) :
    (round a c)[13]! = ((BitVec.rotateLeft (a[19]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 8) ^^^ ((~~~(BitVec.rotateLeft (a[20]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 18)) &&& (BitVec.rotateLeft (a[1]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 1))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell14 (a : State) (c : Lane) :
    (round a c)[14]! = ((BitVec.rotateLeft (a[20]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 18) ^^^ ((~~~(BitVec.rotateLeft (a[1]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 1)) &&& (BitVec.rotateLeft (a[7]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 6))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell15 (a : State) (c : Lane) :
    (round a c)[15]! = ((BitVec.rotateLeft (a[4]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 27) ^^^ ((~~~(BitVec.rotateLeft (a[5]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 36)) &&& (BitVec.rotateLeft (a[11]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 10))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell16 (a : State) (c : Lane) :
    (round a c)[16]! = ((BitVec.rotateLeft (a[5]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 36) ^^^ ((~~~(BitVec.rotateLeft (a[11]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 10)) &&& (BitVec.rotateLeft (a[17]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 15))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell17 (a : State) (c : Lane) :
    (round a c)[17]! = ((BitVec.rotateLeft (a[11]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 10) ^^^ ((~~~(BitVec.rotateLeft (a[17]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 15)) &&& (BitVec.rotateLeft (a[23]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 56))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell18 (a : State) (c : Lane) :
    (round a c)[18]! = ((BitVec.rotateLeft (a[17]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 15) ^^^ ((~~~(BitVec.rotateLeft (a[23]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 56)) &&& (BitVec.rotateLeft (a[4]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 27))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell19 (a : State) (c : Lane) :
    (round a c)[19]! = ((BitVec.rotateLeft (a[23]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 56) ^^^ ((~~~(BitVec.rotateLeft (a[4]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 27)) &&& (BitVec.rotateLeft (a[5]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 36))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell20 (a : State) (c : Lane) :
    (round a c)[20]! = ((BitVec.rotateLeft (a[2]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 62) ^^^ ((~~~(BitVec.rotateLeft (a[8]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 55)) &&& (BitVec.rotateLeft (a[14]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 39))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell21 (a : State) (c : Lane) :
    (round a c)[21]! = ((BitVec.rotateLeft (a[8]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 55) ^^^ ((~~~(BitVec.rotateLeft (a[14]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 39)) &&& (BitVec.rotateLeft (a[15]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 41))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell22 (a : State) (c : Lane) :
    (round a c)[22]! = ((BitVec.rotateLeft (a[14]! ^^^ ((a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) ^^^ (BitVec.rotateLeft (a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) 1))) 39) ^^^ ((~~~(BitVec.rotateLeft (a[15]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 41)) &&& (BitVec.rotateLeft (a[21]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 2))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell23 (a : State) (c : Lane) :
    (round a c)[23]! = ((BitVec.rotateLeft (a[15]! ^^^ ((a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) ^^^ (BitVec.rotateLeft (a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) 1))) 41) ^^^ ((~~~(BitVec.rotateLeft (a[21]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 2)) &&& (BitVec.rotateLeft (a[2]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 62))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

theorem roundCell24 (a : State) (c : Lane) :
    (round a c)[24]! = ((BitVec.rotateLeft (a[21]! ^^^ ((a[0]! ^^^ a[5]! ^^^ a[10]! ^^^ a[15]! ^^^ a[20]!) ^^^ (BitVec.rotateLeft (a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) 1))) 2) ^^^ ((~~~(BitVec.rotateLeft (a[2]! ^^^ ((a[1]! ^^^ a[6]! ^^^ a[11]! ^^^ a[16]! ^^^ a[21]!) ^^^ (BitVec.rotateLeft (a[3]! ^^^ a[8]! ^^^ a[13]! ^^^ a[18]! ^^^ a[23]!) 1))) 62)) &&& (BitVec.rotateLeft (a[8]! ^^^ ((a[2]! ^^^ a[7]! ^^^ a[12]! ^^^ a[17]! ^^^ a[22]!) ^^^ (BitVec.rotateLeft (a[4]! ^^^ a[9]! ^^^ a[14]! ^^^ a[19]! ^^^ a[24]!) 1))) 55))) := by
  rw [roundAt _ _ _ (by decide)]
  rfl

end slhdsa.Kappleperm
