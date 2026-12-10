import Models.QuicVput2ARM64
import Reference.QuicVput2

namespace Quic.Vput2.ARM64
open Arm64

/-- Caller and loader conditions. Physical permissions, loader binding, timing,
    concurrency, and correspondence of observations to hardware are profile obligations. -/
structure ScopedEntry (base : BitVec 64) (s : State) : Prop where
  running : s.status = .Running
  entryPC : s.pc = base
  image : HasImage base s.mem
  inputAligned : (s.readReg64 .x0).toNat % 8 = 0
  outputAligned : (s.readReg64 .x1).toNat % 8 = 0
  inputExtent : (s.readReg64 .x0).toNat + 8 ≤ 2 ^ 64
  outputExtent : (s.readReg64 .x1).toNat + 8 ≤ 2 ^ 64
  imageExtent : base.toNat + 28 ≤ 2 ^ 64
  readable : s.mem.canRead (s.readReg64 .x0) 8 = true
  writable : s.mem.canWrite (s.readReg64 .x1) 8 = true
  valueBound : (s.mem.read64 (s.readReg64 .x0)).toNat < 16384
  inputOutputDisjoint : ∀ i j, i < 8 → j < 8 →
    s.readReg64 .x0 + BitVec.ofNat 64 i ≠ s.readReg64 .x1 + BitVec.ofNat 64 j
  outputCodeDisjoint : ∀ i j, i < 8 → j < 28 →
    s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

/-- Exact model state after the helper: every field outside these updates remains unchanged. -/
def expectedState (s : State) : State :=
  let v := s.mem.read64 (s.readReg64 .x0)
  let out := s.readReg64 .x1
  let mem := (s.mem.write8 out (((v >>> 8).truncate 8) ||| 64#8)).write8
    (out + 1) (v.truncate 8)
  ((((s.setMem mem).writeReg64 .x2 v).writeReg32 .x3 ((v >>> 8).truncate 32 ||| 64#32)).writeReg64 .x0 0).setPC (s.readReg64 .lr)

def resultBytes (s : State) (p : BitVec 64) : List UInt8 :=
  [UInt8.ofNat (s.mem.read8 p).toNat, UInt8.ofNat (s.mem.read8 (p + 1)).toNat]

end Quic.Vput2.ARM64
