import Models.QuicPut24ARM64
import Reference.QuicPut24

namespace Quic.Put24.ARM64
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
  outputExtent : (s.readReg64 .x1).toNat + 3 ≤ 2 ^ 64
  imageExtent : base.toNat + 32 ≤ 2 ^ 64
  readable : s.mem.canRead (s.readReg64 .x0) 8 = true
  writable : s.mem.canWrite (s.readReg64 .x1) 3 = true
  inputOutputDisjoint : ∀ i j, i < 8 → j < 3 →
    s.readReg64 .x0 + BitVec.ofNat 64 i ≠ s.readReg64 .x1 + BitVec.ofNat 64 j
  outputCodeDisjoint : ∀ i j, i < 3 → j < 32 →
    s.readReg64 .x1 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

/-- Exact model state after the helper: every field outside these updates remains unchanged. -/
def expectedState (s : State) : State :=
  let v := s.mem.read32 (s.readReg64 .x0)
  let out := s.readReg64 .x1
  let mem := ((s.mem.write8 out ((v >>> 16).truncate 8)).write8
    (out + 1) ((v >>> 8).truncate 8)).write8 (out + 2) (v.truncate 8)
  ((((s.setMem mem).writeReg32 .x2 v).writeReg32 .x3 (v >>> 8)).writeReg64 .x0 0).setPC (s.readReg64 .lr)

def resultBytes (s : State) (p : BitVec 64) : List UInt8 :=
  [UInt8.ofNat (s.mem.read8 p).toNat, UInt8.ofNat (s.mem.read8 (p + 1)).toNat,
   UInt8.ofNat (s.mem.read8 (p + 2)).toNat]

end Quic.Put24.ARM64
