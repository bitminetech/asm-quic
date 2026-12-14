import Expected.QuicTPIntARM64PublishFrame
import Expected.QuicTPIntARM64Restore

namespace Quic.TPInt.ARM64
open Arm64
open Linked (Word)

structure FinishEntry (base : Word) (s : State) (wire : List UInt8) : Prop where
  image : HasImage base s.mem
  pc : s.pc = addr base 74
  live : s.status = .Running
  length : stagedLength s = BitVec.ofNat 64 wire.length
  bound : wire.length ≤ 24
  source : ptr s 1 = s.sp
  bytes : ∀ i (h : i < wire.length), s.mem.read8 (copyAt s.sp i) = wire[i].toBitVec
  sink : ∀ i k, i+k ≤ 32 → s.mem.canWrite (copyAt (ptr s 22) i) k = true
  readable : ∀ i k, i+k ≤ 176 → s.mem.canRead (copyAt s.sp i) k = true
  aligned : (s.writeReg64 .sp (s.sp + 80)).spAligned = true
  stackSeparate : apart s.sp 176 (ptr s 22) 32
  codeSeparate : apart base 400 (ptr s 22) 32

def FinishExpected : Prop :=
  ∀ base s wire, FinishEntry base s wire →
    ∃ (t : State) (trace : List Observation), Fetched base s trace t ∧
      t.pc = s.mem.read64 (s.sp + 88) ∧ t.status = .Running ∧ t.sp = s.sp + 176 ∧
      ptr t 18 = ptr s 18 ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 30 →
        ptr t i = s.mem.read64 (s.sp + BitVec.ofNat 64 (restoreOffset i.toNat))) ∧
      if (ptr s 21).toNat < wire.length then
        trace = capacityTrace base ++ restoreTrace base s ∧ ptr t 0 = 1 ∧ t.mem = s.mem
      else
        trace = capacityTrace base ++ publishSetupTrace base s ++
          publicationEvents base s.sp (ptr s 22 + 8) true wire.length ++ restoreTrace base s ∧
        ptr t 0 = 0 ∧ t.mem.read64 (ptr s 22) = BitVec.ofNat 64 wire.length ∧
        (∀ i (h : i < wire.length), t.mem.read8 (copyAt (ptr s 22 + 8) i) = wire[i].toBitVec) ∧
        (∀ a, ¬ InSpan a (ptr s 22) (8 + wire.length) → t.mem.cells a = s.mem.cells a)

end Quic.TPInt.ARM64
