import Expected.QuicRangesRemoveARM64Entry
import Expected.QuicRangesRemoveARM64Iteration
import Expected.QuicRangesRemoveARM64Exit
import Expected.QuicRangesRemoveContract

namespace Quic.RangesRemove.ARM64
open Arm64

def rangeAddr (space : Word) (cursor : Nat) : Word :=
  space + 8 + BitVec.ofNat 64 (16 * cursor)

def copyRange (mem : Memory) (space : Word) (cursor : Nat) : Memory :=
  let src := rangeAddr space (cursor + 1)
  (mem.write64 (rangeAddr space cursor) (mem.read64 src)).write64
    (rangeAddr space cursor + 8) (mem.read64 (src + 8))

def copyRanges (space : Word) (cursor : Nat) (mem : Memory) : Nat → Memory
  | 0 => mem
  | n + 1 => copyRanges space (cursor + 1) (copyRange mem space cursor) n

def Apart (base addr : Word) : Prop :=
  ∀ i, i < 8 → ∀ j, j < 84 → addr + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def EndpointPerm (base space : Word) (cap : Nat) (mem : Memory) : Prop :=
  ∀ cursor, cursor < cap → ∀ half, half = 0 ∨ half = 8 →
    let addr := rangeAddr space cursor + half
    mem.canRead addr 8 = true ∧ mem.canWrite addr 8 = true ∧ Apart base addr

structure CallEntry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  live : s.status = .Running
  pc : s.pc = base
  countReadable : s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true
  indexReadable : s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true
  capacityReadable : s.mem.canRead (s.readReg64 (.gpr 1) + 8) 8 = true
  countWritable : s.mem.canWrite (s.readReg64 (.gpr 0)) 1 = true
  countApart : ∀ j, j < 84 → s.readReg64 (.gpr 0) ≠ base + BitVec.ofNat 64 j
  endpoints : EndpointPerm base (s.readReg64 (.gpr 0)) (capacity s).toNat s.mem
  capacitySupported : supportedCapacity (capacity s).toNat

def callMemory (s : State) : Memory :=
  let n := (count s).toNat
  let i := (index s).toNat
  let space := s.readReg64 (.gpr 0)
  if n ≤ (capacity s).toNat ∧ i < n then
    (copyRanges space i s.mem (n - 1 - i)).write8 space ((count s - 1).setWidth 8)
  else s.mem

def callSteps (s : State) : Nat :=
  let n := (count s).toNat
  let i := (index s).toNat
  if (capacity s).toNat < n then 6 else if n ≤ i then 8 else 14 + 8 * (n - 1 - i)

def CallExpected : Prop :=
  ∀ base s, CallEntry base s →
    ∃ t, CountedSteps (program base) (callSteps s) s t ∧ callSteps s ≤ 54 ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 (.gpr 0) = (Quic.RangesRemove.status (count s).toNat (index s).toNat (capacity s).toNat).toBitVec ∧
      t.mem = callMemory s ∧
      (∀ reg : BitVec 5, 9 ≤ reg.toNat → t.regs.read reg = s.regs.read reg)

end Quic.RangesRemove.ARM64
