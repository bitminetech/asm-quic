import Expected.QuicRangeRemoveARM64Entry
import Expected.QuicRangeRemoveARM64Iteration
import Expected.QuicRangeRemoveARM64Exit
import Expected.QuicRangeRemoveContract

namespace Quic.RangeRemove.ARM64
open Arm64

def rangeAddr (space : Word) (cursor : Nat) : Word :=
  space + 80 + BitVec.ofNat 64 (16 * cursor)

def copyRange (mem : Memory) (space : Word) (cursor : Nat) : Memory :=
  let src := rangeAddr space (cursor + 1)
  (mem.write64 (rangeAddr space cursor) (mem.read64 src)).write64
    (rangeAddr space cursor + 8) (mem.read64 (src + 8))

def copyRanges (space : Word) (cursor : Nat) (mem : Memory) : Nat → Memory
  | 0 => mem
  | n + 1 => copyRanges space (cursor + 1) (copyRange mem space cursor) n

def Apart (base addr : Word) : Prop :=
  ∀ i, i < 8 → ∀ j, j < 92 → addr + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def EndpointPerm (base space : Word) (mem : Memory) : Prop :=
  ∀ cursor, cursor < 12 → ∀ half, half = 0 ∨ half = 8 →
    let addr := rangeAddr space cursor + half
    mem.canRead addr 8 = true ∧ mem.canWrite addr 8 = true ∧ Apart base addr

structure CallEntry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  live : s.status = .Running
  pc : s.pc = base
  countReadable : s.mem.canRead (s.readReg64 (.gpr 0) + 72) 8 = true
  indexReadable : s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true
  countWritable : s.mem.canWrite (s.readReg64 (.gpr 0) + 72) 8 = true
  countApart : Apart base (s.readReg64 (.gpr 0) + 72)
  endpoints : EndpointPerm base (s.readReg64 (.gpr 0)) s.mem

def callMemory (s : State) : Memory :=
  let n := (count s).toNat
  let i := (index s).toNat
  let space := s.readReg64 (.gpr 0)
  if n ≤ 12 ∧ i < n then
    (copyRanges space i s.mem (n - 1 - i)).write64 (space + 72) (count s - 1)
  else s.mem

def callSteps (s : State) : Nat :=
  let n := (count s).toNat
  let i := (index s).toNat
  if 12 < n then 6 else if n ≤ i then 8 else 14 + 10 * (n - 1 - i)

def CallExpected : Prop :=
  ∀ base s, CallEntry base s →
    ∃ t, CountedSteps (program base) (callSteps s) s t ∧ callSteps s ≤ 124 ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 (.gpr 0) = (Quic.RangeRemove.status (count s).toNat (index s).toNat).toBitVec ∧
      t.mem = callMemory s ∧
      (∀ reg : BitVec 5, 8 ≤ reg.toNat → t.regs.read reg = s.regs.read reg)

end Quic.RangeRemove.ARM64
