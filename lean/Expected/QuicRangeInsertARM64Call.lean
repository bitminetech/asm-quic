import Expected.QuicRangeInsertARM64Entry
import Expected.QuicRangeInsertARM64Exit
import Expected.QuicRangeInsertContract

namespace Quic.RangeInsert.ARM64
open Arm64

def rangeAddr (space : Word) (cursor : Nat) : Word :=
  space + 80 + BitVec.ofNat 64 (16 * cursor)

def copyRange (mem : Memory) (space : Word) (cursor : Nat) : Memory :=
  let dest := rangeAddr space cursor
  (mem.write64 dest (mem.read64 (dest - 16))).write64 (dest + 8) (mem.read64 (dest - 8))

def copyRanges (space : Word) (cursor : Nat) (mem : Memory) : Nat → Memory
  | 0 => mem
  | fuel + 1 => copyRanges space (cursor - 1) (copyRange mem space cursor) fuel

def Apart (base addr : Word) : Prop :=
  ∀ i, i < 8 → ∀ j, j < 128 → addr + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def EndpointPerm (base space : Word) (mem : Memory) : Prop :=
  ∀ cursor, cursor < 12 → ∀ half, half = 0 ∨ half = 8 →
    let addr := rangeAddr space cursor + half
    mem.canRead addr 8 = true ∧ mem.canWrite addr 8 = true ∧ Apart base addr

structure CallEntry (base : Word) (s : State) : Prop where
  image : HasImage base s.mem
  live : s.status = .Running
  pc : s.pc = base
  countReadable : s.mem.canRead (w s 0 + 72) 8 = true
  indexReadable : s.mem.canRead (w s 1) 8 = true
  pnReadable : s.mem.canRead (w s 2) 8 = true
  countWritable : s.mem.canWrite (w s 0 + 72) 8 = true
  countApart : Apart base (w s 0 + 72)
  endpoints : EndpointPerm base (w s 0) s.mem

def callMemory (s : State) : Memory :=
  if (entryCount s).toNat ≤ 12 ∧ (entryIndex s).toNat ≤ (entryCount s).toNat ∧
      (entryIndex s).toNat < 12 then
    let cursor := (adjustedCount s).toNat
    let index := (entryIndex s).toNat
    let space := w s 0
    let dest := rangeAddr space index
    let mem := copyRanges space cursor s.mem (cursor - index)
    ((mem.write64 dest (entryPN s)).write64 (dest + 8) (entryPN s)).write64
      (space + 72) (adjustedCount s + 1)
  else s.mem

def loopTrace (base space : Word) (cursor : Nat) : Nat → List Event
  | 0 => []
  | fuel + 1 => iterationTrace base (rangeAddr space cursor) ++ loopTrace base space (cursor - 1) fuel

def callTrace (base : Word) (s : State) : List Event :=
  if (entryCount s).toNat ≤ 12 ∧ (entryIndex s).toNat ≤ (entryCount s).toNat ∧
      (entryIndex s).toNat < 12 then
    let cursor := (adjustedCount s).toNat
    let index := (entryIndex s).toNat
    let space := w s 0
    entryTrace base s ++ loopTrace base space cursor (cursor - index) ++ exitTrace base (rangeAddr space index) space
  else entryTrace base s

def CallExpected : Prop :=
  ∀ base s, CallEntry base s →
    ∃ t, Traced base (callTrace base s) s t ∧ (callTrace base s).length ≤ 122 ∧
      t.pc = w s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      w t 0 = (Quic.RangeInsert.status (entryCount s).toNat (entryIndex s).toNat).toBitVec ∧
      t.mem = callMemory s ∧
      (∀ r : BitVec 5, 9 ≤ r.toNat → t.regs.read r = s.regs.read r)

end Quic.RangeInsert.ARM64
