import Expected.QuicRangeInsertRISCV64Exit

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def copyLoop (c : RunContext) (s : RAMMachine) (cursor fuel : Nat) : RAMMachine :=
  Nat.rec (motive := fun _ => RAMMachine → Nat → RAMMachine)
    (fun state _ => state) (fun _ rest state k => rest (copyState c state k) (k - 1))
    fuel s cursor

def callRAM (c : RunContext) : RAMMachine :=
  let n := (count c).toNat
  let i := (index c).toNat
  if n ≤ 12 ∧ i ≤ n ∧ i < 12 then
    exitRAM c (copyLoop c c.initial (cursorStart c) (cursorStart c - i))
      i (packet c) (BitVec.ofNat 64 (cursorStart c))
  else c.initial

def loopTrace (c : RunContext) (cursor : Nat) : Nat → List Event
  | 0 => []
  | fuel+1 => iterationTrace c cursor ++ loopTrace c (cursor-1) fuel

def callTrace (c : RunContext) : List Event :=
  let n := (count c).toNat
  let i := (index c).toNat
  if n ≤ 12 ∧ i ≤ n ∧ i < 12 then
    entryTrace c ++ loopTrace c (cursorStart c) (cursorStart c - i) ++ exitTrace c i
  else entryTrace c

def CallExpected : Prop :=
  ∀ c p, CallEntry c p →
    ∃ t, Traced c (callTrace c) c.initial t ∧ (callTrace c).length ≤ 120 ∧
      Returned c t p.link (Quic.RangeInsert.status (count c).toNat (index c).toNat).toBitVec ∧
      t.mem = (callRAM c).mem

def bytes (s : RAMMachine) : ByteMemory :=
  fun address => UInt8.ofBitVec ((s.mem[address]?).getD 0)

def physicalSpace (c : RunContext) : Nat := (c.physical c.space).toNat

structure LinearState (c : RunContext) : Prop where
  virtualFits : c.space.toNat + spaceSize ≤ 2^64
  physicalFits : physicalSpace c + spaceSize ≤ 2^64
  contiguous : ∀ off, off < spaceSize →
    c.physical (c.space + BitVec.ofNat 64 off) = c.physical c.space + BitVec.ofNat 64 off

def BytesExpected : Prop :=
  ∀ c, LinearState c →
    bytes (callRAM c) = memoryAfter (bytes c.initial) (physicalSpace c) (count c).toNat (index c).toNat
      (UInt64.ofBitVec (packet c))

end Quic.RangeInsert.RISCV64
