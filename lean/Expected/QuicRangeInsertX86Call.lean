import Expected.QuicRangeInsertX86Exit
import Expected.QuicRangeInsertContract

namespace Quic.RangeInsert.X86_64
open X86

def rangeAddr (space : Val) (cursor : Nat) : Val :=
  space + 80 + BitVec.ofNat 64 (16 * cursor)

def copyRange (mem : Mem) (space : Val) (cursor : Nat) : Mem :=
  let dest := rangeAddr space cursor
  (mem.writeSize .q dest (mem.readSize .q (dest - 16))).writeSize .q
    (dest + 8) (mem.readSize .q (dest - 8))

def copyRanges (space : Val) (cursor : Nat) (mem : Mem) : Nat → Mem
  | 0 => mem
  | fuel + 1 => copyRanges space (cursor - 1) (copyRange mem space cursor) fuel

def EndpointApart (base : Val) (s : Cpu) : Prop :=
  ∀ cursor, cursor < 12 → ∀ half, half = 0 ∨ half = 8 →
    let p := rangeAddr s.regs.rdi cursor + half
    Apart base p ∧ StackApart s p

structure CallEntry (base : Val) (s : Cpu) : Prop where
  image : HasImage base s.mem
  live : s.ms = none
  pc : s.rip = base
  loadCanonical : canonical (addr base 33) = true
  loopCanonical : canonical (addr base 39) = true
  exitCanonical : canonical (addr base 75) = true
  discardCanonical : canonical (addr base 97) = true
  rejectCanonical : canonical (addr base 100) = true
  returnCanonical : canonical (returnAddress s) = true
  countApart : Apart base (s.regs.rdi + 72)
  countStack : StackApart s (s.regs.rdi + 72)
  endpoints : EndpointApart base s

def callMemory (s : Cpu) : Mem :=
  if ((count s).toNat ≤ 12 ∧ (index s).toNat ≤ (count s).toNat) ∧ (index s).toNat < 12 then
    let cursor := (insertionCursor s).toNat
    let index := (index s).toNat
    let space := s.regs.rdi
    let dest := rangeAddr space index
    let mem := copyRanges space cursor s.mem (cursor - index)
    ((mem.writeSize .q dest (packet s)).writeSize .q (dest + 8) (packet s)).writeSize .q
      (space + 72) (insertionCursor s + 1)
  else s.mem

def loopTrace (base space : Val) (cursor : Nat) : Nat → List Event
  | 0 => []
  | fuel + 1 =>
    iterationTrace base (rangeAddr space cursor - 80) ++ loopTrace base space (cursor - 1) fuel

def callTrace (base : Val) (s : Cpu) : List Event :=
  if ((count s).toNat ≤ 12 ∧ (index s).toNat ≤ (count s).toNat) ∧ (index s).toNat < 12 then
    let cursor := (insertionCursor s).toNat
    let index := (index s).toNat
    let space := s.regs.rdi
    entryTrace base s ++ loopTrace base space cursor (cursor - index) ++
      exitTrace base (rangeAddr space index - 80) space s.regs.rsp
  else entryTrace base s

def preserved (r : GPR) : Prop := r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15

def CallExpected : Prop :=
  ∀ base s, CallEntry base s →
    ∃ t, Traced base (callTrace base s) s t ∧ (callTrace base s).length ≤ 144 ∧
      t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
      t.regs.rax = (Quic.RangeInsert.status (count s).toNat (index s).toNat).toBitVec ∧
      t.mem = callMemory s ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r)

def bytes (m : Mem) : ByteMemory :=
  fun addr => if addr < 2^64 then UInt8.ofBitVec (m.read (BitVec.ofNat 64 addr)) else 0

def BytesExpected : Prop :=
  ∀ (s : Cpu), s.regs.rdi.toNat + spaceSize ≤ 2^64 →
    bytes (callMemory s) =
      memoryAfter (bytes s.mem) s.regs.rdi.toNat (count s).toNat (index s).toNat
        (UInt64.ofBitVec (packet s))

end Quic.RangeInsert.X86_64
