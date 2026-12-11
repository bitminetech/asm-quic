import Expected.QuicRangesRemoveX86Entry
import Expected.QuicRangesRemoveContract

namespace Quic.RangesRemove.X86_64
open X86

def rangeAddr (space : Val) (cursor : Nat) : Val := space + 8 + BitVec.ofNat 64 (16 * cursor)

def copyRange (m : Mem) (space : Val) (cursor : Nat) : Mem :=
  let src := rangeAddr space (cursor+1)
  let dst := rangeAddr space cursor
  let m' := m.writeSize .q dst (m.readSize .q src)
  m'.writeSize .q (dst+8) (m'.readSize .q (src+8))

def copyRanges (space : Val) (cursor : Nat) (m : Mem) : Nat → Mem
  | 0 => m
  | fuel+1 => copyRanges space (cursor+1) (copyRange m space cursor) fuel

def EndpointApart (base : Val) (s : Cpu) : Prop :=
  ∀ cursor, cursor < (capacity s).toNat → ∀ half, half = 0 ∨ half = 8 →
    let p := rangeAddr s.regs.rdi cursor + half
    Apart base p ∧ StackApart s p

structure CallEntry (base : Val) (s : Cpu) : Prop where
  image : HasImage base s.mem
  live : s.ms = none
  pc : s.rip = base
  loopCanonical : canonical (addr base 21) = true
  exitCanonical : canonical (addr base 60) = true
  rejectCanonical : canonical (addr base 67) = true
  returnCanonical : canonical (returnAddress s) = true
  countApart : ByteApart base s.regs.rdi
  countStack : StackByteApart s s.regs.rdi
  endpoints : EndpointApart base s
  capacitySupported : supportedCapacity (capacity s).toNat

def callMemory (s : Cpu) : Mem :=
  let n := (count s).toNat
  let i := (index s).toNat
  let space := s.regs.rdi
  if n ≤ (capacity s).toNat ∧ i < n then
    (copyRanges space i s.mem (n-1-i)).writeSize .b space (Value.trunc .b (Value.trunc .d (Value.trunc .d (count s)-1)))
  else s.mem

def callSteps (s : Cpu) : Nat :=
  let n := (count s).toNat
  let i := (index s).toNat
  if (capacity s).toNat < n then 6 else if n ≤ i then 8 else 14 + 12 * (n-1-i)

def preserved (r : GPR) : Prop := r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15

def CallExpected : Prop :=
  ∀ base s, CallEntry base s →
    ∃ t, CountedSteps base (callSteps s) s t ∧ callSteps s ≤ 74 ∧
      t.rip = returnAddress s ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none ∧
      t.regs.rax = (Quic.RangesRemove.status (count s).toNat (index s).toNat (capacity s).toNat).toBitVec ∧
      t.mem = callMemory s ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r)

end Quic.RangesRemove.X86_64
