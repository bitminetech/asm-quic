import Expected.QuicTPIntX86_64PrefixTrace
import Expected.QuicTPIntX86_64WidthFetch
import Expected.QuicTPIntX86_64Staging
import Expected.QuicTPIntX86_64Restore

namespace Quic.TPInt.X86_64

open X86
open Quic.Baseline (Region)

structure CallEntry (base : Val) (s : Cpu) : Prop where
  width : WidthEntry base s
  staging : StageMap base (stackBase s+8)
  idBound : (s.mem.readSize .q s.regs.rdi).toNat < 2^62
  idAligned : s.regs.rdi.toNat % 8 = 0
  capacityAligned : s.regs.rdx.toNat % 8 = 0
  outAligned : s.regs.rcx.toNat % 8 = 0
  idValid : (Region.mk s.regs.rdi 8).Valid
  capacityValid : (Region.mk s.regs.rdx 8).Valid
  outValid : (Region.mk s.regs.rcx 32).Valid
  returnValid : (Region.mk s.regs.rsp 8).Valid
  continuation : canonical (s.mem.readSize .q s.regs.rsp) = true
  restoreCanonical : canonical (address base 303) = true
  callerDirection : s.flags.df = false
  writerImage : Quic.Vput.X86_64.memoryImage (writerBase base) s.mem = Quic.Vput.X86_64.bytes
  writerFrame : apart (writerBase base) Quic.Vput.X86_64.bytes.length (stackBase s) 160
  codeOutput : apart base 318 s.regs.rcx 32
  stackOutput : apart (stackBase s) 168 s.regs.rcx 32
  idOutput : apart s.regs.rdi 8 s.regs.rcx 32
  valueOutput : apart s.regs.rsi 8 s.regs.rcx 32
  capacityOutput : apart s.regs.rdx 8 s.regs.rcx 32

def entryWidth (s : Cpu) (h : (s.mem.readSize .q s.regs.rsi).toNat < 2^62) : Val :=
  (Quic.TPInt.widthWord (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi)) h).toBitVec

def widthReturnMem (base : Val) (s : Cpu) (h : (s.mem.readSize .q s.regs.rsi).toNat < 2^62) : Mem :=
  ((writeWords s.mem (saves s)).writeSize .q (stackBase s) (address base 39)).writeSize .q
    (widthPointer s) (entryWidth s h)

structure PrefixRun (base : Val) (s t : Cpu) : Prop where
  addresses : ∃ initial, AddressFetched base s (prefixEvents base s) initial ∧
    Quic.Vlen.X86_64.Entry (widthBase base) initial ∧
    widthImage (widthBase base) initial.mem = Quic.Vlen.X86_64.bytes ∧
    initial.regs.rdi = s.regs.rsi ∧ initial.regs.rsi = stackBase s + 64 ∧
    initial.regs.rsp = stackBase s ∧ initial.mem.readSize .q initial.regs.rsp = address base 39 ∧
    initial.mem.readSize .q initial.regs.rdi = s.mem.readSize .q s.regs.rsi ∧
    widthRun (widthBase base) (Quic.Vlen.X86_64.fuel initial) initial =
      some (t,(Quic.Vlen.X86_64.observations (widthBase base) initial).1)
  steps : ∃ (initial : Cpu) (trace : List Val),
    Fetched base s (prefixPCs base) initial ∧
    Quic.Vlen.X86_64.Entry (widthBase base) initial ∧
    widthRun (widthBase base) (Quic.Vlen.X86_64.fuel initial) initial = some (t,trace)

def CallPrefixExpected : Prop :=
  ∀ base s (e : CallEntry base s), ∃ t,
    PrefixRun base s t ∧ t.rip = address base 39 ∧ t.ms = none ∧ t.flags.df = false ∧
    t.regs.rsp = stackBase s+8 ∧ t.mem = widthReturnMem base s e.width.valueBound ∧
    t.regs.r13 = s.mem.readSize .q s.regs.rdi ∧ t.regs.r12 = s.mem.readSize .q s.regs.rsi ∧
    t.regs.r14 = s.mem.readSize .q s.regs.rdx ∧ t.regs.r15 = s.regs.rcx ∧
    memoryImage base t.mem = bytes ∧
    Quic.Vput.X86_64.memoryImage (writerBase base) t.mem = Quic.Vput.X86_64.bytes ∧
    t.mem.readSize .q (t.regs.rsp+56) = entryWidth s e.width.valueBound ∧
    (∀ p, (∀ j < 160, p ≠ address (stackBase s) j) → t.mem.read p = s.mem.read p)

end Quic.TPInt.X86_64
