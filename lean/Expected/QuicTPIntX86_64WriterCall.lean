import Expected.QuicTPIntX86_64WriterSetup
import Requirements.QuicVputX86_64

namespace Quic.TPInt.X86_64

open X86
open Quic.Baseline (Region)

structure WriterCallEntry (base : Val) (stage : Fin 3) (s : Cpu) : Prop where
  pc : s.rip = address base (writerSetupOffset stage)
  live : s.ms = none
  image : memoryImage base s.mem = bytes
  codeStack : apart base 318 (s.regs.rsp - 8) 112
  writerStack : apart (writerBase base) Quic.Vput.X86_64.bytes.length (s.regs.rsp - 8) 112
  writerImage : Quic.Vput.X86_64.memoryImage (writerBase base) s.mem = Quic.Vput.X86_64.bytes
  writerValid : (Region.mk (writerBase base) Quic.Vput.X86_64.bytes.length).Valid
  writerCanonical : ∀ off ∈ Quic.Vput.X86_64.sites, canonical (address (writerBase base) off) = true
  targetCanonical : canonical (writerBase base) = true
  resumeCanonical : canonical (address base (writerSetupOffset stage + 39)) = true
  noUnderflow : 8 ≤ s.regs.rsp.toNat
  stackValid : s.regs.rsp.toNat + 104 ≤ 2^64
  aligned : s.regs.rsp.toNat % 16 = 0
  valueBound : s.regs.rsi.toNat < 2^62
  writerOutput : (Region.mk (writerBase base) Quic.Vput.X86_64.bytes.length).Disjoint
    (Region.mk (s.regs.rsp + 80) 16)

def WriterCallExpected : Prop :=
  ∀ base stage s (e : WriterCallEntry base stage s),
    let wire := Quic.Vput.encode (UInt64.ofBitVec s.regs.rsi) e.valueBound
    let dest := s.regs.rsp + 80
    ∃ (initial ret : Cpu) (trace : List Quic.Vput.X86_64.Observation),
      Fetched base s (writerSetupPCs base stage) initial ∧
      (∃ entry : Quic.Vput.X86_64.Entry (writerBase base) initial,
        Quic.Vput.X86_64.final (writerBase base) initial = some (ret,trace)) ∧
      ret.rip = address base (writerSetupOffset stage + 39) ∧ ret.ms = none ∧
      ret.regs = {s.regs with rax := 0, rdi := s.regs.rsp+64, rsi := s.regs.rsp+72, rdx := dest, rcx := ret.regs.rcx, r8 := ret.regs.r8} ∧
      ret.mem.readSize .q dest = BitVec.ofNat 64 wire.length ∧
      (∀ i (h : i < wire.length), ret.mem.read (Quic.Vput.wireAddress dest i) = wire[i].toBitVec) ∧
      (∀ a, (∀ i < 8 + Quic.Vput.widthClass s.regs.rsi, a ≠ address dest i) →
        ret.mem.read a = (writerSetupMem s.mem s.regs.rsp s.regs.rsi s.regs.rdi
          (address base (writerSetupOffset stage + 39))).read a)

end Quic.TPInt.X86_64
