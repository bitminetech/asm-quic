import Expected.QuicTPIntX86_64Prefix
import Requirements.QuicVlenX86_64

namespace Quic.TPInt.X86_64

open X86
open Quic.Baseline (Region)

def widthPointer (s : Cpu) : Val := stackBase s + 64

def widthImage (base : Val) (m : Mem) : List UInt8 :=
  (List.range Quic.Vlen.X86_64.bytes.length).map (fun i => UInt8.ofBitVec (m.read (address base i)))

structure WidthEntry (base : Val) (s : Cpu) : Prop where
  wrapper : PrefixEntry base s
  stackLow : 160 ≤ s.regs.rsp.toNat
  aligned : s.regs.rsp.toNat % 16 = 8
  valueValid : (Region.mk s.regs.rsi 8).Valid
  valueAligned : s.regs.rsi.toNat % 8 = 0
  valueBound : (s.mem.readSize .q s.regs.rsi).toNat < 2^62
  widthValid : (Region.mk (widthBase base) 53).Valid
  widthStack : apart (widthBase base) 53 (stackBase s) 160
  widthBytes : widthImage (widthBase base) s.mem = Quic.Vlen.X86_64.bytes
  widthMovCanonical : canonical (widthBase base + 47) = true
  returnCanonical : canonical (address base 39) = true
  inputOutput : (Region.mk s.regs.rsi 8).Disjoint (Region.mk (widthPointer s) 8)
  codeOutput : (Region.mk (widthBase base) 53).Disjoint (Region.mk (widthPointer s) 8)

def ThroughWidthExpected : Prop :=
  ∀ (base : Val) (s : Cpu) (e : WidthEntry base s),
    ∃ (initial ret : Cpu), Fetched base s (prefixPCs base) initial ∧
      Quic.Vlen.X86_64.Entry (widthBase base) initial ∧
      widthImage (widthBase base) initial.mem = Quic.Vlen.X86_64.bytes ∧
      ret = Quic.Vlen.X86_64.final (widthBase base) initial ∧
      ret.rip = address base 39 ∧ ret.ms = none ∧ ret.regs.rsp = stackBase s + 8 ∧
      ret.regs.rax = 0 ∧ ret.regs.r12 = s.mem.readSize .q s.regs.rsi ∧
      ret.regs.r13 = s.mem.readSize .q s.regs.rdi ∧ ret.regs.r14 = s.mem.readSize .q s.regs.rdx ∧
      ret.regs.r15 = s.regs.rcx ∧
      ret.mem = ((writeWords s.mem (saves s)).writeSize .q (stackBase s) (address base 39)).writeSize .q
        (widthPointer s) (BitVec.ofNat 64 (Quic.Vlen.width
          (UInt64.ofBitVec (s.mem.readSize .q s.regs.rsi)) e.valueBound))

end Quic.TPInt.X86_64
