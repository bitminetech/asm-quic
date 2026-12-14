import Expected.QuicTPIntX86_64BridgeTrace
import Expected.QuicTPIntX86_64ObservedStage
import Expected.QuicTPIntX86_64WriterTrace
import Expected.QuicTPIntX86_64Bridge
import Expected.QuicTPIntX86_64Stage

namespace Quic.TPInt.X86_64

open X86
open Quic.Baseline (Region)

structure StageMap (base sp : Val) : Prop where
  codeStack : apart base 318 (sp - 8) 112
  writerStack : apart (writerBase base) Quic.Vput.X86_64.bytes.length (sp - 8) 112
  writerValid : (Region.mk (writerBase base) Quic.Vput.X86_64.bytes.length).Valid
  writerCanonical : ∀ off ∈ Quic.Vput.X86_64.sites, canonical (address (writerBase base) off) = true
  targetCanonical : canonical (writerBase base) = true
  resumeCanonical : ∀ stage : Fin 3, canonical (address base (writerSetupOffset stage+39)) = true
  guardCanonical : ∀ stage : Fin 3, canonical (address base (writerSetupOffset stage+45)) = true
  noUnderflow : 8 ≤ sp.toNat
  stackValid : sp.toNat+104 ≤ 2^64
  aligned : sp.toNat % 16 = 0
  writerOutput : (Region.mk (writerBase base) Quic.Vput.X86_64.bytes.length).Disjoint (Region.mk (sp+80) 16)

structure StageRun (base : Val) (stage : Fin 3) (s t : Cpu) (n : Nat) : Prop where
  addresses : ∃ src leaf,
    AddressFetched base s (bridgeEvents base stage s.regs.rsp) src ∧
    src = {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s} ∧
    src.regs.rsp = s.regs.rsp ∧ WriterCallEntry base stage src ∧
    Quic.Vput.widthClass src.regs.rsi = n ∧ WriterObserved base stage src leaf ∧
    ObservedStage base stage src t n leaf ∧
    (∃ prior : Nat, prior+n ≤ 24 ∧ src.regs.rdi = address (s.regs.rsp+32) prior ∧
      t.regs.rdi = address (s.regs.rsp+32) (prior+n)) ∧
    t.regs.rsp = s.regs.rsp
  execution : ∃ (source initial ret start : Cpu) (trace : List Quic.Vput.X86_64.Observation),
    Fetched base s (bridgePCs base stage) source ∧
    source = {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s} ∧
    Fetched base source (writerSetupPCs base stage) initial ∧
    Quic.Vput.X86_64.Entry (writerBase base) initial ∧
    Quic.Vput.X86_64.final (writerBase base) initial = some (ret,trace) ∧
    Fetched base ret (copySetupPCs base stage) start ∧
    Fetched base start (List.replicate (n+1) (address base (stageCopyAddress stage))) t

def StageAdvanceExpected : Prop :=
  ∀ base (stage : Fin 3) s, StageMap base s.regs.rsp →
    s.rip = address base (beforeWriter stage) → s.ms = none → s.flags.df = false →
    memoryImage base s.mem = bytes →
    Quic.Vput.X86_64.memoryImage (writerBase base) s.mem = Quic.Vput.X86_64.bytes →
    ∀ bound : (bridgeRegs stage s).rsi.toNat < 2^62,
      let wire := Quic.Vput.encode (UInt64.ofBitVec (bridgeRegs stage s).rsi) bound
      ∀ prior : Nat, prior+wire.length ≤ 24 →
        (bridgeRegs stage s).rdi = address (s.regs.rsp+32) prior →
        ∃ t, StageRun base stage s t wire.length ∧
          t.rip = address base (stageCopyAddress stage+2) ∧ t.ms = none ∧ t.flags.df = false ∧
          t.regs.rsp = s.regs.rsp ∧ t.regs.rdi = address (s.regs.rsp+32) (prior+wire.length) ∧
          t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
          t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
          memoryImage base t.mem = bytes ∧
          Quic.Vput.X86_64.memoryImage (writerBase base) t.mem = Quic.Vput.X86_64.bytes ∧
          (∀ i (h : i < wire.length), t.mem.read (address (address (s.regs.rsp+32) prior) i) = wire[i].toBitVec) ∧
          (∀ a, ¬stageScratch s.regs.rsp a → (∀ i < wire.length, a ≠ address (address (s.regs.rsp+32) prior) i) →
            t.mem.read a = s.mem.read a)

end Quic.TPInt.X86_64
