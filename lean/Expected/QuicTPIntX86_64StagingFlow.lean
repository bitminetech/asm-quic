import Expected.QuicTPIntX86_64StageTrace

namespace Quic.TPInt.X86_64

open X86

structure StagingFlow (base : Val) (s a b : Cpu) (valBound : s.regs.r12.toNat < 2^62) : Prop where
  first : WriterCallEntry base 0 (bridgeStart base 0 s)
  second : WriterCallEntry base 1 (bridgeStart base 1 a)
  third : WriterCallEntry base 2 (bridgeStart base 2 b)
  secondStack : a.regs.rsp = s.regs.rsp
  thirdStack : b.regs.rsp = s.regs.rsp
  secondValue : (bridgeRegs 1 a).rsi = (Quic.TPInt.widthWord (UInt64.ofBitVec s.regs.r12) valBound).toBitVec
  thirdValue : (bridgeRegs 2 b).rsi = s.regs.r12

def StagingFlowExpected : Prop :=
  ∀ base s (idBound : s.regs.r13.toNat < 2^62) (valBound : s.regs.r12.toNat < 2^62),
    StageMap base s.regs.rsp → s.rip = address base 39 → s.ms = none → s.flags.df = false →
    memoryImage base s.mem = bytes →
    Quic.Vput.X86_64.memoryImage (writerBase base) s.mem = Quic.Vput.X86_64.bytes →
    s.mem.readSize .q (s.regs.rsp+56) = (Quic.TPInt.widthWord (UInt64.ofBitVec s.regs.r12) valBound).toBitVec →
    let id := stagedID s idBound
    let ln := stagedValueLength s valBound
    let val := stagedValue s valBound
    let wire := (id ++ ln) ++ val
    ∃ (a b t : Cpu),
      StageRun base 0 s a id.length ∧ StageRun base 1 a b ln.length ∧ StageRun base 2 b t val.length ∧
      t.rip = address base 262 ∧ t.ms = none ∧ t.flags.df = false ∧ memoryImage base t.mem = bytes ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
      t.regs.rdi = address (s.regs.rsp+32) wire.length ∧
      (∀ i (h : i < wire.length), t.mem.read (address (s.regs.rsp+32) i) = wire[i].toBitVec) ∧
      (∀ p, (∀ j < 112, p ≠ address (s.regs.rsp - 8) j) → t.mem.read p = s.mem.read p) ∧
      StagingFlow base s a b valBound

end Quic.TPInt.X86_64
