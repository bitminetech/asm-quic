import Expected.QuicTPIntX86_64WriterCall
import Expected.QuicTPIntX86_64CopySetup
import Expected.QuicTPIntX86_64Copy

namespace Quic.TPInt.X86_64

open X86

def stageScratch (sp a : Val) : Prop :=
  (∃ i < 8, a = address (sp - 8) i) ∨ (∃ i < 40, a = address (sp+64) i)

def stageCopyAddress (stage : Fin 3) : Nat := writerSetupOffset stage+63

def StageExpected : Prop :=
  ∀ base stage s (e : WriterCallEntry base stage s),
    let wire := Quic.Vput.encode (UInt64.ofBitVec s.regs.rsi) e.valueBound
    ∀ prior : Nat, prior+wire.length ≤ 24 →
      s.regs.rdi = address (s.regs.rsp+32) prior →
      s.flags.df = false →
      canonical (address base (writerSetupOffset stage+45)) = true →
      ∃ (initial ret start finish : Cpu) (trace : List Quic.Vput.X86_64.Observation),
        Fetched base s (writerSetupPCs base stage) initial ∧
        Quic.Vput.X86_64.Entry (writerBase base) initial ∧
        Quic.Vput.X86_64.final (writerBase base) initial = some (ret,trace) ∧
        Fetched base ret (copySetupPCs base stage) start ∧
        Fetched base start (List.replicate (wire.length+1) (address base (stageCopyAddress stage))) finish ∧
        finish.rip = address base (stageCopyAddress stage+2) ∧ finish.ms = none ∧
        finish.flags.df = false ∧
        finish.regs.rsp = s.regs.rsp ∧ finish.regs.rdi = address (s.regs.rsp+32) (prior+wire.length) ∧
        finish.regs.r12 = s.regs.r12 ∧ finish.regs.r13 = s.regs.r13 ∧
        finish.regs.r14 = s.regs.r14 ∧ finish.regs.r15 = s.regs.r15 ∧
        (∀ i (h : i < wire.length), finish.mem.read (address s.regs.rdi i) = wire[i].toBitVec) ∧
        (∀ a, ¬ stageScratch s.regs.rsp a → (∀ i < wire.length, a ≠ address s.regs.rdi i) →
          finish.mem.read a = s.mem.read a)

end Quic.TPInt.X86_64
