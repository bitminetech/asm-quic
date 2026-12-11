import Expected.QuicTPIntX86_64Advance
import Expected.QuicTPIntReference

namespace Quic.TPInt.X86_64

open X86

def stagedID (s : Cpu) (bound : s.regs.r13.toNat < 2^62) : List UInt8 :=
  Quic.Vput.encode (UInt64.ofBitVec s.regs.r13) bound

def stagedValueLength (s : Cpu) (bound : s.regs.r12.toNat < 2^62) : List UInt8 :=
  let value := UInt64.ofBitVec s.regs.r12
  Quic.Vput.encode (Quic.TPInt.widthWord value bound) (Quic.TPInt.widthWord_valid value bound)

def stagedValue (s : Cpu) (bound : s.regs.r12.toNat < 2^62) : List UInt8 :=
  Quic.Vput.encode (UInt64.ofBitVec s.regs.r12) bound

def StagingExpected : Prop :=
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
      (∀ a, (∀ j < 112, a ≠ address (s.regs.rsp - 8) j) → t.mem.read a = s.mem.read a)

end Quic.TPInt.X86_64
