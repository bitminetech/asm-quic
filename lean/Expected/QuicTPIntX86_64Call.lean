import Expected.QuicTPIntX86_64RestoreTrace
import Expected.QuicTPIntX86_64CallPrefix
import Expected.QuicTPIntX86_64Finish

namespace Quic.TPInt.X86_64

open X86

def expectedWire (s : Cpu) (e : CallEntry base s) : List UInt8 :=
  Quic.TPInt.encode ⟨(s.mem.readSize .q s.regs.rdi).toNat,e.idBound⟩
    ⟨(s.mem.readSize .q s.regs.rsi).toNat,e.width.valueBound⟩

structure CallRun (base : Val) (s out : Cpu) (wire : List UInt8) : Prop where
  execution : ∃ (pref a b stage finish : Cpu) (idBound : pref.regs.r13.toNat < 2^62)
    (valueBound : pref.regs.r12.toNat < 2^62),
    pref.regs.rsp = stackBase s+8 ∧ pref.regs.r13 = s.mem.readSize .q s.regs.rdi ∧
    pref.regs.r12 = s.mem.readSize .q s.regs.rsi ∧ stage.regs.rsp = stackBase s+8 ∧
    stage.regs.r14 = s.mem.readSize .q s.regs.rdx ∧ stage.regs.r15 = s.regs.rcx ∧
    AddressFetched base finish (restoreEvents base (stackBase s+8) (s.mem.readSize .q s.regs.rsp)) out ∧
    PrefixRun base s pref ∧
    StageRun base 0 pref a (stagedID pref idBound).length ∧
    StageRun base 1 a b (stagedValueLength pref valueBound).length ∧
    StageRun base 2 b stage (stagedValue pref valueBound).length ∧
    wire = (stagedID pref idBound ++ stagedValueLength pref valueBound) ++ stagedValue pref valueBound ∧
    FinishRun base stage finish wire.length ∧
    Fetched base finish (restorePCs base) out

def CallAtExpected (base : Val) : Prop :=
  ∀ s (e : CallEntry base s),
    let wire := expectedWire s e
    let available := s.mem.readSize .q s.regs.rdx
    ∃ t, CallRun base s t wire ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none ∧ t.flags.df = false ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
      (if available.toNat < wire.length then
        t.regs.rax = 1 ∧ (∀ i < 32, t.mem.read (address s.regs.rcx i) = s.mem.read (address s.regs.rcx i))
       else t.regs.rax = 0 ∧ t.mem.readSize .q s.regs.rcx = BitVec.ofNat 64 wire.length ∧
          ∀ i (h : i < wire.length), t.mem.read (address (s.regs.rcx+8) i) = wire[i].toBitVec) ∧
      (∀ p, (∀ j < 160, p ≠ address (stackBase s) j) →
        (∀ j < (if available.toNat < wire.length then 0 else 8+wire.length), p ≠ address s.regs.rcx j) →
        t.mem.read p = s.mem.read p)

def CallExpected : Prop := ∀ base, CallAtExpected base

end Quic.TPInt.X86_64
