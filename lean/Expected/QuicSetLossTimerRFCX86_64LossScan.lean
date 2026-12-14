import Expected.QuicSetLossTimerRFCX86_64LossIteration

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart)

def lossSlot (conn index : Val) : Val :=
  conn + Quic.Space.Registered.result index + spaceLossOffset

def scanMinimum (s : Cpu) : Val :=
  let loss := fun i => s.mem.readSize .q (lossSlot s.regs.rbx i)
  earlier (loss 2) (earlier (loss 1) (earlier (loss 0) unset))

structure LossScanEntry (base : Val) (s : Cpu) extends LookupEntry base false s where
  branch : canonical (base + 69) = true
  again : canonical (base + 27) = true
  firstIndex : s.regs.rbp = 0
  initialMinimum : s.regs.r12 = unset
  readFrame : ∀ i : Fin 3, apart (lossSlot s.regs.rbx (BitVec.ofNat 64 i.val)) 8 (s.regs.rsp - 8) 24

def LossScanExpected : Prop :=
  ∀ base s, LossScanEntry base s →
    ∃ trace t, LinkedFetched base s trace t ∧ 57 ≤ trace.length ∧ trace.length ≤ 60 ∧
      t.rip = base + 78 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.rbp = 3 ∧ t.regs.r12 = scanMinimum s ∧
      (∀ a, apart a 1 (s.regs.rsp - 8) 24 → t.mem.read a = s.mem.read a)

end Quic.SetLossTimer.RFC9002.X86_64
