import Expected.QuicSetLossTimerRFCX86_64LossScan

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart)

def timerStack (s : Cpu) : Val := s.regs.rsp - 64

def initialLoss (s : Cpu) : Val :=
  let r := recovery (fun a => s.mem.readSize .q a) s.regs.rdi s.regs.rsi
  earlier (r.space .application).lossTime
    (earlier (r.space .handshake).lossTime (r.space .initial).lossTime)

structure EntryScan (base : Val) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = base
  timerImage : memoryImage base s.mem = image
  leafImage : Quic.Space.X86_64.memoryImage (spaceBase base) s.mem = Quic.Space.Registered.image .linuxX86
  timerFrame : apart base image.length (timerStack s) 64
  leafFrame : apart (spaceBase base) 22 (timerStack s) 64
  lossFrame : ∀ i : Fin 3, apart (lossSlot s.regs.rdi (BitVec.ofNat 64 i.val)) 8 (timerStack s) 64
  space : canonical (spaceBase base) = true
  continuation : canonical (base + 48) = true
  branch : canonical (base + 69) = true
  again : canonical (base + 27) = true

def EntryScanExpected : Prop :=
  ∀ base s, EntryScan base s →
    ∃ trace t, LinkedFetched base s trace t ∧ 66 ≤ trace.length ∧ trace.length ≤ 69 ∧
      t.rip = base + 78 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp - 56 ∧ t.regs.rbx = s.regs.rdi ∧
      t.regs.rbp = 3 ∧ t.regs.r12 = initialLoss s ∧
      (∀ a, apart a 1 (timerStack s) 64 → t.mem.read a = s.mem.read a)

end Quic.SetLossTimer.RFC9002.X86_64
