import Expected.QuicSetLossTimerRFCX86_64AntiGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event apart)

def prologueStores (s : Cpu) : List (Val × Val) :=
  [(s.regs.rsp - 8, s.regs.rbx), (s.regs.rsp - 16, s.regs.rbp),
   (s.regs.rsp - 24, s.regs.r12), (s.regs.rsp - 32, s.regs.r13)]

def PrologueExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base → memoryImage base s.mem = image →
    apart base image.length (s.regs.rsp - 32) 32 →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(base, none, some (s.regs.rsp - 8, 8)), (base + 1, none, some (s.regs.rsp - 16, 8)),
        (base + 2, none, some (s.regs.rsp - 24, 8)), (base + 4, none, some (s.regs.rsp - 32, 8)),
        (base + 6, none, none)] ∧
      t.rip = base + 10 ∧ t.ms = none ∧ t.regs = {s.regs with rsp := s.regs.rsp - 56} ∧
      t.mem = (prologueStores s).foldl (fun m (a, v) => m.writeSize .q a v) s.mem ∧
      memoryImage base t.mem = image

end Quic.SetLossTimer.RFC9002.X86_64
