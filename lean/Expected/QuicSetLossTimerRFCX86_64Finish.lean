import Expected.QuicSetLossTimerRFCX86_64AntiGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

/-- Common timer commit and return with the saved words already in the stack frame. -/
def FinishExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base + 422 → memoryImage base s.mem = image →
    (∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rbx + 2304 + BitVec.ofNat 64 j) →
    (∀ i < 40, ∀ j < 8, s.regs.rsp + 24 + BitVec.ofNat 64 i ≠ s.regs.rbx + 2304 + BitVec.ofNat 64 j) →
    canonical (s.mem.readSize .q (s.regs.rsp + 56)) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(base + 422, none, some (s.regs.rbx + 2304, 8)), (base + 429, none, none),
        (base + 431, none, none), (base + 435, some (s.regs.rsp + 24, 8), none),
        (base + 437, some (s.regs.rsp + 32, 8), none), (base + 439, some (s.regs.rsp + 40, 8), none),
        (base + 440, some (s.regs.rsp + 48, 8), none), (base + 441, some (s.regs.rsp + 56, 8), none)] ∧
      t.mem = s.mem.writeSize .q (s.regs.rbx + 2304) s.regs.r12 ∧
      t.rip = s.mem.readSize .q (s.regs.rsp + 56) ∧ t.ms = none ∧
      t.regs = { s.regs with
        rax := 0, rsp := s.regs.rsp + 64,
        r13 := s.mem.readSize .q (s.regs.rsp + 24), r12 := s.mem.readSize .q (s.regs.rsp + 32),
        rbp := s.mem.readSize .q (s.regs.rsp + 40), rbx := s.mem.readSize .q (s.regs.rsp + 48) }

end Quic.SetLossTimer.RFC9002.X86_64
