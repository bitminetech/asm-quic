import Models.QuicOnAckX86Entry

namespace Quic.OnAck.X86_64

open X86

def EntryExpected : Prop :=
  ∀ (base : Val) (s : Cpu), s.ms = none → s.rip = base + 14 → memoryImage base s.mem = image →
    ∃ t events, Fetched base s events t ∧
      t.rip = base + 38 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = { s.regs with
        r15 := s.regs.rdi
        rbx := s.mem.readSize .q s.regs.rsi + s.regs.rdi
        rbp := s.mem.readSize .q (s.regs.rsi + 8)
        r12 := s.regs.rdx
        r13 := s.mem.readSize .q (s.regs.rsi + 16)
        rcx := s.mem.readSize .q (s.regs.rsi + 24) } ∧
      events = [(base + 14, none), (base + 17, some (s.regs.rsi, 8)), (base + 20, none),
        (base + 23, some (s.regs.rsi + 8, 8)), (base + 27, none),
        (base + 30, some (s.regs.rsi + 16, 8)), (base + 34, some (s.regs.rsi + 24, 8))]

end Quic.OnAck.X86_64
