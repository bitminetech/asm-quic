import Expected.QuicTPIntX86_64Prefix

namespace Quic.TPInt.X86_64

open X86

def restorePCs (base : Val) : List Val := [303,307,309,311,313,315,316,317].map (address base)

def restoredRegisters (s : Cpu) : Regs :=
  {s.regs with
    r15 := s.mem.readSize .q (s.regs.rsp+104)
    r14 := s.mem.readSize .q (s.regs.rsp+112)
    r13 := s.mem.readSize .q (s.regs.rsp+120)
    r12 := s.mem.readSize .q (s.regs.rsp+128)
    rbp := s.mem.readSize .q (s.regs.rsp+136)
    rbx := s.mem.readSize .q (s.regs.rsp+144)
    rsp := s.regs.rsp+160}

def RestoreExpected : Prop :=
  ∀ (base : Val) (s : Cpu) (continuation : Val),
    s.rip = address base 303 → s.ms = none → memoryImage base s.mem = bytes →
    s.mem.readSize .q (s.regs.rsp+152) = continuation → canonical continuation = true →
    ∃ t, Fetched base s (restorePCs base) t ∧ t.rip = continuation ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs = restoredRegisters s ∧ t.flags.df = s.flags.df

end Quic.TPInt.X86_64
