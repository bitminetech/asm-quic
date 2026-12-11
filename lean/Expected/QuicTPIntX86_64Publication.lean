import Expected.QuicTPIntX86_64Copy

namespace Quic.TPInt.X86_64

open X86

def publicationPCs (base : Val) : List Val := [286,289,293].map (address base)

def PublicationSetupExpected : Prop :=
  ∀ (base : Val) (s : Cpu), s.rip = address base 286 → s.ms = none →
    memoryImage base s.mem = bytes → apart base 318 s.regs.r15 8 →
    Fetched base s (publicationPCs base)
      {s with
        mem := s.mem.writeSize .q s.regs.r15 s.regs.rdx
        regs := {s.regs with rdi := s.regs.r15+8, rcx := s.regs.rdx}
        rip := address base 296}

def PublicationFinishExpected : Prop :=
  ∀ (base : Val) (s : Cpu), s.rip = address base 298 → s.ms = none →
    memoryImage base s.mem = bytes →
    ∃ t, Fetched base s [address base 298, address base 301] t ∧
      t.rip = address base 303 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      t.regs = {s.regs with rax := 0}

end Quic.TPInt.X86_64
