import Expected.QuicTPIntX86_64WriterSetup

namespace Quic.TPInt.X86_64

open X86

def copySetupPCs (base : Val) (stage : Fin 3) : List Val :=
  [39, 41, 45, 50, 55, 60].map (fun i => address base (writerSetupOffset stage+i))

def CopySetupExpected : Prop :=
  ∀ (base : Val) (stage : Fin 3) (s : Cpu),
    s.rip = address base (writerSetupOffset stage+39) →
    s.ms = none →
    memoryImage base s.mem = bytes →
    s.regs.rax = 0 →
    canonical (address base (writerSetupOffset stage+45)) = true →
    ∃ t, Fetched base s (copySetupPCs base stage) t ∧
      t.rip = address base (writerSetupOffset stage+63) ∧ t.ms = none ∧
      t.flags.df = s.flags.df ∧ t.mem = s.mem ∧
      t.regs = {s.regs with
        rdi := s.mem.readSize .q (s.regs.rsp+96)
        rsi := s.regs.rsp+88
        rdx := s.mem.readSize .q (s.regs.rsp+80)
        rcx := s.mem.readSize .q (s.regs.rsp+80) }

end Quic.TPInt.X86_64
