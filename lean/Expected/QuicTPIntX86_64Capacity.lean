import Expected.QuicTPIntX86_64Prefix

namespace Quic.TPInt.X86_64

open X86

def capacityPCs (base : Val) : List Val :=
  [262,265,270,273,276,281,284].map (address base)

def stagedLength (s : Cpu) : Val := s.regs.rdi - (s.regs.rsp+32)

def CapacityExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.rip = address base 262 →
    s.ms = none →
    memoryImage base s.mem = bytes →
    canonical (address base 303) = true →
    ∃ t, Fetched base s (capacityPCs base) t ∧
      t.rip = address base (if s.regs.r14.toNat < (stagedLength s).toNat then 303 else 286) ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧
      t.regs = {s.regs with rax := 1, rdx := stagedLength s, rsi := s.regs.rsp+32}

end Quic.TPInt.X86_64
