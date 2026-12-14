import Expected.QuicSetLossTimerRFCX86_64Setup

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event apart)

def lookupStart (probe : Bool) : Nat := if probe then 166 else 27
def lookupAt (base : Val) (probe : Bool) (offset : Nat) : Val :=
  base + BitVec.ofNat 64 (lookupStart probe + offset)
def spaceBase (base : Val) : Val := base + Artifact.calleeOffset .linuxX86 .space

/-- Both loop call sites use the same stack slots and the same linked callee. -/
def LookupCallExpected : Prop :=
  ∀ (base : Val) (probe : Bool) (s : Cpu),
    s.ms = none → s.rip = lookupAt base probe 0 → memoryImage base s.mem = image →
    apart base image.length (s.regs.rsp - 8) 16 →
    canonical (spaceBase base) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(lookupAt base probe 0, none, none), (lookupAt base probe 3, none, some (s.regs.rsp, 8)),
        (lookupAt base probe 7, none, none), (lookupAt base probe 11, none, none),
        (lookupAt base probe 16, none, some (s.regs.rsp - 8, 8))] ∧
      t.rip = spaceBase base ∧ t.ms = none ∧ t.regs = {s.regs with
        rsp := s.regs.rsp - 8, rdi := s.regs.rsp, rsi := s.regs.rsp + 8} ∧
      t.mem = (s.mem.writeSize .q s.regs.rsp s.regs.rbp).writeSize .q
        (s.regs.rsp - 8) (lookupAt base probe 21) ∧ memoryImage base t.mem = image

end Quic.SetLossTimer.RFC9002.X86_64
