import Expected.QuicSetLossTimerRFCX86_64Lookup

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.Space.X86_64 (ambient nonvolatile)

/-- Entry to the space leaf after the dynamic nested CALL. -/
structure SpaceEntry (base : Val) (s : Cpu) : Prop where
  running : s.ms = none
  pc : s.rip = base
  image : Quic.Space.X86_64.memoryImage base s.mem = Quic.Space.Registered.image .linuxX86
  index : Quic.Space.Registered.validIndex (Quic.Space.X86_64.input s)
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 22 → j < 8 →
    base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j

def SpaceExpected : Prop :=
  ∀ base s, SpaceEntry base s →
    ∃ (trace : List Event) (t : Cpu), Quic.Space.X86_64.Fetched base s trace t ∧
      trace = [(base, some (s.regs.rdi, 8), none), (base + 3, none, none), (base + 10, none, none),
        (base + 16, none, some (s.regs.rsi, 8)), (base + 19, none, none),
        (base + 21, some (s.regs.rsp, 8), none)] ∧
      t.mem = s.mem.writeSize .q s.regs.rsi (Quic.Space.Registered.result (Quic.Space.X86_64.input s)) ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.ms = none ∧ t.regs.rax = 0 ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

structure LookupEntry (base : Val) (probe : Bool) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = lookupAt base probe 0
  timerImage : memoryImage base s.mem = image
  leafImage : Quic.Space.X86_64.memoryImage (spaceBase base) s.mem = Quic.Space.Registered.image .linuxX86
  timerFrame : Quic.PTOPeriod.apart base image.length (s.regs.rsp - 8) 24
  leafFrame : Quic.PTOPeriod.apart (spaceBase base) 22 (s.regs.rsp - 8) 24
  index : Quic.Space.Registered.validIndex s.regs.rbp
  target : canonical (spaceBase base) = true
  continuation : canonical (lookupAt base probe 21) = true

def LookupReturnExpected : Prop :=
  ∀ base probe s, LookupEntry base probe s →
    ∃ timerTrace leafTrace u t,
      Fetched base s timerTrace u ∧
      Quic.Space.X86_64.Fetched (spaceBase base) u leafTrace t ∧
      timerTrace.length + leafTrace.length = 11 ∧
      t.rip = lookupAt base probe 21 ∧ t.regs.rsp = s.regs.rsp ∧
      t.ms = none ∧ t.regs.rax = 0 ∧ nonvolatile t = nonvolatile s ∧
      t.mem = ((s.mem.writeSize .q s.regs.rsp s.regs.rbp).writeSize .q
        (s.regs.rsp - 8) (lookupAt base probe 21)).writeSize .q
        (s.regs.rsp + 8) (Quic.Space.Registered.result s.regs.rbp)

end Quic.SetLossTimer.RFC9002.X86_64
