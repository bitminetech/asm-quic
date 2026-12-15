import Expected.QuicSetLossTimerRFCARM64CreditRun

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (Event)

def amplificationPrefixTrace (base conn role : Word) : List Event :=
  [(addr base 26, [(conn + roleOffset, 8)], []), (addr base 27, [], [])] ++
  if role = 0 then [] else
  [(addr base 28, [(conn + flagsOffset, 8)], []), (addr base 29, [], [])]

def AmplificationPrefixExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 26 →
    let conn := ptr s 19
    let role := s.mem.read64 (conn + roleOffset)
    let flags := s.mem.read64 (conn + flagsOffset)
    s.mem.canRead (conn + roleOffset) 8 = true →
    (role ≠ 0 → s.mem.canRead (conn + flagsOffset) 8 = true) →
    ∃ t, Retired (program base) s (amplificationPrefixTrace base conn role) t ∧
      t.pc = addr base (if role = 0 ∨ flags.getLsbD 5 = true then 40 else 30) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ∀ reg : BitVec 5, reg ≠ 9#5 → ptr t reg = ptr s reg

def amplificationTrace (base conn role flags : Word) : List Event :=
  amplificationPrefixTrace base conn role ++
  if role = 0 ∨ flags.getLsbD 5 = true then []
  else (List.range 10).map fun i => (addr base (i + 30),
    if i = 0 then [(conn + receiveOffset, 8)]
    else if i = 4 then [(conn + transmitOffset, 8)] else [], [])

def AmplificationExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 26 →
    let conn := ptr s 19
    let i := inputsAt s.mem.read64 conn 0
    s.mem.canRead (conn + roleOffset) 8 = true →
    (i.recovery.role ≠ 0 → s.mem.canRead (conn + flagsOffset) 8 = true) →
    (i.recovery.role ≠ 0 → i.recovery.flags.getLsbD 5 = false →
      s.mem.canRead (conn + receiveOffset) 8 = true ∧ s.mem.canRead (conn + transmitOffset) 8 = true) →
    ∃ t, Retired (program base) s (amplificationTrace base conn i.recovery.role i.recovery.flags) t ∧
      t.pc = addr base (if amplificationBlocked i then 107 else 40) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ∀ reg : BitVec 5, reg < 9 ∨ 13 < reg → ptr t reg = ptr s reg

end Quic.SetLossTimer.RFC9002.ARM64
