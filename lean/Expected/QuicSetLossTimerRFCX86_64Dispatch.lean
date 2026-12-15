import Expected.QuicSetLossTimerRFCX86_64ProbePointer
import Expected.QuicSetLossTimerRFCX86_64LossGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.X86_64 (address ambient)

def withMin (s : Cpu) (m : Val) : Cpu := {s with regs := {s.regs with r12 := m, r13 := probeSpace (atIndex s 2)}}

def postLossDeadline (s : Cpu) : Val :=
  if earlyCommit s then s.regs.r12 else if creditBlocked s then unset else antiDeadlineValue (withMin s (probeMinimum s))

structure DispatchEntry (base : Val) (s : Cpu) (r w x : Val → Prop) : Prop where
  live : s.ms = none
  pc : s.rip = base + 78
  timerImage : memoryImage base s.mem = image
  leafImage : Quic.Space.X86_64.memoryImage (spaceBase base) s.mem = Quic.Space.Registered.image .linuxX86
  leafFrame : apart (spaceBase base) 22 (periodFrame s) 24
  probePto : PeriodEntry base false {s with rip := periodAt base false 0} r w x
  antiPto : PeriodEntry base true {s with rip := periodAt base true 0} r w x
  allFlight : ∀ i : Fin 3, apart (probeSpace (atIndex s i) + spaceFlightOffset) 8 (periodFrame s) 24
  allSent : ∀ i : Fin 3, apart (probeSpace (atIndex s i) + spaceSentOffset) 8 (periodFrame s) 24
  flagsFrame : apart (s.regs.rbx + flagsOffset) 8 (periodFrame s) 24
  ackFrame : apart (s.regs.rbx + 856) 8 (periodFrame s) 24
  roleFrame : apart (s.regs.rbx + 16) 8 (periodFrame s) 24
  clockFrame : apart (periodOriginAddress true s) 8 (periodFrame s) 24
  spaceTarget : canonical (spaceBase base) = true
  spaceReturn : canonical (lookupAt base true 21) = true
  tryPto : canonical (base + 225) = true
  skipPto : canonical (base + 295) = true
  again : canonical (base + 166) = true
  statusTarget : ∀ anti, canonical (statusAt base anti 12) = true
  ready : ∀ anti, canonical (statusAt base anti 19) = true
  addTarget : ∀ anti, canonical (clampAt base anti 8) = true
  doneTarget : ∀ anti, canonical (clampAt base anti 15) = true
  creditFallthrough : canonical (base + 164) = true
  commit : canonical (base + 422) = true

def ProbeResetExpected : Prop :=
  ∀ base s, s.ms = none → s.rip = base + 164 → memoryImage base s.mem = image →
    ∃ t, Fetched base s [(base + 164, none, none)] t ∧
      t.rip = base + 166 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with rbp := 0} ∧ ambient t = ambient s

def DispatchExpected : Prop :=
  ∀ base s r w x, DispatchEntry base s r w x →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 293 ∧
      t.rip = base + 422 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.r12 = postLossDeadline s ∧ ambient t = ambient s ∧
      (∀ a n, apart a n (periodFrame s) 24 →
        ∀ i, i < n → t.mem.read (address a i) = s.mem.read (address a i))

end Quic.SetLossTimer.RFC9002.X86_64
