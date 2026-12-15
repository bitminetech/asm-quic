import Expected.QuicSetLossTimerRFCX86_64AntiFinish
import Expected.QuicSetLossTimerRFCX86_64LookupMemory

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart)

def probeSpace (s : Cpu) : Val := s.regs.rbx + Quic.Space.Registered.result s.regs.rbp

def probeEligible (s : Cpu) : Prop :=
  s.mem.readSize .q (probeSpace s + spaceFlightOffset) ≠ 0#64 ∧
    (s.regs.rbp ≠ 2#64 ∨ handshakeBit (s.mem.readSize .q (s.regs.rbx + flagsOffset)) = true)

instance (s : Cpu) : Decidable (probeEligible s) := by unfold probeEligible; infer_instance

def probeValue (s : Cpu) : Val :=
  deadline (s.mem.readSize .q (probeSpace s + spaceSentOffset))
    ((Quic.PTOPeriodUncapped.result (periodWords s false)).2.getD unset).toNat

def probeIterationMemory (base : Val) (s : Cpu) : Mem :=
  let looked := lookupMemory base true s
  if probeEligible s then periodResultMemory base false {s with mem := looked} else looked

structure ProbeIterationEntry (base : Val) (s : Cpu) (r w x : Val → Prop) : Prop where
  lookup : LookupEntry base true s
  pto : PeriodEntry base false {s with rip := periodAt base false 0} r w x
  flightFrame : apart (probeSpace s + spaceFlightOffset) 8 (periodFrame s) 24
  sentFrame : apart (probeSpace s + spaceSentOffset) 8 (periodFrame s) 24
  flagsFrame : apart (s.regs.rbx + flagsOffset) 8 (periodFrame s) 24
  tryPto : canonical (base + 225) = true
  skipPto : canonical (base + 295) = true
  again : canonical (base + 166) = true
  statusTarget : canonical (statusAt base false 12) = true
  ready : canonical (statusAt base false 19) = true
  addTarget : canonical (clampAt base false 8) = true
  doneTarget : canonical (clampAt base false 15) = true

def ProbeIterationExpected : Prop :=
  ∀ base s r w x, ProbeIterationEntry base s r w x →
    ∃ trace t, AllFetched base s trace t ∧ trace.length ≤ 72 ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 166 else 308) ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp + 1 ∧
      t.regs.r12 = (if probeEligible s then earlier (probeValue s) s.regs.r12 else s.regs.r12) ∧
      t.mem = probeIterationMemory base s ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

end Quic.SetLossTimer.RFC9002.X86_64
