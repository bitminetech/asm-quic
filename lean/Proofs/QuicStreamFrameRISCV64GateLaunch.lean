import Proofs.QuicStreamFrameGateInput
import Proofs.QuicStreamFrameRISCV64Invoke

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

structure LiveGate (a : Invocation) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (a.b.child .admission)
  frame : CallFrame a t
  returning : t.regs.get? .x1 = some (resume a.b .gate)
  bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a t)
    ((224,1)::saved a.initial)
  sp : HasWord t 2 (childSP .linuxRV a.b)
  arena : HasWord t 25 (a.b.arena)
  stream : HasWord t 18 (a.b.stream)
  request : HasWord t 20 (a.b.request)
  packet : HasWord t 21 (a.b.packet)
  output : HasWord t 19 (a.b.output)
  report : HasWord t 23 (a.b.report)
  connection : HasWord t 9 (a.b.connection)
  space : HasWord t 24 (a.b.request + 40)
  arg0 : HasWord t 10 (a.b.connection)
  arg1 : HasWord t 11 (a.b.packet + 40)
  arg2 : HasWord t 12 (a.b.request + 40)
  arg3 : HasWord t 13 (localPtr .linuxRV a.b 112)
  arg4 : HasWord t 14 (localPtr .linuxRV a.b 120)

theorem enterGate (e : Loaded l a) (h : BeforeGate l a s)
    (dest : (a.b.child .admission).toNat % 4 = 0) :
    ∃ t, Path engine .linuxRV a.b [callEvent a.b .gate] s t ∧ LiveGate a t := by
  obtain ⟨path,pc,f,ret⟩ := invokePath .gate e h.pc dest
  refine ⟨_,path,pc,f,ret,h.bank,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have sp : HasWord s 2 (childSP .linuxRV a.b) := by
      rw [childSP,show (Quic.Put24.Contract.Profile.linuxRV).stack = 0 from rfl]
      simpa using h.sp
    exact sp.callKeep (by decide)
  · exact h.arena.callKeep (by decide)
  · exact h.stream.callKeep (by decide)
  · exact h.request.callKeep (by decide)
  · exact h.packet.callKeep (by decide)
  · exact h.output.callKeep (by decide)
  · exact h.report.callKeep (by decide)
  · exact h.connection.callKeep (by decide)
  · exact h.space.callKeep (by decide)
  · exact h.arg0.callKeep (by decide)
  · exact h.arg1.callKeep (by decide)
  · exact h.arg2.callKeep (by decide)
  · exact h.arg3.callKeep (by decide)
  · exact h.arg4.callKeep (by decide)

def entering (a : Invocation) : List Event :=
  observe a.b.entry 0 a.initial :: (gatePrefix a.b ++ [callEvent a.b .gate])

theorem launchGate (e : Loaded l a) (c : Children RAMMachine)
    (dest : (a.b.child .admission).toNat % 4 = 0) :
    ∃ t, Route engine .linuxRV a.b c ((entering a).map Observation.step) a.initial t ∧
      LiveGate a t := by
  obtain ⟨u,head,h⟩ := gateSetup e c
  obtain ⟨t,call,live⟩ := enterGate e h dest
  refine ⟨t,?_,live⟩
  rw [entering,List.map_cons,List.map_append]
  exact .append head (.block call (callScope e .gate))

end Quic.StreamFrame.RISCV64
