import Proofs.QuicOnOpenStreamRISCV64ActionGrant
import Proofs.QuicOnOpenStreamAppended

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def actionTrace (b : Buffers) (x : Input) :=
  Quic.Action.RISCV64.traceAt (actionKey .linuxRV b x)

structure ActionExit (a : Invocation) (s t : RAMMachine) : Prop where
  frame : Framed a t
  data : Appended .linuxRV a.b a.x (bytes a t)
  savedBytes : ActionFrame .linuxRV a.b (bytes a s) (bytes a t)
  pc : t.regs.get? .PC = some (address (buffers a).entry 112)
  value : HasWord t 10 ((Action.status a.x.notification))
  keep : ControlsAgree s t

theorem action_replay (e : Loaded load a) (k : ActionReady a s) :
    ∃ t, Route engine .linuxRV a.b (children a) [.action (actionTrace a.b a.x)] s t ∧
      (actionTrace a.b a.x).length ≤ 31 ∧ ActionExit a s t := by
  have loaded := action_entry e k
  have key := action_key e k
  have agree := k.held.view.transfer e.geometry e.input
  have data := action_values e k
  have kind : Quic.Action.RISCV64.kind (actionInput a s) = 6 := by
    have arg : s.regs.get? .x11 = some (a.b.appendArg .linuxRV) := k.request
    have eq : reg s .x11 = a.b.appendArg .linuxRV := by simp [reg,arg]
    change mappedBytes (mapping a s) (reg s .x11) 8 = _
    rw [eq];exact data.kind
  obtain ⟨t,run,status,done,stop,resident,_⟩ := Quic.Action.RISCV64.reachedWithFrame loaded
  rw [key] at run status done
  rw [kind] at status done
  rw [commit_eq agree] at status
  have actual : throughAction a s t (actionTrace a.b a.x) := by
    exact run
  rw [actionPC e] at stop
  obtain ⟨safe,out⟩ := append_result (n := bytes a t) (prior := (mappedRead a.physical s)) (final := (mappedRead a.physical t))
    e.geometry agree (byte_address a s) (byte_address a t) done
  refine ⟨t,action_route k.pc ⟨loaded,actual⟩,?_,?_,out,safe,stop,status,
    resident.1⟩
  · have bound := Quic.Action.RISCV64.traceBound loaded.geometry
    rw [key] at bound
    refine Nat.le_trans bound ?_
    split
    · change 19 + 4 * (40 / 8 - 2) ≤ 31; decide
    · decide
  · exact ⟨notice_frame k resident,fun v hv =>
      (safe v hv.2.1 (fun hit => hv.2.2 (submem e.geometry.output.1 hit))).trans
        (k.held.frame.2 v hv)⟩

end Quic.OnOpenStream.RISCV64
