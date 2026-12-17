import Proofs.QuicOnOpenStreamRISCV64IDGrant
import Proofs.QuicOnOpenStreamIDResult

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

variable {m : Bytes} {i : Nat}

def idsTrace (b : Buffers) (x : Input) (i : Nat) :=
  Quic.AssignIDs.RISCV64.canonicalTrace (assignKey .linuxRV b x i)

structure IDExit (a : Invocation) (s t : RAMMachine) : Prop where
  frame : Framed a t
  data : IDResult a.b a.x (bytes a t)
  savedBytes : AfterCall .linuxRV a.b (bytes a s) (bytes a t)
  pc : t.regs.get? .PC = some (address (buffers a).entry 90)
  value : HasWord t 10 0
  keep : ControlsAgree s t

theorem ids_replay (e : Loaded load a) (k : AssignReady a m s) (h : Installed a.b a.x m i) :
    ∃ t, Route engine .linuxRV a.b (children a) [.assign (idsTrace a.b a.x i)] s t ∧
      (idsTrace a.b a.x i).length ≤ AssignIDs.workBound a.x.streams ∧ IDExit a s t := by
  have loaded := ids_loaded e k h
  have key := ids_key e k i
  let d := idsGuest a s i
  let es := Quic.AssignIDs.RISCV64.canonicalTrace (Quic.AssignIDs.RISCV64.key a.calls.assign d)
  obtain ⟨t,run,resident,stop,status,memory⟩ := Quic.AssignIDs.RISCV64.replay loaded
  let z := {d with machine := t}
  have eq : idsTrace a.b a.x i = es := by unfold idsTrace;rw [← key]
  have stopped : AssignIDs.returnPC a.calls.assign = a.b.entry + 90 := by
    have ret := resume e.link e.located e.incoming.1 .assign
    exact ret

  have through : throughIDs a s t es :=
    ⟨run,stop,fun _ he => AssignIDs.RISCV64.canonicalOutside loaded he⟩
  have actual : AssignIDs.RISCV64.registered.run a.calls.assign d es z :=
    ⟨⟨t,rfl,run,stop⟩,through.2.2⟩
  have checked := (coverage_checked).2.2.1
  have disp : AssignIDs.Disp (Quic.AssignIDs.RISCV64.registered) (Quic.AssignIDs.RISCV64.key a.calls.assign d) d z :=
    checked.commitPropagation a.calls.assign d es z loaded actual
  have bound : es.length ≤ AssignIDs.workBound (Quic.AssignIDs.RISCV64.key a.calls.assign d).links.length :=
    checked.terminationAndBounds.2 a.calls.assign d es z loaded actual
  rw [eq]
  refine ⟨t,assignment_route k.pc ⟨d,rfl,rfl,loaded,through⟩,?_,?_⟩
  · apply Nat.le_trans bound
    unfold d
    rw [key]
    exact h.work e.geometry e.input.extent
  have data := h.actual e.geometry e.input.extent e.input.capacity k.held.view
  have same (v : Address) (away : Excluded .linuxRV a.b a.x i v) :
      mappedRead a.physical t v = mappedRead a.physical s v :=
    disp.2.2.2 v away
  have unchanged (v : Address) (away : Excluded .linuxRV a.b a.x i v) :
      bytes a t v.toNat = bytes a s v.toNat := by
    rw [byte_address,byte_address,same v away]
  have safe : AfterCall .linuxRV a.b (bytes a s) (bytes a t) :=
    fun v hv => unchanged v (h.excluded e.geometry e.input.extent hv.1)
  have result : IDResult a.b a.x (bytes a t) :=
    data.finish e.geometry e.input.extent e.input.capacity
      (read := fun v => mappedBytes (mapping a t) v 8)
      (fun v fit => mappedWord (a := a) (s := t) fit rfl) disp.2.1.1 disp.2.1.2 unchanged
  rw [stopped] at stop
  refine ⟨?_,result,safe,stop,status,resident.1⟩
  exact ⟨k.held.frame.1.trans resident,fun v hv =>
    (safe v (e.geometry.outsideCreate hv)).trans (k.held.frame.2 v hv)⟩

end Quic.OnOpenStream.RISCV64
