import Proofs.QuicOnOpenStreamARM64IDGrant
import Proofs.QuicOnOpenStreamIDResult

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem assign_readable (b : AssignIDs.Layout) (server : Bool) (slots : List Nat)
    (opened : Nat) (m : Memory) (v : Address) (n : Nat) (r : m.canRead v n = true) :
    (AssignIDs.ARM64.assignSlots b server slots opened m).canRead v n = true := by
  induction slots generalizing m opened with
  | nil => exact r
  | cons j js ih =>
    rw [AssignIDs.ARM64.assignSlots]
    apply ih
    exact HeapAlloc.ARM64.readable_write64 _ _ _ _ _
      (HeapAlloc.ARM64.readable_write64 _ _ _ _ _ r)

variable {m : Bytes} {i : Nat}

def idsTrace (b : Buffers) (x : Input) (i : Nat) (os : OS) :=
  Quic.AssignIDs.ARM64.canonicalTrace (assignKey os.profile b x i)

structure IDExit (a : Invocation os) (s t : State) : Prop where
  frame : Framed a t
  data : IDResult a.b a.x (bytes t.mem)
  savedBytes : AfterCall os.profile a.b (bytes s.mem) (bytes t.mem)
  pc : t.pc = (buffers a).entry + BitVec.ofNat 64 116
  live : t.status = .Running
  value : reg t 0 = 0
  keep : AssignIDs.ARM64.preserved s t

theorem ids_replay (e : Loaded load a) (k : AssignReady a m s) (h : Installed a.b a.x m i) :
    ∃ t, Route engine os.profile a.b (children a) [.assign (idsTrace a.b a.x i os)] s t ∧
      (idsTrace a.b a.x i os).length ≤ AssignIDs.workBound a.x.streams ∧ IDExit a s t := by
  have loaded := ids_loaded e k h
  have key := ids_key e k i
  let d := idsGuest a s i
  let es := Quic.AssignIDs.ARM64.canonicalTrace (Quic.AssignIDs.ARM64.key (os := assignOS os) (assignLoad os a.calls.assign) d)
  obtain ⟨t,run,stop,live,status,keep,memory⟩ := Quic.AssignIDs.ARM64.replay loaded
  let z := {d with machine := t}
  have eq : idsTrace a.b a.x i os = es := by unfold idsTrace;rw [← key]
  have stopped : AssignIDs.returnPC (assignLoad os a.calls.assign) = a.b.entry + 116 := by
    have ret := resume e.link e.located e.incoming.1 .assign
    cases os <;> exact ret
  have through : throughIDs a s t es := by
    have entry : (assignLoad os a.calls.assign).actualEntry = a.calls.assign.actualEntry := by cases os <;> rfl
    have ret : AssignIDs.returnPC (assignLoad os a.calls.assign) = continuation a.calls.assign := by cases os <;> rfl
    change Quic.AssignIDs.ARM64.Executes _ _ es s t at run
    rw [entry,ret] at run
    exact run
  have actual : (Quic.AssignIDs.ARM64.registered (assignOS os)).run (assignLoad os a.calls.assign) d es z := ⟨rfl,rfl,rfl,run⟩
  have checked := (coverage_checked os).2.2.1
  have disp : AssignIDs.Disp (Quic.AssignIDs.ARM64.registered (assignOS os)) (Quic.AssignIDs.ARM64.key (os := assignOS os) (assignLoad os a.calls.assign) d) d z :=
    checked.commitPropagation (assignLoad os a.calls.assign) d es z loaded actual
  have bound : es.length ≤ AssignIDs.workBound (Quic.AssignIDs.ARM64.key (os := assignOS os) (assignLoad os a.calls.assign) d).links.length :=
    checked.terminationAndBounds.2 (assignLoad os a.calls.assign) d es z loaded actual
  rw [eq]
  refine ⟨t,assignment_route (congrArg some k.pc) ⟨d,rfl,loaded,through⟩,?_,?_⟩
  · apply Nat.le_trans bound
    unfold d
    rw [key]
    exact h.work e.geometry e.input.extent
  have data := h.actual e.geometry e.input.extent e.input.capacity k.held.view
  have same (v : Address) (away : Excluded os.profile a.b a.x i v) :
      t.mem.read8 v = s.mem.read8 v :=
    disp.2.2.2 v away
  have unchanged (v : Address) (away : Excluded os.profile a.b a.x i v) :
      bytes t.mem v.toNat = bytes s.mem v.toNat := by
    exact (StreamAdvance.ARM64.bytes_address _ v).trans ((congrArg UInt8.ofBitVec (same v away)).trans (StreamAdvance.ARM64.bytes_address _ v).symm)
  have safe : AfterCall os.profile a.b (bytes s.mem) (bytes t.mem) :=
    fun v hv => unchanged v (h.excluded e.geometry e.input.extent hv.1)
  have result : IDResult a.b a.x (bytes t.mem) :=
    data.finish e.geometry e.input.extent e.input.capacity
      (read := t.mem.read64)
      (fun v fit => read_word _ _ fit) disp.2.1.1 disp.2.1.2 unchanged
  rw [stopped] at stop
  refine ⟨?_,result,safe,stop,live,status,keep⟩
  apply k.held.frame.extend
  refine ⟨?_,disp.2.2.1,?_⟩
  · intro v hv
    exact same v (h.excluded e.geometry e.input.extent (fun ram => hv (.inl ram)))
  · intro v n read
    rw [memory]
    exact assign_readable _ _ _ _ _ _ _ read

end Quic.OnOpenStream.ARM64
