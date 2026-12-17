import Proofs.QuicOnOpenStreamARM64ActionGrant
import Proofs.QuicOnOpenStreamAppended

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

theorem store_policy {m n : Memory} (h : Action.ARM64.WordStores m n) :
    (∀ q, n.perm q = m.perm q) ∧
    ∀ q w, m.canRead q w = true → n.canRead q w = true := by
  induction h with
  | refl => exact ⟨fun _ => rfl,fun _ _ eq => eq⟩
  | write m v w =>
    exact ⟨Action.ARM64.perm64 m v w,fun q n => HeapAlloc.ARM64.readable_write64 m v q w n⟩
  | trans _ _ h k =>
    exact ⟨fun q => (k.1 q).trans (h.1 q),fun q w eq => k.2 q w (h.2 q w eq)⟩

def actionTrace (b : Buffers) (x : Input) (os : OS) :=
  Quic.Action.ARM64.traceAt (actionKey os.profile b x)

structure ActionExit (a : Invocation os) (s t : State) : Prop where
  frame : Framed a t
  data : Appended os.profile a.b a.x (bytes t.mem)
  savedBytes : ActionFrame os.profile a.b (bytes s.mem) (bytes t.mem)
  pc : t.pc = (buffers a).entry + BitVec.ofNat 64 148
  value : reg t 0 = (Action.status a.x.notification)
  live : t.status = .Running
  keep : Action.ARM64.preserved s t

theorem action_replay (e : Loaded load a) (k : ActionReady a s) :
    ∃ t, Route engine os.profile a.b (children a) [.action (actionTrace a.b a.x os)] s t ∧
      (actionTrace a.b a.x os).length ≤ 31 ∧ ActionExit a s t := by
  have loaded := action_entry e k
  have key := action_key e k
  have agree := k.held.view.transfer e.geometry e.input
  have data := action_values e k
  have kind : Quic.Action.ARM64.currentKind (actionInput a s) = 6 := by
    change s.mem.read64 (reg s 1) = _
    rw [k.request];exact data.kind
  obtain ⟨t,run,status,done,abi,stores⟩ := Quic.Action.ARM64.reachedWithStores loaded
  rw [key] at run status done
  rw [kind] at status done
  rw [commit_eq agree] at status
  have actual : throughAction a s t (actionTrace a.b a.x os) := by
    have base : (actionLoad os a.calls.action).actualEntry = a.calls.action.actualEntry := by cases os <;> rfl
    have ret : Action.Registered.continuation (actionLoad os a.calls.action) = continuation a.calls.action := by cases os <;> rfl
    rw [base,ret] at run
    exact run
  have stop := abi.1
  rw [actionPC e] at stop
  obtain ⟨safe,out⟩ := append_result (n := bytes t.mem) (prior := s.mem.read8) (final := t.mem.read8)
    e.geometry agree (StreamAdvance.ARM64.bytes_address s.mem) (StreamAdvance.ARM64.bytes_address t.mem) done
  refine ⟨t,action_route (congrArg some k.pc) ⟨loaded,actual⟩,?_,?_,out,safe,stop,status,
    abi.2.1,abi.2.2⟩
  · have bound := Quic.Action.ARM64.traceBound (actionOS os) loaded.geometry
    rw [key] at bound
    refine Nat.le_trans bound ?_
    split
    · change 19 + 4 * (40 / 8 - 2) ≤ 31; decide
    · decide
  · apply k.held.frame.extend
    have policy := store_policy stores
    refine ⟨?_,policy.1,policy.2⟩
    intro v hv
    exact done.2.2 v (fun list => hv (.inr (.inl list)))
      (fun output => hv (.inr (.inr (submem e.geometry.output.1 output))))

end Quic.OnOpenStream.ARM64
