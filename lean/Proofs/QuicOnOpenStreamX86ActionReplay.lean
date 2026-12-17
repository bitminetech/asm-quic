import Proofs.QuicOnOpenStreamX86ActionGrant
import Proofs.QuicOnOpenStreamAppended

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def actionTrace (b : Buffers) (x : Input) (os : OS) :=
  Quic.Action.X86_64.traceAt (actionKey os.profile b x)

structure ActionExit (a : Invocation os) (s t : Cpu) : Prop where
  frame : Framed a t
  data : Appended os.profile a.b a.x (bytes t.mem)
  savedBytes : ActionFrame os.profile a.b (bytes s.mem) (bytes t.mem)
  pc : t.rip = (buffers a).entry + BitVec.ofNat 64 146
  value : t.regs.rax = (Action.status a.x.notification)
  live : t.ms = none
  stack : t.regs.rsp = s.regs.rsp + 8
  keep : Action.X86_64.preserved s t

theorem action_replay (e : Loaded load a) (k : ActionReady a s) :
    ∃ t, Route engine os.profile a.b (children a) [.action (actionTrace a.b a.x os)] s t ∧
      (actionTrace a.b a.x os).length ≤ 31 ∧ ActionExit a s t := by
  have loaded := action_entry e k
  have key := action_key e k
  have agree := k.held.view.transfer e.geometry e.input
  have data := action_values e k
  have kind : Quic.Action.X86_64.kind (actionInput a s).cpu = 6 := by
    change s.mem.readSize .q s.regs.rsi = _
    rw [k.request];exact data.kind
  obtain ⟨t,run,status,done,abi,_⟩ := Quic.Action.X86_64.reached loaded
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
  obtain ⟨safe,out⟩ := append_result (n := bytes t.mem) (prior := s.mem.read) (final := t.mem.read)
    e.geometry agree (StreamAdvance.X86_64.bytes_address s.mem) (StreamAdvance.X86_64.bytes_address t.mem) done
  refine ⟨t,action_route (congrArg some k.pc) ⟨loaded,actual⟩,?_,?_,out,safe,stop,status,
    abi.2.1,abi.2.2.1,abi.2.2.2⟩
  · have bound := Quic.Action.X86_64.traceBound (actionOS os) loaded.geometry
    rw [key] at bound
    refine Nat.le_trans bound ?_
    split
    · change 19 + 4 * (40 / 8 - 2) ≤ 31; decide
    · decide
  · apply k.held.frame.extend
    intro v hv
    exact done.2.2 v (fun list => hv (.inr (.inl list)))
      (fun output => hv (.inr (.inr (submem e.geometry.output.1 output))))

end Quic.OnOpenStream.X86_64
