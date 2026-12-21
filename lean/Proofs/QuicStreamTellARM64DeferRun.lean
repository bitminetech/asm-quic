import Proofs.QuicStreamTellUnchanged
import Proofs.QuicStreamTellARM64Deferred

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

open Arm64
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def deferredEvents (p : Profile) (b : Buffers) : List Event :=
  ((firstEvent b :: initLog p b) ++
    (prepareLog p b ++ deferredLog b)) ++ (publishLog p b ++ restoreLog p b)

structure DeferredResult (a : Invocation os) (c : Children Arm64.State) (t : Arm64.State) : Prop where
  path : Route engine os.profile a.b c ((deferredEvents os.profile a.b).map Observation.step) a.initial t
  first : First engine os.profile a.b c a.initial t
  unique : ∀ u, First engine os.profile a.b c a.initial u → t = u
  returned : restores a t
  status : reg t 0 = 0
  memory : Unchanged os.profile a.b (bytes a.initial.mem) (bytes t.mem)
  referenceEq : reference (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) =
    readState a.b (bytes a.initial.mem) a.queue

private theorem costMap {α : Type} (charge : α → Nat) (es : List Event) :
    cost charge (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [cost] at *; omega

theorem deferredCost (c : Children Arm64.State) (charge : c.Log → Nat) (b : Buffers) :
    cost charge ((deferredEvents os.profile b).map Observation.step) = 38 := by
  rw [costMap]
  rfl

theorem runDeferred (e : Loaded l a) (c : Children Arm64.State)
    (h : Deferred a.b (bytes a.initial.mem) a.queue) : ∃ t, DeferredResult a c t := by
  obtain ⟨s,u,beg,body,bank,ready⟩ := deferGate e c h
  obtain ⟨t,finish,regs,status,out⟩ := throughReturn e ready c
  have trace : Route engine os.profile a.b c ((deferredEvents os.profile a.b).map Observation.step) a.initial t := by
    rw [deferredEvents,List.map_append,List.map_append,List.map_cons]
    have mid := Route.block (c := c) body ((prepareScope e).append (deferredScope e))
    exact (beg.append mid).append finish
  have stop : engine.pc t = some a.b.ret := congrArg some regs.1
  obtain ⟨first,uniq⟩ := trace.complete e.geometry.separate deterministic stop
  exact ⟨t,trace,first,uniq,regs,status,bank.zero out,h.unchanged⟩

theorem pairDeferred {other : Invocation os} {l' : Load os.profile} (c : Children Arm64.State)
    (left : Loaded l a) (right : Loaded l' other) (same : a.b = other.b)
    (one : Deferred a.b (bytes a.initial.mem) a.queue)
    (two : Deferred other.b (bytes other.initial.mem) other.queue) :
    ∃ t u, DeferredResult a c t ∧ DeferredResult other c u ∧
      Route engine os.profile other.b c ((deferredEvents os.profile a.b).map Observation.step) other.initial u := by
  obtain ⟨t,ht⟩ := runDeferred left c one
  obtain ⟨u,hu⟩ := runDeferred right c two
  exact ⟨t,u,ht,hu,by rw [same];exact hu.path⟩

end Quic.StreamTell.ARM64
