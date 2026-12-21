import Proofs.QuicStreamTellUnchanged
import Proofs.QuicStreamTellX86Deferred

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def deferredEvents (p : Profile) (b : Buffers) : List Event :=
  ((firstEvent b :: initLog p b) ++
    (prepareLog p b ++ deferredLog b)) ++ (publishLog p b ++ restoreLog p b)

structure DeferredResult (a : Invocation os) (c : Children Cpu) (t : Cpu) : Prop where
  path : Route engine os.profile a.b c ((deferredEvents os.profile a.b).map Observation.step) a.initial t
  first : First engine os.profile a.b c a.initial t
  unique : ∀ u, First engine os.profile a.b c a.initial u → t = u
  returned : restores a t
  status : t.regs.rax = 0
  memory : Unchanged os.profile a.b (bytes a.initial.mem) (bytes t.mem)
  referenceEq : reference (readRequest a.b (bytes a.initial.mem)) (readState a.b (bytes a.initial.mem) a.queue) =
    readState a.b (bytes a.initial.mem) a.queue

private theorem costMap {α : Type} (charge : α → Nat) (es : List Event) :
    cost charge (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [cost] at *; omega

theorem deferredCost (c : Children Cpu) (charge : c.Log → Nat) (b : Buffers) :
    cost charge ((deferredEvents os.profile b).map Observation.step) = 36 := by
  rw [costMap]
  rfl

theorem runDeferred (e : Loaded l a) (c : Children Cpu)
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

theorem pairDeferred {other : Invocation os} {l' : Load os.profile} (c : Children Cpu)
    (left : Loaded l a) (right : Loaded l' other) (same : a.b = other.b)
    (one : Deferred a.b (bytes a.initial.mem) a.queue)
    (two : Deferred other.b (bytes other.initial.mem) other.queue) :
    ∃ t u, DeferredResult a c t ∧ DeferredResult other c u ∧
      Route engine os.profile other.b c ((deferredEvents os.profile a.b).map Observation.step) other.initial u := by
  obtain ⟨t,ht⟩ := runDeferred left c one
  obtain ⟨u,hu⟩ := runDeferred right c two
  exact ⟨t,u,ht,hu,by rw [same];exact hu.path⟩

end Quic.StreamTell.X86_64
