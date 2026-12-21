import Proofs.QuicStreamTellUnchanged
import Proofs.QuicStreamTellRISCV64Deferred

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def deferredEvents (b : Buffers) : List Event :=
  ((⟨b.entry,fetchWidth b.entry 0,[]⟩ :: initLog b) ++
    (prepareLog b ++ deferredLog b)) ++ (publishLog b ++ restoreLog b)

structure DeferredResult (a : Invocation) (c : Children RAMMachine) (t : RAMMachine) : Prop where
  path : Route engine .linuxRV a.b c ((deferredEvents a.b).map Observation.step) a.initial t
  first : First engine .linuxRV a.b c a.initial t
  unique : ∀ u, First engine .linuxRV a.b c a.initial u → t = u
  returned : restores a t
  status : HasWord t 10 0
  memory : Unchanged .linuxRV a.b (bytes a a.initial) (bytes a t)
  referenceEq : reference (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) =
    readState a.b (bytes a a.initial) a.queue

private theorem costMap {α : Type} (charge : α → Nat) (es : List Event) :
    cost charge (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [cost] at *; omega

theorem deferredCost (c : Children RAMMachine) (charge : c.Log → Nat) (b : Buffers) :
    cost charge ((deferredEvents b).map Observation.step) = 53 := by
  rw [costMap]
  rfl

theorem runDeferred (e : Loaded l a) (c : Children RAMMachine)
    (h : Deferred a.b (bytes a a.initial) a.queue) : ∃ t, DeferredResult a c t := by
  obtain ⟨s,u,beg,body,bank,ready⟩ := deferGate e c h
  obtain ⟨t,finish,regs,status,out⟩ := throughReturn e ready c
  have trace : Route engine .linuxRV a.b c ((deferredEvents a.b).map Observation.step) a.initial t := by
    rw [deferredEvents,List.map_append,List.map_append,List.map_cons]
    have mid := Route.block (c := c) body ((prepareScope e).append (deferredScope e))
    exact (beg.append mid).append finish
  have stop : engine.pc t = some a.b.ret := regs.1
  obtain ⟨first,uniq⟩ := trace.complete e.geometry.separate deterministic stop
  exact ⟨t,trace,first,uniq,regs,status,bank.zero out,h.unchanged⟩

theorem pairDeferred {other : Invocation} {l' : Load .linuxRV} (c : Children RAMMachine)
    (left : Loaded l a) (right : Loaded l' other) (same : a.b = other.b)
    (one : Deferred a.b (bytes a a.initial) a.queue)
    (two : Deferred other.b (bytes other other.initial) other.queue) :
    ∃ t u, DeferredResult a c t ∧ DeferredResult other c u ∧
      Route engine .linuxRV other.b c ((deferredEvents a.b).map Observation.step) other.initial u := by
  obtain ⟨t,ht⟩ := runDeferred left c one
  obtain ⟨u,hu⟩ := runDeferred right c two
  exact ⟨t,u,ht,hu,by rw [same];exact hu.path⟩

end Quic.StreamTell.RISCV64
