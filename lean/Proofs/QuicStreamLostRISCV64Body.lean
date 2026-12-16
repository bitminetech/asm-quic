import Proofs.QuicStreamLostRISCV64Return
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Quic.CrxTouches.Registered (Obs)


def middle (k : Public) (es : List Obs) :=
  resetEvents k ++
    (if k.reset then [] else retryEvents k ++ clipEvents k ++
      (if k.needed then invokeEvents k ++ es.map Event.add else []))

structure Reached (c : Call) (s : RAMMachine) (es : List Obs) : Prop where
  pc : At c c.g.d.output 104 s
  zero : s.regs.get? .x10 = some 0
  nested : Nested RangesAdd.RISCV64.registered c.g.d.key es
  bound : es.length ≤ 256

def Body := ∀ (c : Call) s, At c c.g.d.m 28 s →
    s.regs.get? .x10 = some c.g.d.b.state → s.regs.get? .x11 = some c.g.d.b.request →
    ∃ t es, Reached c t es ∧ Tracked c s (middle c.g.d.key es) t

theorem traceBound (k : Public) (es : List Obs) (h : es.length ≤ 256) :
    (trace k es).length ≤ 312 := by
  simp only [trace,pushedEvents,resetEvents,retryEvents,finEvents,ackEvents,markEvents,
    clipEvents,invokeEvents,exitEvents,List.length_append,List.length_cons,List.length_nil,
    List.length_map]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,List.length_map] <;> omega

theorem bodyTracked (body : Body) (c : Call) :
    ∃ (t : RAMMachine) (es : List Event), HeapFree.RISCV64.PresentAfter c.g.s t ∧ Witness model c t es := by
  obtain ⟨s,ready,slot,arg,entered⟩ := prologue c
  obtain ⟨u,es,done,run⟩ := body c s ready slot arg
  obtain ⟨t,⟨abi,frame,zero,view⟩,returned⟩ := exitBlock (status := 0) done.pc done.zero
  have path : Tracked c c.g.s (trace c.g.d.key es) t := by
    have r := (entered.append run).append returned
    unfold middle at r
    unfold trace
    simp only [List.append_assoc] at r ⊢
    exact r
  have output := c.g.d.realizes view.bytes
  exact ⟨t,_,path.present,⟨path.route.first,abi.1⟩,path.route,⟨es,done.nested,rfl⟩,traceBound _ _ done.bound,
    abi,frame,⟨zero,view.bytes,output.1,output.2.1⟩⟩

theorem bodyTotal (body : Body) : Total model := by
  intro c
  obtain ⟨t,es,_,checked⟩ := bodyTracked body c
  exact ⟨t,es,checked⟩

end Quic.StreamLoss.RVBody
