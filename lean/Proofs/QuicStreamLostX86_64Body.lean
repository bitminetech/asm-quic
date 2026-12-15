import Proofs.QuicStreamLostX86_64Return
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

open Quic.CrxTouches.Registered (Obs)


def middle (k : Public) (es : List Obs) :=
  resetEvents k ++
    (if k.reset then [] else retryEvents k ++ clipEvents k ++
      (if k.needed then invokeEvents k ++ es.map Event.add else []))

structure Reached (c : Call os) (s : Cpu) (es : List Obs) : Prop where
  pc : At c c.d.output 112 s
  zero : s.regs.rax = 0
  nested : Nested (RangesAdd.X86_64.registered os) c.d.key es
  bound : es.length ≤ 256

def Body (os : OS)  := ∀ (c : Call os) s, At c c.d.m 14 s →
    s.regs.rdi = c.d.b.state → s.regs.rsi = c.d.b.request →
    ∃ t es, Reached c t es ∧ Route c s (middle c.d.key es) t

theorem traceBound (k : Public) (es : List Obs) (h : es.length ≤ 256) :
    (trace k es).length ≤ 312 := by
  simp only [trace,pushedEvents,resetEvents,retryEvents,finEvents,ackEvents,markEvents,
    clipEvents,invokeEvents,exitEvents,List.length_append,List.length_cons,List.length_nil,
    List.length_map]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,List.length_map] <;> omega

theorem bodyTotal (body : Body os) : Total (model os) := by
  intro c
  change Call os at c
  obtain ⟨s,ready,slot,arg,entered⟩ := prologue c
  obtain ⟨u,es,done,run⟩ := body c s ready slot arg
  obtain ⟨t,⟨abi,frame,zero,view⟩,returned⟩ := exitBlock (status := 0) done.pc done.zero
  have path : Route c c.s (trace c.d.key es) t := by
    have r := (entered.append run).append returned
    unfold middle at r
    unfold trace
    simp only [List.append_assoc] at r ⊢
    exact r
  have output := c.d.realizes view.bytes
  exact ⟨t,_,⟨path.first,abi.2.1⟩,path,⟨es,done.nested,rfl⟩,traceBound _ _ done.bound,
    abi,frame,⟨congrArg some zero,view.bytes,output.1,output.2.1⟩⟩

end Quic.StreamLoss.X86_64
