import Proofs.QuicLookupX86_64First
import Proofs.QuicLookupChild

namespace Quic.Lookup.X86_64
open X86
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Entered)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {os : OS} {k : TableKind} {c : Call os k} {s t : Cpu}

structure Admitted (c : Call os k) (s : Cpu) : Prop where
  ready : Slot.X86_64.Ready os c.d.ch k s
  ptr : Slot.X86_64.ptrs s = c.d.b.ptrs os.profile k
  agrees : Agrees c.d.v (Slot.X86_64.values s)

structure Ran (c : Call os k) (s t : Cpu) (es : List Obs) : Prop where
  path : Route c s es t
  nested : Nested (Slot.X86_64.registered os) c.d es
  small : es.length ≤ 16
  effects : Slot.X86_64.ReturnEffects s t
  bytes : Slot.X86_64.ByteEffects s t
  kept : HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient s

theorem invoke (h : Admitted c s) : ∃ t es, Ran c s t es := by
  have entry : Entered (Slot.X86_64.registered os) c.d.ch k c.d.b.size s :=
    enter (d := c.d) (Slot.X86_64.registered os) (s := s) h.ready h.ptr h.agrees
  have checked := Slot.X86_64.equal os
  have term : Slot.Registered.Terminates (Slot.X86_64.registered os) := checked.terminationAndBounds
  obtain ⟨es,t,r⟩ := term.1 _ _ _ _ entry
  obtain ⟨size,fit⟩ := childBounds (d := c.d) (Slot.X86_64.registered os) checked entry r
  have ret : Slot.Registered.PureReturn (Slot.X86_64.registered os) := checked.callingConvention.2.1
  obtain ⟨post,bytes⟩ := ret _ _ _ _ _ _ entry r
  have run : Route c s es t := .slot entry h.ptr h.agrees r fit
  refine ⟨t,es,run,⟨s,t,entry,h.ptr,h.agrees,r⟩,?_,post,bytes,?_⟩
  · cases os <;> exact size
  · obtain ⟨u,fetched,keep,_⟩ :=
      Slot.X86_64.runPreserving c.d.ch.actualEntry s h.ready.entry

    have r' : Slot.X86_64.Complete c.d.ch.actualEntry s es t := r
    have len : (Slot.X86_64.expectedTrace c.d.ch.actualEntry s).length = es.length :=
      (List.length_map _).trans r'.1.symm
    have same := (Slot.X86_64.fetched_unique fetched r'.2 len).1
    rw [← same]
    exact keep
end Quic.Lookup.X86_64
