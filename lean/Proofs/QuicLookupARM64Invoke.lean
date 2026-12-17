import Proofs.QuicLookupARM64First
import Proofs.QuicLookupChild

namespace Quic.Lookup.ARM64
open Arm64
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Agrees Entered)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {os : OS} {k : TableKind} {c : Call os k} {s t : State}

structure Admitted (c : Call os k) (s : State) : Prop where
  ready : Slot.ARM64.Ready os c.d.ch k s
  ptr : Slot.ARM64.ptrs s = c.d.b.ptrs os.profile k
  agrees : Agrees c.d.v (Slot.ARM64.values s)

structure Ran (c : Call os k) (s t : State) (es : List Obs) : Prop where
  path : Route c s es t
  nested : Nested (Slot.ARM64.registered os) c.d es
  small : es.length ≤ 19
  effects : Slot.ARM64.ReturnEffects s t
  bytes : Slot.ARM64.ByteEffects s t
  vectors : t.vregs = s.vregs
  system : t.tpidrEl0 = s.tpidrEl0 ∧ t.fpsr = s.fpsr

theorem invoke (h : Admitted c s) : ∃ t es, Ran c s t es := by
  have entry : Entered (Slot.ARM64.registered os) c.d.ch k c.d.b.size s :=
    enter (d := c.d) (Slot.ARM64.registered os) (s := s) h.ready h.ptr h.agrees
  have checked := Slot.ARM64.equal os
  have term : Slot.Registered.Terminates (Slot.ARM64.registered os) := checked.terminationAndBounds
  obtain ⟨es,t,r⟩ := term.1 _ _ _ _ entry
  obtain ⟨size,fit⟩ := childBounds (d := c.d) (Slot.ARM64.registered os) checked entry r
  have ret : Slot.Registered.PureReturn (Slot.ARM64.registered os) := checked.callingConvention.2.1
  obtain ⟨post,bytes⟩ := ret _ _ _ _ _ _ entry r
  have run : Route c s es t := .slot entry h.ptr h.agrees r fit
  have keep : t.vregs = s.vregs ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.fpsr = s.fpsr := by
    obtain ⟨xs,u,fetched,eq,vec,tls,fp,_⟩ :=
      Slot.ARM64.runWithSystem c.d.ch.actualEntry s h.ready.entry
    rw [eq] at fetched
    have r' : Slot.ARM64.Complete c.d.ch.actualEntry s es t := r
    have len : (Slot.ARM64.expectedTrace c.d.ch.actualEntry s).length = es.length :=
      (List.length_map _).trans r'.1.symm
    have same := (Slot.ARM64.fetched_unique fetched r'.2 len).1
    rw [← same]
    exact ⟨vec,tls,fp⟩
  refine ⟨t,es,run,⟨s,t,entry,h.ptr,h.agrees,r⟩,?_,post,bytes,keep.1,keep.2⟩
  · cases os <;> exact size

end Quic.Lookup.ARM64
