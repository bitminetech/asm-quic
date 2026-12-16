import Proofs.QuicRefLostARM64Earlier
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




def rewindTrace (p : Buffers) (v : Address) : List Event :=
  [⟨p.entry+112,4,[(.write,v+384,8)]⟩]

theorem rewind_store (e : Loaded l a) (h : Compared a s) :
    let p := buffers a
    ∃ t, Steps p.entry (rewindTrace p (spacePtr a)) s t ∧ Control a t ∧
      AtSite a t 116 ∧ View p (arena a t) (StreamLost.writeWord (arena a a.initial)
        ((req a).spaceBase+384) (rewind a)) := by
  let p := buffers a
  have f := sent_field a
  let t := scalar s 28
  have grant : Grant s 28 := by
    change s.mem.canWrite (reg s 0+384) 8 = true
    rw [h.ptr,h.stack.writeable]
    exact e.writable _ _ (.inl (f.area e.geometry))
  have step := scalarStep (s := s) ⟨28,by decide⟩ (h.image e) h.running h.pc grant (.stop t)
  have mem : t.mem = s.mem.write64 (spacePtr a+384) (rewind a) := by
    change s.mem.write64 (reg s 0+384) (reg s 10) = _
    rw [h.ptr,h.data]
  have done := h.toControl.store (t := t) e (h.view e) f _ mem h.running h.sp h.fixed
  refine ⟨t,by simpa only [observe,rewindTrace,h.ptr] using step,done.1,?_,done.2⟩
  change s.pc + 4 = p.entry + 116
  have pc : s.pc = p.entry + 112 := h.pc
  rw [pc,BitVec.add_assoc];rfl

def afterCompare (a : Invocation os) :=
  let p := buffers a
  rewindTrace p (spacePtr a) ++ cryptoExit p

theorem finish_compare (e : Loaded l a) (h : Compared a s) :
    ∃ t, Steps (buffers a).entry (afterCompare a) s t ∧ Returned a t ∧
      View (buffers a) (arena a t) (StreamLost.writeWord (arena a a.initial)
        ((req a).spaceBase+384) (rewind a)) := by
  obtain ⟨u,step,c,pc,eff⟩ := rewind_store e h
  obtain ⟨t,tail,ret,mem⟩ := exit_crypto e c pc
  refine ⟨t,step.append tail,ret,?_⟩
  unfold arena
  rw [mem]
  exact eff

end Quic.RefLost.ARM64
