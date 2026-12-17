import Proofs.QuicOnOpenStreamARM64IDMemory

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

open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {m : Bytes} {i : Nat}

theorem ids_loaded (e : Loaded load a) (k : AssignReady a m s) (h : Installed a.b a.x m i) :
    Quic.AssignIDs.ARM64.Loaded (assignOS os) (assignLoad os a.calls.assign) (idsGuest a s i) := by
  have f := k.held.frame
  have g := e.geometry
  have key := ids_key e k i
  have wf := h.validIDs g e.input.extent
  have identity := e.link.identities.2.2.2.1
  have geo := g.assignGeo e.input.extent i
  have ret : AssignIDs.returnPC (assignLoad os a.calls.assign) = a.b.entry + 116 := by
    have eq := resume e.link e.located e.incoming.1 .assign
    cases os <;> exact eq
  have base : (assignLoad os a.calls.assign).actualEntry = a.b.assign := by
    cases os <;> exact e.located.assign.symm
  have read := fun {q} (hit : q ∈ AssignIDs.readAddresses (assignKey os.profile a.b a.x i)) =>
    h.readIDs g e.input.extent e.link e.located e.incoming.1 hit
  have write := fun {q} (hit : q ∈ AssignIDs.writeAddresses (assignKey os.profile a.b a.x i)) =>
    h.writeIDs g e.input.extent e.link e.located e.incoming.1 hit
  have image := Framed.text e f
  refine ⟨?_,?_,⟨by simp [idsGuest],by simp [idsGuest]⟩,wf,ids_layout e k h,
    k.state,k.request,?_,k.held.live,?_,?_,?_,?_,?_,?_,?_⟩
  · cases os <;> exact identity
  · rw [key];cases os <;> exact geo
  · rw [base]; exact k.pc
  · rw [base]; exact image.assign
  · rw [key]
    intro v hit
    rcases read hit with ram|stack
    · exact f.read e _ _ (.inr (.inl ram))
    · exact f.read e _ _ (.inr (.inr (.inr stack)))
  · rw [key]
    exact fun v hit => f.write e _ _ (.inl (write hit))
  · change s.sp.toNat % 16 = 0
    rw [k.held.sp,frame_eq _ os]
    exact g.fp_aligned
  · rw [ret];exact k.link
  · rw [ret];exact ((Framed.text e f).wrapper ⟨29,by decide⟩).2.1
  · rw [ret];exact ((Framed.text e f).wrapper ⟨29,by decide⟩).1

end Quic.OnOpenStream.ARM64
