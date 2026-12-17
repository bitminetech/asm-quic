import Proofs.QuicOnOpenStreamX86IDMemory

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

open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {m : Bytes} {i : Nat}

theorem ids_loaded (e : Loaded load a) (k : AssignReady a m s) (h : Installed a.b a.x m i) :
    Quic.AssignIDs.X86_64.Loaded (assignOS os) (assignLoad os a.calls.assign) (idsGuest a s i) := by
  have f := k.held.frame
  have g := e.geometry
  have key := ids_key e k i
  have wf := h.validIDs g e.input.extent
  have identity := e.link.identities.2.2.2.1
  have geo := g.assignGeo e.input.extent i
  have ret : AssignIDs.returnPC (assignLoad os a.calls.assign) = a.b.entry + 106 := by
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
  · change s.regs.rsp.toNat % 16 = 8
    rw [k.sp];cases os <;> exact g.child_aligned
  · rw [ret]
    change s.mem.readSize .q s.regs.rsp = _
    rw [k.sp,k.link]
  · rw [key]
    intro q hit j hj
    rcases List.mem_append.mp hit with r|w
    · rcases read r with ram|stack
      · exact (e.readable _ (.inr (.inl (offset_in g.state ram hj)))).2
      · exact (e.readable _ (.inr (.inr (.inr (offset_in g.stack stack hj))))).2
    · exact (e.writable _ (.inl (offset_in g.state (write w) hj))).2
  · intro j hj
    change canonical (AssignIDs.address s.regs.rsp j) = true
    rw [k.sp]
    exact (e.readable _ (.inr (.inr (.inr (offset_in g.stack (nested_cell e).1.read hj))))).2
  · rw [ret]
    have pos := g.resumeInside .assign
    apply (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],?_⟩).2
    cases os <;> exact pos
  · rw [base]
    intro j hj
    let r : Region := ⟨a.b.assign,AssignIDs.fetchExtent os.profile⟩
    have hit : r ∈ a.b.images os.profile := by simp [Buffers.images,r]
    have size : r.size = Quic.AssignIDs.X86_64.image.length := by cases os <;> rfl
    have word : inside r r.base r.size := ⟨Nat.le_refl _,Nat.le_refl _⟩
    rw [← size] at hj
    exact (e.executable _ ⟨r,hit,offset_in (g.executable hit) word hj⟩).2

end Quic.OnOpenStream.X86_64
