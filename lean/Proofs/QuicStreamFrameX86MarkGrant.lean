import Expected.QuicStreamFrameX86MarkCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86MarkLive

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

theorem markExtent (os : OS) (b : Buffers) :
    markCode os.profile b = ⟨b.child .mark,7⟩ := by cases os <;> rfl

theorem MarkImage.target (z : MarkImage a) : canonical (a.b.child .mark) = true := by
  apply (z.executable _ _).2
  rw [markExtent]
  simp [Region.Contains]

theorem AtMark.text (h : AtMark a fit s) (z : MarkImage a) :
    Elicit.X86_64.memoryImage (a.b.child .mark) s.mem = Elicit.X86_64.byteImage := by
  rw [← z.image]
  apply List.map_congr_left
  intro i hi
  have off : i < 7 := List.mem_range.mp hi
  have hit : (markCode os.profile a.b).Contains (a.b.child .mark + BitVec.ofNat 64 i) :=
    offset_in z.text.valid (by rw [markExtent];exact includes (Nat.le_refl 7)) off
  exact congrArg UInt8.ofBitVec (h.frame _ (z.text.protected hit))

theorem AtMark.granted (h : AtMark a fit s) (e : Loaded l a) (z : MarkImage a) :
    MarkLoaded os (a.calls (markSite os.profile)) s := by
  have g := e.geometry
  have span := markSpan g e.bound
  have next := markNext g e.bound
  have sep := g.flagSpan e.bound
  have link := markLinked e.bound
  have width : markWidth os.profile = 5 := by cases os <;> rfl
  have call : os.profile.callLength = 5 := by cases os <;> rfl
  rw [width,call] at span sep
  rw [width] at next link
  have code := z.text.valid
  have apart := g.flagCode z.text
  rw [markExtent] at code apart
  have flags := subvalid g.record g.flagRange
  have ret := h.link.trans (resume_eq e .elicit)
  change _ = continuation (a.calls (markSite os.profile)) at ret
  rw [continuation,call] at ret
  have top := addStack e
  have core : Elicit.X86_64.EqualEntry s (a.calls (markSite os.profile)).actualEntry
      a.readable a.writable a.executable := by
    rw [markTarget e.located]
    refine ⟨h.live,h.text z,h.pc,?_,?_,?_,h.direction,?_,?_,code,?_,?_,?_,?_,?_,?_⟩
    · rw [h.link,show resume a.b .elicit = continuation (a.calls (markSite os.profile)) from resume_eq e .elicit]
      exact (e.executable _ (submem next (by simp [Region.Contains]))).2
    · rw [h.flags];exact g.flagAlign
    · rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
    · rw [h.flags];exact flags
    · rw [h.sp];exact subvalid g.scratch top
    · rw [h.flags]
      exact fun i hi => (e.readable _ (.inr (.inr (.inr (.inl (offset_in g.record g.flagRange hi)))))).1
    · rw [h.flags]
      exact fun i hi => (e.writable _ (.inl (offset_in g.record g.flagRange hi))).1
    · rw [h.sp]
      exact fun i hi => (e.readable _ (.inr (.inr (.inr (.inr (submem (Geometry.scratchStack _ _)
        (offset_in g.scratch top hi))))))).1
    · exact fun i hi => (z.executable _ (offset_in z.text.valid
        (by rw [markExtent];exact includes (Nat.le_refl 7)) hi)).1
    · rw [h.sp,h.flags]
      exact addrDistinct (subvalid g.scratch top) flags
        (fun v hs hv => g.recordStack v (submem g.flagRange hv) (submem top hs))
    · rw [h.flags]
      exact addrDistinct code flags (fun v hc hf => apart v hf hc)
  rw [← h.flags] at sep
  have exec := fun i hi => (e.executable _ (offset_in g.code span (d := i) hi)).1
  have extent := subvalid g.code span
  cases os <;> exact ⟨⟨a.readable,a.writable,a.executable,core,ret,5,link,extent,exec,sep⟩⟩

end Quic.StreamFrame.X86_64
