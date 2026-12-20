import Expected.QuicStreamFrameARM64MarkCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64MarkLive

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

theorem markExtent (os : OS) (b : Buffers) :
    markCode os.profile b = ⟨b.child .mark,20⟩ := by cases os <;> rfl

theorem AtMark.text (h : AtMark a fit s) (z : MarkImage a) :
    Elicit.ARM64.HasImage (a.b.child .mark) s.mem := by
  intro i
  obtain ⟨aligned,exec,eq⟩ := z.image i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans exec,
    (Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame _ ?_).trans eq⟩
  intro j hj
  apply z.text.protected
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have len : i.val < 5 := i.isLt
  exact offset_in z.text.valid (by rw [markExtent];exact includes (Nat.le_refl 20))
    (d := 4*i.val+j) (by omega)

theorem AtMark.granted (h : AtMark a fit s) (e : Loaded l a) (z : MarkImage a) :
    MarkLoaded os (a.calls (markSite os.profile)) s := by
  have g := e.geometry
  have span := markSpan g e.bound
  have next := markNext g e.bound
  have sep := g.flagSpan e.bound
  have link := markLinked e.bound
  have width : markWidth os.profile = 4 := by cases os <;> rfl
  have call : os.profile.callLength = 4 := by cases os <;> rfl
  rw [width,call] at span sep
  rw [width] at next link
  have code := z.text.valid
  have apart := g.flagCode z.text
  rw [markExtent] at code apart
  have flags := subvalid g.record g.flagRange
  have ret := h.link.trans (resume_eq e .elicit)
  change _ = continuation (a.calls (markSite os.profile)) at ret
  rw [continuation,call] at ret
  have flag : s.readReg64 (.gpr 0) = a.b.packet+40 := h.flags
  have core : Elicit.ARM64.EqualEntry (a.calls (markSite os.profile)).actualEntry s := by
    rw [markTarget e.located]
    refine ⟨h.text z,h.live,h.pc,?_,?_,?_,code,?_,?_,?_⟩
    · rw [flag];exact g.flagAlign
    · rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
    · rw [flag];exact flags
    · rw [flag];exact h.frame.read e _ _ (.inr (.inr (.inr (.inl g.flagRange))))
    · rw [flag];exact h.frame.write e _ _ (.inl g.flagRange)
    · rw [flag];exact fun i hi j hj => addrDistinct flags code apart i j hi hj
  rw [← flag] at sep
  have extent := subvalid g.code span
  have first : inside (a.b.code os.profile) (a.calls (markSite os.profile)).actualCall 4 :=
    ⟨span.1,by have := span.2;omega⟩
  rw [continuation,call] at next
  have exec := (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (e.executable _ _ first)
  have cont := (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (e.executable _ _ next)
  cases os <;> exact ⟨core,ret,link,extent,exec,cont,sep⟩

end Quic.StreamFrame.ARM64
