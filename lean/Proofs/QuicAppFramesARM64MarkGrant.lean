import Expected.QuicAppFramesARM64MarkCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64MarkLive

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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

variable {m : Bytes} {k : Control}

theorem markExtent (os : OS) (b : Buffers) :
    markCode os.profile b = ⟨b.child .mark,20⟩ := by cases os <;> rfl

theorem AtMark.text (h : AtMark a m k s) (z : MarkImage a) :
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

theorem AtMark.granted (h : AtMark a m k s) (e : Loaded l a) (z : MarkImage a) :
    MarkLoaded os (a.calls (markSite os.profile k)) s := by
  have g := e.geometry
  have span := markSpan k g e.incoming.1 e.located e.link
  have next := markNext k g e.incoming.1 e.located e.link
  have sep := g.flagSpan k e.incoming.1 e.located e.link
  have link := markLinked k e.link
  have width : markWidth os.profile k = 4 := by cases os <;> rfl
  have call : os.profile.callLength = 4 := by cases os <;> rfl
  rw [width,call] at span sep
  rw [width] at next link
  have code := z.text.valid
  have apart := g.flagCode z.text
  rw [markExtent] at code apart
  have flags := subvalid g.record g.packetFlagsRange
  have ret := h.link.trans (markResume e k)
  change _ = continuation (a.calls (markSite os.profile k)) at ret
  rw [continuation,call] at ret
  have flag : s.readReg64 (.gpr 0) = a.b.packet+40 := h.flags
  have core : Elicit.ARM64.EqualEntry (a.calls (markSite os.profile k)).actualEntry s := by
    rw [markTarget k e.located]
    refine ⟨h.text z,h.live,h.pc,?_,?_,?_,code,?_,?_,?_⟩
    · rw [flag];exact g.flagAlign
    · rw [h.sp,childSP,g.nested_aligned];cases os <;> rfl
    · rw [flag];exact flags
    · rw [flag];exact h.frame.read e _ _ (.inr (.inr (.inl g.packetFlagsRange)))
    · rw [flag];exact h.frame.write e _ _ (.inr (.inl g.packetFlagsRange))
    · rw [flag];exact fun i hi j hj => addrDistinct flags code apart i j hi hj
  rw [← flag] at sep
  have extent := subvalid g.code span
  have first : inside (a.b.code os.profile) (a.calls (markSite os.profile k)).actualCall 4 :=
    ⟨span.1,by have := span.2;omega⟩
  rw [continuation,call] at next
  have exec := (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (e.executable _ _ first)
  have cont := (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (e.executable _ _ next)
  cases os <;> exact ⟨core,ret,link,extent,exec,cont,sep⟩

end Quic.AppFrames.ARM64
