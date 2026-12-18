import Proofs.QuicOnStreamWriteARM64ResetGrant

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (subinside)

theorem reset_entry (e : Loaded load a) (k : ResetReady a s) (i : ResetInput a s) :
    Quic.StreamResetLocal.ARM64.Ready a.calls.reset (resetCall a s i) := by
  have ret : (a.b.resetBuffers os.profile).ret = StreamDrop.Registered.continuation a.calls.reset :=
    (return_sites e.link e.located e.incoming.1).2.2.1
  have g := e.geometry
  have text := k.frame.text e
  have sp := k.sp.trans (copy_sp a).symm
  have incoming := g.resetBinding e.link e.located e.incoming.1 text.linked
  have resetImage := text.reset
  have dropImage := text.drop
  have freeImage := text.release
  rw [e.located.reset] at resetImage
  rw [e.located.drop] at dropImage
  rw [e.located.release] at freeImage
  refine ⟨⟨rfl,sp,k.state,k.offset,k.error,ret,k.pc.trans e.located.reset,k.live,e.link.drop,
    incoming,?_,resetImage,g.resetGeo,?_,?_,?_⟩,a.calls.nested,text.site,
    ⟨e.link.nested,g.resetGeo.room,text.receiver⟩,dropImage,freeImage,?_,?_,text.receive,?_,?_⟩
  · rw [← ret];cases os <;> exact k.link
  · simp only [resetCall];rw [sp];exact g.child_aligned.trans (by cases os <;> rfl)
  · intro v n h
    rcases h with hit|ptr|err|stk
    · exact k.frame.read e v n (.inr (.inl hit))
    · exact k.frame.read e v n (.inr (.inr (Geometry.inStack (subinside g.locator.1 ptr))))
    · exact k.frame.read e v n (.inr (.inr (Geometry.inStack (subinside g.error.1 err))))
    · exact k.frame.read e v n (.inr (.inr (Geometry.inStack (subinside g.resetFrames.reset stk))))
  · intro v n h
    rcases h with hit|stk
    · exact k.frame.write e v n (.inl hit)
    · exact k.frame.write e v n (.inr (subinside (reset_writes e) stk))
  · intro v n h
    rcases h with hit|ptr|stk
    · exact k.frame.read e v n (.inr (.inl hit))
    · exact k.frame.read e v n (.inr (.inr (Geometry.inStack (subinside g.locator.1 ptr))))
    · exact k.frame.read e v n (.inr (.inr (Geometry.inStack (subinside g.resetFrames.drop stk))))
  · intro v n h
    rcases h with hit|stk
    · exact k.frame.write e v n (.inl hit)
    · exact k.frame.write e v n (.inr (subinside (drop_writes e) stk))
  · intro v n h
    rcases h with hit|ptr|stk
    · exact k.frame.read e v n (.inr (.inl hit))
    · exact k.frame.read e v n (.inr (.inr (Geometry.inStack (subinside g.resetFrames.word ptr))))
    · exact k.frame.read e v n (.inr (.inr (Geometry.inStack (subinside g.resetFrames.receive stk))))
  · intro v n h
    rcases h with hit|stk
    · exact k.frame.write e v n (.inl hit)
    · exact k.frame.write e v n (.inr (subinside (receive_writes e) stk))

end Quic.OnStreamWrite.ARM64
