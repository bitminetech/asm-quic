import Proofs.QuicOnStreamFrameARM64LimitPublic
import Expected.QuicOnStreamFrameARM64LimitLease


namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes}

theorem limitImage (e : Loaded load a) (lease : LimitLease a) (k : Limiting a m s) :
    Quic.RxLimits.ARM64.HasImage (limitLoad a).actualEntry s.mem := by
  rw [limitEntry e]
  refine lease s.mem ?_ (MemoryFrame.perm k.frame)
  intro v live
  have h := e.geometry.codeProtected live
  exact MemoryFrame.outside k.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem limitLinked (e : Loaded load a) :
    (limitLoad a).linkedEntry = RxLimits.linkedEntry (limitOS os).profile ∧
    (limitLoad a).linkedCall ∈ RxLimits.linkedCalls (limitOS os).profile := by
  have id := limitIdentity e.link
  cases os <;> exact id

theorem limitLoaded (e : Loaded load a) (lease : LimitLease a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena) :
    Quic.RxLimits.ARM64.Loaded (limitOS os) (limitLoad a) s := by
  have g := e.geometry
  have pub := limitPublic e k nz same
  have geom := limitGeometry a.input g nz
  have back := limitResume e
  have aligned := g.child_aligned
  have outside := limitOutside g
  refine ⟨limitLinked e,by rw [pub,limitProfile]; exact geom,
    k.pc.trans (limitEntry e).symm,k.live,limitImage e lease k,
    ?_,?_,?_,?_,?_,?_,?_,k.link.trans back.symm,?_,?_⟩
  · rw [limitArgs k]
    exact fun d hd => Framed.read e k.frame _ _ (.inr (.inl (streamCell a.input g nz d hd).hit))
  · rw [limitArgs k]
    exact fun d hd => Framed.read e k.frame _ _ (.inr (.inl (ownerCell a.input g nz d hd).hit))
  · rw [limitArgs k]
    exact fun d hd => Framed.read e k.frame _ _ (.inr (.inr (.inl (inputCell a.input g nz d hd).hit)))
  · rw [limitArgs k]
    intro d hd
    apply Framed.write e k.frame _ _ (.inr (.inl (streamCell a.input g nz d ?_).hit))
    simp at hd ⊢
    omega
  · rw [limitArgs k]
    exact Framed.write e k.frame _ _ (.inr (.inl (ownerCell a.input g nz 2136 (by decide)).hit))
  · rw [limitArgs k]
    exact Framed.write e k.frame _ _ (.inl g.answerWords.1)
  · rw [k.sp,aligned]; cases os <;> rfl
  · rw [back,MemoryFrame.executable k.frame]
    have fit := limitReturnIn g
    rw [if_neg (show os.profile.stack ≠ 8 by cases os <;> decide)] at fit
    exact e.executable _ List.mem_cons_self _ _ fit
  · rw [pub,back,limitProfile]
    exact outside

end Quic.OnStreamFrame.ARM64
