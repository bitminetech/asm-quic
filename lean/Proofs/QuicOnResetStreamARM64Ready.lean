import Proofs.QuicOnResetStreamARM64Args


namespace Quic.OnResetStream.ARM64

open Arm64
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (subinside)

theorem dropReady (e : Loaded load a) (lease : DropLease a)
    (k : Dropping a s) (q : InputAt a s) :
    Quic.StreamDropRx.ARM64.Loaded (dropCall a s q).caller (dropCall a s q) := by
  obtain ⟨acc,incoming⟩ := dropFacts e lease k
  have coords := dropCoords e k q
  have back := dropReturn e.located e.link e.incoming.1
  have ret := k.link.trans back
  have aligned : s.sp.toNat % 16 = 0 := by
    rw [k.sp,e.geometry.child_aligned]; cases os <;> rfl
  have g := e.geometry
  have geom := dropGeometry g
  have readable : ∀ v n, inside (a.b.drop os.profile).stateRegion v n ∨
      inside (a.b.drop os.profile).offsetRegion v n ∨
      inside ((a.b.drop os.profile).stackRead os.profile) v n → s.mem.canRead v n = true := by
    intro v n h
    apply Framed.read e k.frame
    rcases h with arena|out|stack
    · exact .inr (.inl arena)
    · exact .inr (.inr (.inr (subinside g.answerWords.2.1 out)))
    · exact .inr (.inr (.inl (subinside g.dropRead stack)))
  have writable : ∀ v n, inside (a.b.drop os.profile).stateRegion v n ∨
      inside ((a.b.drop os.profile).stackWrite os.profile) v n → s.mem.canWrite v n = true := by
    intro v n h
    apply Framed.write e k.frame
    rcases h with arena|stack
    · exact .inr (.inl arena)
    · exact .inr (.inr (subinside g.innerScratch (subinside g.dropWrite stack)))
  cases os
  all_goals
    refine ⟨rfl,k.pc.trans e.located.drop,k.live,e.link.release,?_,ret,acc.wrapperImage,
      acc.calleeImage,?_,aligned,?_,?_⟩
    · rw [coords]; exact incoming
    · rw [coords]; exact geom
    · rw [coords]; exact readable
    · rw [coords]; exact writable

end Quic.OnResetStream.ARM64
