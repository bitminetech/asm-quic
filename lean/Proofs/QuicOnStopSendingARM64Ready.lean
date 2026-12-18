import Proofs.QuicOnStopSendingARM64Args


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem dropReady (e : Loaded load a) (lease : DropLease a)
    (k : Dropping a s) (q : InputAt a s) :
    Quic.StreamDrop.ARM64.Ready (dropCall a s q).caller (dropCall a s q) := by
  obtain ⟨acc,incoming,setup⟩ := dropFacts e lease k
  have coords := dropCoords e k q
  have back := dropReturn e.located e.link e.incoming.1
  have ret := k.link.trans back
  have aligned : s.sp.toNat % 16 = 0 := by
    rw [k.sp,e.geometry.child_aligned]; cases os <;> rfl
  cases os
  all_goals
    refine ⟨⟨rfl,k.pc.trans e.located.drop,k.live,e.link.release,?_,ret,acc.wrapperImage,
      acc.calleeImage,?_,aligned,?_,?_⟩,⟨a.calls.receive,?_,acc.rxReceiverCode,?_,?_⟩,?_⟩
    · rw [coords]; exact incoming
    · rw [coords]; exact acc.layout
    · rw [coords]; exact acc.readable
    · rw [coords]; exact acc.writable
    · rw [coords]; exact acc.dispatch
    · rw [coords]; exact acc.rxReadable
    · rw [coords]; exact acc.rxWritable
    · rw [coords]; exact setup

end Quic.OnStopSending.ARM64
