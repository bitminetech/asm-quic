import Proofs.QuicOnStopSendingARM64Mark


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

def setLog (p : Buffers) (ptr : Address) (notified : Bool) :=
  put56Log p (ptr + 56) ++ put64Log p (ptr + 64) ++ markLog p notified ++ put48Log p (ptr + 48)

structure After (a : Invocation os) (m : Bytes) : Prop where
  arena : PeerStream.Registered.Agree a.b.extent (view m a.b.state)
    (update (resolved a.input) a.input.errorCode)
  code : wordAt m a.b.output = BitVec.ofNat 64 (result a).error
  offset : wordAt m (a.b.output+8) = BitVec.ofNat 64 (result a).offset

theorem put (e : Loaded load a) (h : Resolved a s)
    (k : Guarded a s 60) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (setLog a.b (pointer a.input) (told a.input)) s t ∧
      Marked a t 92 ∧ After a (bytes t.mem) := by
  obtain ⟨u,r₁,k₁,m₁⟩ := put56 e k nz
  obtain ⟨v,r₂,k₂,m₂⟩ := put64 e k₁ nz
  obtain ⟨w,r₃,k₃,m₃⟩ := mark e k₂
  obtain ⟨t,r₄,k₄,m₄⟩ := put48 e k₃ nz
  refine ⟨t,((r₁.append r₂).append r₃).append r₄,k₄,?_⟩
  rw [m₄,m₃,m₂,m₁]
  have g := e.geometry
  refine ⟨writes a.input g nz h.arena,?_,?_⟩
  · exact (preserves a.input g nz (g.stateApart List.mem_cons_self) g.answerWords.1 _).trans h.code
  · exact (preserves a.input g nz (g.stateApart List.mem_cons_self) g.answerWords.2.1 _).trans h.offset

end Quic.OnStopSending.ARM64
