import Proofs.QuicOnResetStreamX86Signal


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def setLog (p : Buffers) (ptr owner : Address) :=
  reloadLog p ++ peerCodeLog p (ptr + 56) ++ chargeLog p (ptr+312) (owner+2144) ++
    sizeStoreLog p (ptr+312) ++ signalLog p (ptr+48)

structure After (a : Invocation os) (m : Bytes) : Prop where
  arena : PeerStream.Registered.Agree a.b.extent (view m a.b.state)
    (update (resolved a.input) (conn a.input) a.input.errorCode a.input.size)
  code : wordAt m a.b.output = creditError a.input
  offset : wordAt m (a.b.output+8) = selected a.input

theorem put (e : Loaded load a) (o : Owned a.input) (h : CheckedLimits a.input (bytes s.mem))
    (k : Assessed a s 67) (nz : (resolved a.input).offset ≠ 0)
    (ok : (creditResult a.input).decision = .accepted) :
    ∃ t, Runs a (setLog a.b (pointer a.input) (connection a.input)) s t ∧
      Active a t 137 ∧ After a (bytes t.mem) := by
  have same := acceptedArena a.input ok h
  obtain ⟨s',r₀,k₀,m₀⟩ := reload e k h
  obtain ⟨u,r₁,k₁,m₁⟩ := peerCode e k₀ nz
  rw [m₀] at m₁
  obtain ⟨v,r₂,k₂,finalSize,m₂⟩ := charge e k₁ nz same m₁
  obtain ⟨w,r₃,k₃,m₃⟩ := sizeStore e k₂ nz finalSize
  have stored : bytes w.mem = withSize a.input (bytes s.mem) := by
    rw [m₃,m₂,m₁]
    rfl
  have read := flagsRead a.input e.geometry nz same
  rw [← stored] at read
  obtain ⟨t,r₄,k₄,m₄⟩ := signal e k₃ nz read
  refine ⟨t,(((r₀.append r₁).append r₂).append r₃).append r₄,k₄,?_⟩
  rw [m₄,stored]
  have g := e.geometry
  refine ⟨updateAgree a.input g nz o ok same,?_,?_⟩
  · exact (preserves a.input g nz (g.stateApart List.mem_cons_self) g.answerWords.1 _).trans h.code
  · exact (preserves a.input g nz (g.stateApart List.mem_cons_self) g.answerWords.2.1 _).trans h.offset

end Quic.OnResetStream.X86_64
