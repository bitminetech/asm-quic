import Proofs.QuicOnResetStreamRISCV64Signal


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def setLog (p : Buffers) (ptr owner : Address) :=
  peerCodeLog p (ptr + 56) ++ chargeLog p (ptr+312) (owner+2144) ++
    sizeStoreLog p (ptr+312) ++ signalLog p (ptr+48)

structure After (a : Invocation) (m : Bytes) : Prop where
  arena : PeerStream.Registered.Agree a.b.extent (view m a.b.state)
    (update (resolved a.input) (conn a.input) a.input.errorCode a.input.size)
  code : wordAt m a.b.output = creditError a.input
  offset : wordAt m (a.b.output+8) = selected a.input

theorem put (e : Loaded load a) (o : Owned a.input) (h : CheckedLimits a.input (bytes a s))
    (k : Assessed a s 90) (nz : (resolved a.input).offset ≠ 0)
    (ok : (creditResult a.input).decision = .accepted) :
    ∃ t, Runs a (setLog a.b (pointer a.input) (connection a.input)) s t ∧
      Active a t 148 ∧ After a (bytes a t) := by
  have same := acceptedArena a.input ok h
  obtain ⟨u,r₁,k₁,m₁⟩ := peerCode e k.active nz
  obtain ⟨v,r₂,k₂,finalSize,m₂⟩ := charge e k₁ nz same m₁
  obtain ⟨w,r₃,k₃,m₃⟩ := sizeStore e k₂ nz finalSize
  have stored : bytes a w = withSize a.input (bytes a s) := by
    rw [m₃,m₂,m₁]
    rfl
  have read := flagsRead a.input e.geometry nz same
  rw [← stored] at read
  obtain ⟨t,r₄,k₄,m₄⟩ := signal e k₃ nz read
  refine ⟨t,((r₁.append r₂).append r₃).append r₄,k₄,?_⟩
  rw [m₄,stored]
  have g := e.geometry
  refine ⟨updateAgree a.input g nz o ok same,?_,?_⟩
  · exact (preserves a.input g nz (g.stateApart List.mem_cons_self) g.answerWords.1 _).trans h.code
  · exact (preserves a.input g nz (g.stateApart List.mem_cons_self) g.answerWords.2.1 _).trans h.offset

end Quic.OnResetStream.RISCV64
