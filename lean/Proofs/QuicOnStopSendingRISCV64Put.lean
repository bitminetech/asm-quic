import Proofs.QuicOnStopSendingRISCV64Mark


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def setLog (p : Buffers) (ptr : Address) (notified : Bool) :=
  put56Log p (ptr + 56) ++ put64Log p (ptr + 64) ++ markLog p notified ++ put48Log p (ptr + 48)

structure After (a : Invocation) (m : Bytes) : Prop where
  arena : PeerStream.Registered.Agree a.b.extent (view m a.b.state)
    (update (resolved a.input) a.input.errorCode)
  code : wordAt m a.b.output = BitVec.ofNat 64 (result a).error
  offset : wordAt m (a.b.output+8) = BitVec.ofNat 64 (result a).offset

theorem put (e : Loaded load a) (h : Resolved a s)
    (k : Guarded a s 60) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (setLog a.b (pointer a.input) (told a.input)) s t ∧
      Marked a t 96 ∧ After a (bytes a t) := by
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

end Quic.OnStopSending.RISCV64
