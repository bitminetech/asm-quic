import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64PCCode
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {off : Nat}

theorem PCStart.core (h : PCStart a s) (e : Loaded l a) (z : PCEnv a d) :
    PersistentCongestion.ARM64.Entry (d.load .persistent).actualEntry s := by
  let p := buffers a
  have g := e.geometry
  have bound := bound_calls e d
  have c : PersistentCongestion.ARM64.conn s = connection a := h.conn
  obtain ⟨area,extent⟩ := g.stackArgArea (initial_align e) _ (.inr rfl)
  have rd (i : Nat) (fit : i+8 ≤ 2520) (al : i%8 = 0) :
      s.mem.canRead (connection a + BitVec.ofNat 64 i) 8 = true :=
    h.writes.readable _ _ (e.readable _ _ (.inl ((a.input.connField i fit al).area g)))
  have wr (i : Nat) (fit : i+8 ≤ 2520) (al : i%8 = 0) :
      s.mem.canWrite (connection a + BitVec.ofNat 64 i) 8 = true := by
    rw [h.writes.writeable]
    exact e.writable _ _ (.inl ((a.input.connField i fit al).area g))
  refine ⟨h.child z,?_,h.running,h.stack_align e,h.return_align e,z.installed.valid,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [destination bound];exact h.pc
  · rw [c];exact a.input.fullExtent g
  · rw [h.span_ptr];exact extent
  · rw [c];exact a.input.apartCode g z.installed
  · rw [c,h.span_ptr];exact a.input.apartSlot g area
  · rw [h.span_ptr];exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr area)))
  · rw [c];exact rd 2256 (by decide) (by decide)
  · rw [c];exact rd 2272 (by decide) (by decide)
  · rw [c];exact rd 2280 (by decide) (by decide)
  · rw [c];exact rd 2096 (by decide) (by decide)
  · rw [c];exact wr 2232 (by decide) (by decide)
  · rw [c];exact wr 2248 (by decide) (by decide)
  · rw [c];exact wr 2264 (by decide) (by decide)

theorem PCStart.ret (h : PCStart a s) (e : Loaded l a) (d : Children l) :
    s.readReg64 (.gpr 30) = continuation (d.load .persistent) := by
  rw [continuation_eq (bound_calls e d)]
  exact h.link

end Quic.DetectLoss.Machine.ARM64
