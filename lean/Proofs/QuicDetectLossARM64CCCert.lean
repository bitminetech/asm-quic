import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64CCCode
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

theorem CCStart.core (h : CCStart a s) (e : Loaded l a) (z : CCEnv a d) :
    CCLost.ARM64.Entry (d.load .congestion).actualEntry s := by
  let p := buffers a
  have g := e.geometry
  have bound := bound_calls e d
  have c : CCLost.ARM64.conn s = connection a := h.conn
  have time : CCLost.ARM64.nowPtr s = p.state+208 := h.now
  obtain ⟨area,extent⟩ := g.stackArgArea (initial_align e) _ (.inl rfl)
  have clock := a.input.nowField
  have rd (i : Nat) (fit : i+8 ≤ 2520) (al : i%8 = 0) :
      s.mem.canRead (connection a + BitVec.ofNat 64 i) 8 = true :=
    h.writes.readable _ _ (e.readable _ _ (.inl ((a.input.connField i fit al).area g)))
  have wr (i : Nat) (fit : i+8 ≤ 2520) (al : i%8 = 0) :
      s.mem.canWrite (connection a + BitVec.ofNat 64 i) 8 = true := by
    rw [h.writes.writeable]
    exact e.writable _ _ (.inl ((a.input.connField i fit al).area g))
  refine ⟨h.child z,?_,h.running,h.stack_align e,h.return_align e,z.installed.valid,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [destination bound];exact h.pc
  · rw [c];exact a.input.fullExtent g
  · rw [h.sent];exact extent
  · rw [time];exact ⟨clock.aligned g,clock.valid g⟩
  · rw [c];exact a.input.apartCode g z.installed
  · rw [c,h.sent];exact a.input.apartSlot g area
  · rw [c,time];exact a.input.apartNow g
  · rw [h.sent];exact h.writes.readable _ _ (e.readable _ _ (.inr (.inr area)))
  · rw [time];exact h.writes.readable _ _ (e.readable _ _ (.inl (clock.area g)))
  · rw [c];exact rd 2248 (by decide) (by decide)
  · rw [c];exact rd 2232 (by decide) (by decide)
  · rw [c];exact wr 2248 (by decide) (by decide)
  · rw [c];exact wr 2240 (by decide) (by decide)
  · rw [c];exact wr 2232 (by decide) (by decide)

theorem CCStart.ret (h : CCStart a s) (e : Loaded l a) (d : Children l) :
    s.readReg64 (.gpr 30) = continuation (d.load .congestion) := by
  rw [continuation_eq (bound_calls e d)]
  exact h.link

theorem CCStart.admit (h : CCStart a s) (e : Loaded l a) (z : CCEnv a d) :
    CCLost.ARM64.LoadedEntry (ccOS os) (ccLoad (d.load .congestion)) s := by
  have core := h.core e z
  have link := h.linked e z
  have ret := h.ret e d
  have conn : CCLost.ARM64.conn s = connection a := h.conn
  rw [← conn] at link
  cases os <;> exact ⟨core,link,ret⟩

end Quic.DetectLoss.Machine.ARM64
