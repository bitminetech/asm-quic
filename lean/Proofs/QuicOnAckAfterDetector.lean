import Proofs.QuicOnAckDetectData
import Proofs.QuicOnAckOverlay
import Proofs.QuicOnLossTimerDetectorStable

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)
open Quic.DetectLoss.Registered (Ring Effect Input)
open Quic.RangesAdd (readWord)

def Detected (b : Buffers) (x : DetectLoss.Expected.Input) (m t : Bytes) :=
  ∃ initial out, RecordGone.Same b.extent initial (arenaBytes b m) ∧
    DetectLoss.Registered.Effect b.extent b.conn x initial out ∧ RecordGone.Same b.extent (arenaBytes b t) out ∧
    ∀ v : Address, ¬ b.state.Contains v → t v.toNat = m v.toNat

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)} {v : Address}
  {x : DetectLoss.Expected.Input} {r : Ring} {count : Nat}

theorem Installed.afterDetector (h : Installed p b m t (detectSlots p b v slots))
    (g : Geometry p b) (node : NodeTable b m) (space : x.space = v.toNat)
    (valid : x.space ≤ 2) (data : DetectInput p b x r m) (ring : RingView b m r count)
    (effect : DetectLoss.Registered.Effect b.extent b.conn x (arenaBytes b t) (arenaBytes b u)) :
    Detected b x m (overlay b m u) ∧ RingView b (overlay b m u) r count := by
  refine ⟨⟨_,_,h.relative g,effect,overlayArena b m u,fun _ away => overlayOutside m u away⟩,?_⟩
  obtain ⟨a,_,conn,config,_⟩ := h.detector g node space data
  have stable (i : Nat) (lo : 2192 ≤ i) (hi : i ≤ 2216) :
      (wordAt (overlay b m u) (b.connection+BitVec.ofNat 64 i)).toNat =
      (wordAt m (b.connection+BitVec.ofNat 64 i)).toNat := by
    have fit : b.conn+i+8 ≤ b.extent := by have := g.conn;omega
    have kept : readWord (arenaBytes b u) (b.conn+i) = readWord (arenaBytes b t) (b.conn+i) := by
      apply DetectLoss.Registered.Effect.ringWord (a := a)
      · rw [conn,config];exact effect
      · rw [config];exact valid
      · rw [conn];omega
      · rw [conn];omega
    have key := congrArg BitVec.toNat kept
    rw [StreamAdvance.wordNat,StreamAdvance.wordNat] at key
    have before := h.nodeField g i (by omega)
    have after := arenaWord g (overlay b m u) fit
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at after
    refine after.symm.trans (Eq.trans ?_ (key.trans before))
    exact Quic.StreamDropRx.readLE_agree fun j hj => overlayArena b m u _ (by omega)
  exact ⟨(stable 2192 (by decide) (by decide)).trans ring.base,
    (stable 2200 (by decide) (by decide)).trans ring.cap,
    (stable 2208 (by decide) (by decide)).trans ring.head,
    (stable 2216 (by decide) (by decide)).trans ring.size,
    ring.bounded,ring.limit,ring.start,ring.aligned,ring.afterConn,ring.fits⟩

end Quic.OnAck.Registered
