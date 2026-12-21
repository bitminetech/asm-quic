import Proofs.QuicFramesOutARM64PingRoom
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Arm64.State}


theorem pingBits (flags mask : UInt64) :
    flags.toBitVec &&& mask.toBitVec = 0 ↔ flags &&& mask = 0 := by
  exact UInt64.toBitVec_inj

def packetTestLog (b : Buffers) := elicitingTestLog b

theorem packetTest (e : Loaded l a) (h : Live a s 1028 q) :
    ∃ t, Path engine os.profile a.b (packetTestLog a.b) s t ∧
      Scoped os.profile a.b (packetTestLog a.b) ∧
      Live a t (if q.app.gate.packetFlags &&& 2 ≠ 0 then 1148 else 1040) q := by
  have g := e.geometry
  obtain ⟨active,m,bank,dv⟩ := h
  have value : s.mem.read64 (a.b.packet+40) = q.app.gate.packetFlags.toBitVec :=
    (read_word _ _ (subvalid g.record g.packetFlagsRange)).trans
      ((sameWord g.record g.packetFlagsRange (fun _ => bank.record g)).trans dv.packetFlags)
  obtain ⟨t,path,same,next⟩ := elicitingTest e active value
  refine ⟨t,path,elicitingTestScope e,?_,m,?_,dv⟩
  · have eq := pingBits q.app.gate.packetFlags 2
    change q.app.gate.packetFlags.toBitVec &&& 2 = 0 ↔ _ at eq
    simpa only [ne_eq,eq] using next
  · rw [same];exact bank

theorem probeTestLive (e : Loaded l a) (h : Live a s 1040 q) :
    ∃ t, Path engine os.profile a.b (probeTestLog a.b) s t ∧
      Live a t (if q.app.gate.spaceFlags &&& 8 ≠ 0 then 1072 else 1052) q := by
  have value : s.mem.read64 (a.b.sprec) = q.app.gate.spaceFlags.toBitVec := by
    obtain ⟨_,m,bank,dv⟩ := h
    exact (read_word _ _ (subvalid e.geometry.state (ackRange e.geometry).1)).trans
      ((bank.arenaWord e.geometry (ackRange e.geometry).1).trans dv.spaceFlags)
  obtain ⟨t,path,same,next⟩ := probeTest e h.1 value
  refine ⟨t,path,h.advance same ?_⟩
  have eq := pingBits q.app.gate.spaceFlags 8
  change q.app.gate.spaceFlags.toBitVec &&& 8 = 0 ↔ _ at eq
  simpa only [ne_eq,eq] using next

theorem pingPendingLive (e : Loaded l a) (h : Live a s 1060 q) :
    ∃ t, Path engine os.profile a.b (pingPendingLog a.b) s t ∧
      Live a t (if q.app.flags &&& 8192 = 0 then 1160 else 1072) q := by
  have value : s.mem.read64 (a.b.connection+72) = q.app.flags.toBitVec := by
    obtain ⟨_,m,bank,dv⟩ := h
    exact (read_word _ _ (subvalid e.geometry.state (flagRange e.geometry).1)).trans
      ((bank.arenaWord e.geometry (flagRange e.geometry).1).trans dv.flags)
  obtain ⟨t,path,same,next⟩ := pingPending e h.1 value
  refine ⟨t,path,h.advance same ?_⟩
  have eq := pingBits q.app.flags 8192
  change q.app.flags.toBitVec &&& 8192 = 0 ↔ _ at eq
  simpa only [ne_eq,eq] using next

end Quic.FramesOut.ARM64
