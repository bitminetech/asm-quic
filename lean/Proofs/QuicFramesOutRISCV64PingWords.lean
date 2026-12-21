import Proofs.QuicFramesOutRISCV64PingRoom
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : RAMMachine}


theorem pingBits (flags mask : UInt64) :
    flags.toBitVec &&& mask.toBitVec = 0 ↔ flags &&& mask = 0 := by
  exact UInt64.toBitVec_inj

def packetTestLog (b : Buffers) := elicitingTestLog b

theorem packetTest (e : Loaded l a) (h : Live l a s 854 q) :
    ∃ t, Path engine .linuxRV a.b (packetTestLog a.b) s t ∧
      Scoped .linuxRV a.b (packetTestLog a.b) ∧
      Live l a t (if q.app.gate.packetFlags &&& 2 ≠ 0 then 958 else 866) q := by
  have g := e.geometry
  obtain ⟨active,m,bank,dv⟩ := h
  have value : mappedBytes (mapping a s) (a.b.packet+40) 8 = q.app.gate.packetFlags.toBitVec :=
    (mappedWord (subvalid g.record g.packetFlagsRange) rfl).trans
      ((sameWord g.record g.packetFlagsRange (fun _ => bank.record g)).trans dv.packetFlags)
  obtain ⟨t,path,same,next⟩ := elicitingTest e active value
  refine ⟨t,path,elicitingTestScope e,?_,m,?_,dv⟩
  · have eq := pingBits q.app.gate.packetFlags 2
    change q.app.gate.packetFlags.toBitVec &&& 2 = 0 ↔ _ at eq
    simpa only [ne_eq,eq] using next
  · rw [bytes_mem_congr same];exact bank

theorem probeTestLive (e : Loaded l a) (h : Live l a s 866 q) :
    ∃ t, Path engine .linuxRV a.b (probeTestLog a.b) s t ∧
      Live l a t (if q.app.gate.spaceFlags &&& 8 ≠ 0 then 898 else 878) q := by
  have value : mappedBytes (mapping a s) (a.b.sprec) 8 = q.app.gate.spaceFlags.toBitVec := by
    obtain ⟨_,m,bank,dv⟩ := h
    exact (mappedWord (subvalid e.geometry.state (ackRange e.geometry).1) rfl).trans
      ((bank.arenaWord e.geometry (ackRange e.geometry).1).trans dv.spaceFlags)
  obtain ⟨t,path,same,next⟩ := probeTest e h.1 value
  refine ⟨t,path,h.advance same ?_⟩
  have eq := pingBits q.app.gate.spaceFlags 8
  change q.app.gate.spaceFlags.toBitVec &&& 8 = 0 ↔ _ at eq
  simpa only [ne_eq,eq] using next

theorem pingPendingLive (e : Loaded l a) (h : Live l a s 884 q) :
    ∃ t, Path engine .linuxRV a.b (pingPendingLog a.b) s t ∧
      Live l a t (if q.app.flags &&& 8192 = 0 then 970 else 898) q := by
  have value : mappedBytes (mapping a s) (a.b.connection+72) 8 = q.app.flags.toBitVec := by
    obtain ⟨_,m,bank,dv⟩ := h
    exact (mappedWord (subvalid e.geometry.state (flagRange e.geometry).1) rfl).trans
      ((bank.arenaWord e.geometry (flagRange e.geometry).1).trans dv.flags)
  obtain ⟨t,path,same,next⟩ := pingPending e h.1 value
  refine ⟨t,path,h.advance same ?_⟩
  have eq := pingBits q.app.flags 8192
  change q.app.flags.toBitVec &&& 8192 = 0 ↔ _ at eq
  simpa only [ne_eq,eq] using next

end Quic.FramesOut.RISCV64
