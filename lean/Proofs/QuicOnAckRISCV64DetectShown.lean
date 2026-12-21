import Proofs.QuicOnAckDetectorAgrees
import Proofs.QuicOnAckRISCV64DetectBack
import Proofs.QuicOnAckAfterDetector

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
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

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : RAMMachine}

open Quic.DetectLoss.Registered (Ring)

def DetectShown (b : Buffers) (x : DetectLoss.Expected.Input) (ring : Ring)
    (m : Bytes) (log : DetectLog) :=
  ∃ a : Invocation, ∃ z : DetectEnv a, ∃ s c t,
    a.b = b ∧ RecordGone.Same b.extent (arenaBytes b (bytes a s)) (arenaBytes b m) ∧
      Detection z x ring s c log t

theorem DetectShown.equal {b : Buffers} {x y : DetectLoss.Expected.Input}
    {ring : Ring} {u : Bytes} {left right}
    (h : DetectShown b x ring m left) (j : DetectShown b y ring u right)
    (agree : DetectorAgrees .linuxRV b ring x y m u) : left = right := by
  obtain ⟨a,_,_,c,_,ha,first,d⟩ := h
  obtain ⟨a',_,_,c',_,ha',second,d'⟩ := j
  apply d.sameTrace d'
  apply agree
  · rw [← ha];exact d.context.storage
  · rw [d.context.connection,ha]
  · exact d.context.config
  · exact d.context.ring
  · change RecordGone.Same _ (DetectLoss.Machine.RISCV64.arena c c.initial) _
    unfold DetectLoss.Machine.RISCV64.arena DetectLoss.Machine.RISCV64.bytes
    rw [d.context.storage,d.context.initial,d.context.physical,ha]
    exact first
  · rw [← ha'];exact d'.context.storage
  · rw [d'.context.connection,ha']
  · exact d'.context.config
  · exact d'.context.ring
  · change RecordGone.Same _ (DetectLoss.Machine.RISCV64.arena c' c'.initial) _
    unfold DetectLoss.Machine.RISCV64.arena DetectLoss.Machine.RISCV64.bytes
    rw [d'.context.storage,d'.context.initial,d'.context.physical,ha']
    exact second

end Quic.OnAck.RISCV64
