import Proofs.QuicStreamFramePublished
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Header

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

structure ToReport (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q) (s : RAMMachine) : Prop where
  exitAt : ExitAt l a s 364
  published : Published .linuxRV a.b fit (bytes a a.initial) (bytes a s)
  report : HasWord s 23 a.b.report
  count : HasWord s 24 (lengthValue a.b.q fit)
  total : HasWord s 22 (frameSize a.b.q fit)
  success : HasWord s 10 0

variable {fit : representable a.b.q}

def sentLog {α : Type} (b : Buffers) (pre : List (Observation α)) :=
  pre ++ (reportLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem sentCost {α : Type} (b : Buffers) (pre : List (Observation α)) (charge : α → Nat) :
    cost charge (sentLog b pre) ≤ cost charge pre + 20 := by
  rw [sentLog,costAppend,costAppend,costSteps,costSteps,Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _

theorem finishSent (e : Loaded l a) {c : Children RAMMachine} {pre : List (Observation c.Log)}
    (head : Route engine .linuxRV a.b c pre a.initial s)
    (h : ToReport l a fit s) :
    ∃ t, Complete a c (sentLog a.b pre) t := by
  obtain ⟨u,stores,ready,status,mem⟩ := reportExit e c h.exitAt h.report h.count h.total h.success
  obtain ⟨t,leave,abi,result,same⟩ := epilogue e ready c status
  have run := (head.append stores).append leave
  have endAt := run.complete e.geometry.separate deterministic (abi.1)
  refine ⟨t,run,endAt.1,endAt.2,abi,?_,?_⟩
  · rw [h.published.success];exact result
  · rw [same]
    exact h.published.report e.geometry mem

end Quic.StreamFrame.RISCV64
