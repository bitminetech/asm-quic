import Proofs.QuicDetectLossTiming
import Proofs.QuicDetectLossRISCV64NoAck
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

structure ClockState (a : Invocation) (s : RAMMachine) (off : Nat) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  base : HasWord s 25 ((buffers a).state)
  index : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
  ptr : HasWord s 19 (spacePtr a)
  view : View (buffers a) (arena a s) (clearView a)
  number : HasWord s 23 (largest a)

theorem AckState.clock {i : Nat} (h : AckState a s i) : ClockState a s i :=
  ⟨h.toControl,h.pc,h.base,h.index,h.connPtr,h.scratch,h.ptr,h.view,h.number⟩

structure Measured (a : Invocation) (s : RAMMachine) : Prop extends ClockState a s 94 where
  recent : HasWord s 5 (latestW a.input.x)
  smooth : HasWord s 6 (smoothW a.input.x)

structure Maximum (a : Invocation) (s : RAMMachine) : Prop extends ClockState a s 100 where
  rtt : HasWord s 5 (maxW a.input.x)

structure WithCutoff (a : Invocation) (s : RAMMachine) : Prop extends ClockState a s 138 where
  delay : HasWord s 20 (delayW a.input.x)
  cutoff : HasWord s 21 (cutoffW a.input.x)

end Quic.DetectLoss.Machine.RISCV64
