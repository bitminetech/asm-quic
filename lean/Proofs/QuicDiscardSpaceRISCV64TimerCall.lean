import Proofs.QuicDiscardSpaceRISCV64TimerLease
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

theorem TimerStart.sp_eq (h : TimerStart a s) : s.regs.get? .x2 = some ((buffers a).childSP .linuxRV) := by
  rw [show ((buffers a).childSP .linuxRV) = frame (buffers a) from BitVec.sub_zero _]
  exact h.sp

def timerCall (_h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d) :
    SetLossTimer.RFC9002.RISCV64.Invocation .linux where
  load := u.load
  cpu := s
  conn := connection a
  clock := (buffers a).state + 208
  stack := ((buffers a).childSP .linuxRV)
  mapping := mapping a s
  physical := a.physical
  lease := timerMemory e

theorem TimerStart.config (h : TimerStart a s) (e : Loaded l a) (u : TimerPlacement d)
    {m : Bytes} (v : View (buffers a) (arena a s) m) :
    SetLossTimer.RFC9002.RISCV64.Invocation.cfg (timerCall h e u) = timerInput m (connIndex (bytes a a.initial) (buffers a)) := by
  exact timer_values e v

end Quic.DiscardSpace.Machine.RISCV64
