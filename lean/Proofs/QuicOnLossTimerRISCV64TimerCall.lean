import Proofs.QuicOnLossTimerRISCV64TimerLease
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerRISCV64TimerEnv
import Expected.QuicOnLossTimerRISCV64TimerRun

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}

def timerCall (_h : TimerStart a k s) (e : Loaded l a) (u : TimerPlacement a.calls k) :
    SetLossTimer.RFC9002.RISCV64.Invocation .linux where
  load := u.load
  cpu := s
  conn := a.b.connection
  clock := a.b.clock
  stack := ((buffers a).childSP .linuxRV)
  mapping := mapping a s
  physical := a.physical
  lease := timerMemory e

theorem TimerStart.config (h : TimerStart a k s) (e : Loaded l a) (u : TimerPlacement a.calls k)
    {m : Bytes} (v : View (buffers a) (bytes a s) m) :
    SetLossTimer.RFC9002.RISCV64.Invocation.cfg (timerCall h e u) = timers a.b m := by
  exact timer_values e v


end Quic.OnLossTimer.RISCV64
