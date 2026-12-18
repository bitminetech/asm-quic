import Proofs.QuicRecordSentRISCV64TimerLease

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem TimerReady.sp_eq (h : TimerReady a s) : s.regs.get? .x2 = some (a.b.childSP .linuxRV) := by
  rw [show a.b.childSP .linuxRV = frameBase a.b from BitVec.sub_zero _]
  exact h.held.sp

def timerCall (_h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.RISCV64.Invocation .linux where
  load := a.calls.timer
  cpu := s
  conn := a.b.conn a.x
  clock := a.b.state + 208
  stack := (a.b.childSP .linuxRV)
  mapping := mapping a s
  physical := a.physical
  lease := timerMemory e

theorem TimerReady.config (h : TimerReady a s) (e : Loaded load a) :
    SetLossTimer.RFC9002.RISCV64.Invocation.cfg (timerCall h e) = a.x.timer := by
  exact timer_values e.input e.geometry h.held.view _ (fun _ _ f => read_word a s _ (f.fit e.geometry))

end Quic.RecordSent.RISCV64
