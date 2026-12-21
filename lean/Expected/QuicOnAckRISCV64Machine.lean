import Expected.QuicOnAckMachine
import Expected.QuicOnAckRISCV64AllCalls
import Expected.QuicRingTidyRVRegistered

noncomputable section
namespace Quic.OnAck.RISCV64
open Quic.Baseline (Equal)
open Quic.OnAck.Registered
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure Guest where
  call : Invocation
  gone : GoneEnv call
  detect : DetectEnv call
  batch : Batch
  loss : DetectLoss.Expected.Input

def contracts : Prop :=
  Space.RISCV64.LinuxExpected ∧
    RecordAt.RISCV64.LinuxExpected ∧
    RecordGone.RISCV64.LinuxExpected ∧
    RTTSample.RISCV64.LinuxExpected ∧
    DetectLoss.Machine.RISCV64.LinuxExpected ∧
    CCAckedRFC.RISCV64.LinuxExpected ∧
    RingTidy.Registered.LinuxRV64Expected ∧
    SetLossTimer.RFC9002.RISCV64.LinuxBaseline

def registered : Machine .linuxRV where
  Guest := Guest
  CPU := RAMMachine
  Trace := Trace
  buffers g := g.call.b
  batch g := g.batch
  detector g := g.loss
  initial g := g.call.initial
  memory g s := bytes g.call s
  loaded l g := Loaded l g.call ∧ Nonempty (Code g.call) ∧
    g.batch.Valid .linuxRV g.call.b (bytes g.call g.call.initial) g.loss
  returned g := First engine .linuxRV g.call.b (children g.call g.gone g.detect) g.call.initial
  checked g es := Route engine .linuxRV g.call.b (children g.call g.gone g.detect) es g.call.initial
  count := cost charge
  status s := s.regs.get? .x10
  abi g := restores g.call
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.OnAck.RISCV64
