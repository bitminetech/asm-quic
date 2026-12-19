import Expected.QuicSpaceRV
import Expected.QuicDetectLossRISCV64
import Expected.QuicRingTidyRVRegistered
import Expected.QuicSetLossTimerRFCRISCV64Baseline
import Expected.QuicPTOPeriodUncappedRISCV64Baseline
import Expected.QuicCryptoUnackedRISCV64Baseline
import Expected.QuicOnLossTimerMachine
import Expected.QuicOnLossTimerRISCV64Children

noncomputable section
namespace Quic.OnLossTimer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered

def contracts : Prop :=
  Space.RISCV64.LinuxExpected ∧
    DetectLoss.Machine.RISCV64.LinuxExpected ∧
    RingTidy.Registered.LinuxRV64Expected ∧
    SetLossTimer.RFC9002.RISCV64.LinuxBaseline ∧
    PTOPeriodUncapped.RISCV64.LinuxBaseline ∧
    CryptoUnacked.RISCV64.LinuxExpected

def registered : Machine .linuxRV where
  Guest := Guest
  State := RAMMachine
  Log := CallLog
  buffers g := g.call.b
  initial g := g.call.initial
  memory g s := mappedBytesView g.call.physical s
  work g := g.job
  loaded := Admitted
  returned g := First engine .linuxRV g.call.b (children g.call g.env) g.call.initial
  checked g es := Route engine .linuxRV g.call.b (children g.call g.env) es g.call.initial
  count := charge
  status s := s.regs.get? .x10
  abi g := restores g.call
  key g := rewindKey g.call
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.OnLossTimer.RISCV64
