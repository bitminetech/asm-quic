import Expected.QuicFrameAckMachine
import Proofs.QuicFrameAckRISCV64Budget
import Proofs.QuicV2RISCV64Equal
import Proofs.QuicV3RISCV64Equal
import Proofs.QuicVgetRISCV64Baseline
import Proofs.QuicOnAckRISCV64Equal

noncomputable section
namespace Quic.FrameAck.RISCV64
open Quic.Baseline (Equal)
open Quic.FrameAck.Registered
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

open Quic.OnAck.Registered (Batch)

structure Guest where
  call : Invocation
  recovery : Recovery call
  packet : Packet
  batch : Batch
  loss : DetectLoss.Expected.Input

def contracts : Prop :=
  V3.RVBody.LinuxExpected ∧
    Space.RISCV64.LinuxExpected ∧
    Vget.RISCV64.LinuxExpected ∧
    V2.RISCV64.LinuxExpected ∧
    OnAck.RISCV64.LinuxExpected

def registered : Machine .linuxRV where
  Guest := Guest
  CPU := RAMMachine
  Trace := Trace
  buffers g := g.call.b
  packet g := g.packet
  recovery g := g.recovery.b
  bound g := budget g.recovery g.packet g.batch g.loss
  batch g := g.batch
  detector g := g.loss
  initial g := g.call.initial
  memory g s := bytes g.call s
  loaded l g := Loaded l g.call ∧ DecoderLease g.call ∧
    Nonempty (SpaceImage g.call) ∧ SingleGrant g.call ∧ PairGrant l g.call ∧
    EndValid g.call.b ∧ g.packet.Valid g.call.b (bytes g.call g.call.initial) ∧
    Owner .linuxRV g.call.b g.recovery.b g.packet (bytes g.call g.call.initial) g.batch g.loss
  returned g := First engine .linuxRV g.call.b (children g.recovery) g.call.initial
  checked g es := Route engine .linuxRV g.call.b (children g.recovery) es g.call.initial
  count := cost charge
  status s := s.regs.get? .x10
  abi g := restores g.call
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.FrameAck.RISCV64
