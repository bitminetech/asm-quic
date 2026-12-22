import Expected.QuicFrameAckMachine
import Proofs.QuicFrameAckARM64Budget
import Proofs.QuicV2ARM64Equal
import Proofs.QuicV3ARM64Equal
import Proofs.QuicVgetARM64Baseline
import Proofs.QuicOnAckARM64Equal

noncomputable section
namespace Quic.FrameAck.ARM64
open Quic.Baseline (Equal)
open Quic.FrameAck.Registered
open Arm64

open Quic.OnAck.Registered (Batch)

structure Guest (os : OS) where
  call : Invocation os
  recovery : Recovery call
  packet : Packet
  batch : Batch
  loss : DetectLoss.Expected.Input

def contracts (os : OS) : Prop :=
  match os with
  | .linux =>
    V3.ARM64.LinuxExpected ∧
    Space.ARM64.LinuxExpected ∧
    Vget.ARM64.LinuxExpected ∧
    V2.ARM64.LinuxExpected ∧
    OnAck.ARM64.LinuxExpected
  | .windows =>
    V3.ARM64.WindowsExpected ∧
    Space.ARM64.WindowsExpected ∧
    Vget.ARM64.WindowsExpected ∧
    V2.ARM64.WindowsExpected ∧
    OnAck.ARM64.WindowsExpected
  | .macos =>
    V3.ARM64.MacosExpected ∧
    Space.ARM64.MacosExpected ∧
    Vget.ARM64.MacosExpected ∧
    V2.ARM64.MacosExpected ∧
    OnAck.ARM64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Arm64.State
  Trace := Trace
  buffers g := g.call.b
  packet g := g.packet
  recovery g := g.recovery.b
  bound g := budget g.recovery g.packet g.batch g.loss
  batch g := g.batch
  detector g := g.loss
  initial g := g.call.initial
  memory _ s := bytes s.mem
  loaded l g := Loaded l g.call ∧ DecoderLease g.call ∧
    SpaceImage g.call ∧ SingleGrant g.call ∧ PairGrant l g.call ∧
    EndValid g.call.b ∧ g.packet.Valid g.call.b (bytes g.call.initial.mem) ∧
    Owner os.profile g.call.b g.recovery.b g.packet (bytes g.call.initial.mem) g.batch g.loss
  returned g := First engine os.profile g.call.b (children g.recovery) g.call.initial
  checked g es := Route engine os.profile g.call.b (children g.recovery) es g.call.initial
  count := cost charge
  status s := some (reg s 0)
  abi g := restores g.call
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.FrameAck.ARM64
