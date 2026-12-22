import Expected.QuicFrameAckMachine
import Proofs.QuicFrameAckX86Budget
import Proofs.QuicV2X86_64Equal
import Proofs.QuicV3X86_64Equal
import Proofs.QuicVgetX86_64Baseline
import Proofs.QuicOnAckX86Equal

noncomputable section
namespace Quic.FrameAck.X86_64
open Quic.Baseline (Equal)
open Quic.FrameAck.Registered
open X86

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
    V3.X86_64.LinuxExpected ∧
    Space.X86_64.LinuxExpected ∧
    Vget.X86_64.LinuxExpected ∧
    V2.X86_64.LinuxExpected ∧
    OnAck.X86_64.LinuxExpected
  | .windows =>
    V3.X86_64.WindowsExpected ∧
    Space.X86_64.WindowsExpected ∧
    Vget.X86_64.WindowsExpected ∧
    V2.X86_64.WindowsExpected ∧
    OnAck.X86_64.WindowsExpected
  | .macos =>
    V3.X86_64.MacosExpected ∧
    Space.X86_64.MacosExpected ∧
    Vget.X86_64.MacosExpected ∧
    V2.X86_64.MacosExpected ∧
    OnAck.X86_64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Cpu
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
  status s := some s.regs.rax
  abi g := restores g.call
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.FrameAck.X86_64
