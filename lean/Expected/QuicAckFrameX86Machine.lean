import Expected.QuicVputX86_64Baseline
import Expected.QuicAckFrameX86ABI
import Expected.QuicAckFrameMachine
import Expected.QuicAckFrameX86Children

noncomputable section
namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.AckFrame.Registered

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Vput.X86_64.LinuxExpected
  | .windows => Vput.X86_64.WindowsExpected
  | .macos => Vput.X86_64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  State := Cpu
  Log := CallLog
  buffers g := g.call.b
  initial g := g.call.initial
  memory _ s := bytes s.mem
  work g := g.job
  loaded := Admitted
  returned g := First engine os.profile g.call.b (children g.call) g.call.initial
  checked g es := Route engine os.profile g.call.b (children g.call) es g.call.initial
  count := charge
  status s := some s.regs.rax
  abi g := restores g.call
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.AckFrame.X86_64
