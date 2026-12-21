import Expected.QuicAppPendingX86_64Baseline
import Expected.QuicAckFrameX86Machine
import Expected.QuicSpaceX86
import Expected.QuicMayElicitX86Baseline
import Expected.QuicVputX86_64Baseline
import Expected.QuicVput2X86Baseline
import Expected.QuicCopyX86Baseline
import Expected.QuicAddRefX86_64
import Expected.QuicElicitX86Baseline
import Expected.QuicAppFramesX86Machine
import Expected.QuicFramesOutMachine
import Expected.QuicFramesOutX86Log

noncomputable section
namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline (Equal)
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load)

open Quic.AppFrames.Registered (Slot)
open Quic.Expected.AppPending.Baseline (PublicSlot)

def publicSlot (b : Buffers) (w : Word) (x : Slot) : PublicSlot :=
  let ptr := b.stream x.index
  ⟨w (ptr+24),w (ptr+32),w (ptr+48),(w (ptr+128)).setWidth 8,
    w (ptr+104),w (ptr+96),w (ptr+120)⟩

def publicSchedule (a : Invocation os) := a.b.slots.map (publicSlot a.b (a.initial.mem.readSize .q))

structure Guest (os : OS) where
  invocation : Invocation os
  ring : Load os.profile
  layout : AppMap os.profile
  images : Images invocation layout ring

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.Expected.AppPending.X86_64.LinuxExpected ∧ Quic.AckFrame.X86_64.LinuxExpected ∧
      Quic.Space.X86_64.LinuxExpected ∧ Quic.MayElicit.X86Frame.LinuxExpected ∧
      Quic.Vput.X86_64.LinuxExpected ∧ Quic.Vput2.X86_64.LinuxExpected ∧
      Quic.Copy.X86_64.LinuxExpected ∧ Quic.AddRef.X86_64.LinuxExpected ∧
      Quic.Elicit.X86_64.LinuxExpected ∧ Quic.AppFrames.X86_64.LinuxExpected
  | .windows => Quic.Expected.AppPending.X86_64.WindowsExpected ∧ Quic.AckFrame.X86_64.WindowsExpected ∧
      Quic.Space.X86_64.WindowsExpected ∧ Quic.MayElicit.X86Frame.WindowsExpected ∧
      Quic.Vput.X86_64.WindowsExpected ∧ Quic.Vput2.X86_64.WindowsExpected ∧
      Quic.Copy.X86_64.WindowsExpected ∧ Quic.AddRef.X86_64.WindowsExpected ∧
      Quic.Elicit.X86_64.WindowsExpected ∧ Quic.AppFrames.X86_64.WindowsExpected
  | .macos => Quic.Expected.AppPending.X86_64.MacosExpected ∧ Quic.AckFrame.X86_64.MacosExpected ∧
      Quic.Space.X86_64.MacosExpected ∧ Quic.MayElicit.X86Frame.MacosExpected ∧
      Quic.Vput.X86_64.MacosExpected ∧ Quic.Vput2.X86_64.MacosExpected ∧
      Quic.Copy.X86_64.MacosExpected ∧ Quic.AddRef.X86_64.MacosExpected ∧
      Quic.Elicit.X86_64.MacosExpected ∧ Quic.AppFrames.X86_64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Cpu
  Log := FullLog
  charge := fullCharge os.profile
  schedule g := publicSchedule g.invocation
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  ring g := g.ring
  layout g := g.layout
  publicHeader g := g.invocation.publicHeader
  initial g := g.invocation.initial
  memory _ s := bytes s.mem
  loaded l g := Loaded l g.invocation
  returned g := First engine os.profile g.invocation.b (children g.images) g.invocation.initial
  checked g es := Route engine os.profile g.invocation.b (children g.images) es g.invocation.initial
  status s := some s.regs.rax
  abi g := restores g.invocation
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.FramesOut.X86_64
