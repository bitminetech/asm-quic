import Expected.QuicAppPendingARM64Baseline
import Expected.QuicAckFrameARM64Machine
import Expected.QuicSpaceARM64
import Expected.QuicMayElicitARM64Baseline
import Expected.QuicVputARM64Baseline
import Expected.QuicVput2ARM64Baseline
import Expected.QuicCopyARM64Baseline
import Expected.QuicAddRefARM64
import Expected.QuicElicitARM64Baseline
import Expected.QuicAppFramesARM64Machine
import Expected.QuicFramesOutMachine
import Expected.QuicFramesOutARM64Log

noncomputable section
namespace Quic.FramesOut.ARM64
open Quic.Baseline (Equal)
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load)

open Quic.AppFrames.Registered (Slot)
open Quic.Expected.AppPending.Baseline (PublicSlot)

def publicSlot (b : Buffers) (w : Word) (x : Slot) : PublicSlot :=
  let ptr := b.stream x.index
  ⟨w (ptr+24),w (ptr+32),w (ptr+48),(w (ptr+128)).setWidth 8,
    w (ptr+104),w (ptr+96),w (ptr+120)⟩

def publicSchedule (a : Invocation os) := a.b.slots.map (publicSlot a.b (a.initial.mem.read64))

structure Guest (os : OS) where
  invocation : Invocation os
  ring : Load os.profile
  layout : AppMap os.profile
  images : Images invocation layout ring

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.Expected.AppPending.ARM64.LinuxExpected ∧ Quic.AckFrame.ARM64.LinuxExpected ∧
      Quic.Space.ARM64.LinuxExpected ∧ Quic.MayElicit.ARM64Frame.LinuxExpected ∧
      Quic.Vput.ARM64.LinuxExpected ∧ Quic.Vput2.ARM64.LinuxExpected ∧
      Quic.Copy.ARM64.LinuxExpected ∧ Quic.AddRef.ARM64.LinuxExpected ∧
      Quic.Elicit.ARM64.LinuxExpected ∧ Quic.AppFrames.ARM64.LinuxExpected
  | .windows => Quic.Expected.AppPending.ARM64.WindowsExpected ∧ Quic.AckFrame.ARM64.WindowsExpected ∧
      Quic.Space.ARM64.WindowsExpected ∧ Quic.MayElicit.ARM64Frame.WindowsExpected ∧
      Quic.Vput.ARM64.WindowsExpected ∧ Quic.Vput2.ARM64.WindowsExpected ∧
      Quic.Copy.ARM64.WindowsExpected ∧ Quic.AddRef.ARM64.WindowsExpected ∧
      Quic.Elicit.ARM64.WindowsExpected ∧ Quic.AppFrames.ARM64.WindowsExpected
  | .macos => Quic.Expected.AppPending.ARM64.MacosExpected ∧ Quic.AckFrame.ARM64.MacosExpected ∧
      Quic.Space.ARM64.MacosExpected ∧ Quic.MayElicit.ARM64Frame.MacosExpected ∧
      Quic.Vput.ARM64.MacosExpected ∧ Quic.Vput2.ARM64.MacosExpected ∧
      Quic.Copy.ARM64.MacosExpected ∧ Quic.AddRef.ARM64.MacosExpected ∧
      Quic.Elicit.ARM64.MacosExpected ∧ Quic.AppFrames.ARM64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Guest os
  CPU := Arm64.State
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
  status s := some (reg s 0)
  abi g := restores g.invocation
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.FramesOut.ARM64
