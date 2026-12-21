import Expected.QuicAppPendingRISCV64Baseline
import Expected.QuicAckFrameRISCV64Machine
import Expected.QuicSpaceRV
import Expected.QuicMayElicitRVBaseline
import Expected.QuicVputRISCV64Baseline
import Expected.QuicVput2RVBaseline
import Expected.QuicCopyRISCV64Baseline
import Expected.QuicAddRefRISCV64
import Expected.QuicElicitRVBaseline
import Expected.QuicAppFramesRISCV64Machine
import Expected.QuicFramesOutMachine
import Expected.QuicFramesOutRISCV64Log

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.FramesOut.Registered
open Quic.Put24.Contract (Load)

open Quic.AppFrames.Registered (Slot)
open Quic.Expected.AppPending.Baseline (PublicSlot)
open Quic.RISCV64.WordRAM

def publicSlot (b : Buffers) (w : Word) (x : Slot) : PublicSlot :=
  let ptr := b.stream x.index
  ⟨w (ptr+24),w (ptr+32),w (ptr+48),(w (ptr+128)).setWidth 8,
    w (ptr+104),w (ptr+96),w (ptr+120)⟩

def publicSchedule (a : Invocation) := a.b.slots.map (publicSlot a.b (fun v => mappedBytes (mapping a a.initial) v 8))

structure Guest where
  invocation : Invocation
  ring : Load .linuxRV
  layout : AppMap .linuxRV
  images : Images invocation layout ring

def contracts : Prop :=
  Quic.Expected.AppPending.RISCV64.LinuxExpected ∧ Quic.AckFrame.RISCV64.LinuxExpected ∧
      Quic.Space.RISCV64.LinuxExpected ∧ Quic.MayElicit.RVImage.LinuxExpected ∧
      Quic.Vput.RISCV64.LinuxExpected ∧ Quic.Vput2.RISCV64Entry.LinuxExpected ∧
      Quic.Copy.RISCV64.LinuxExpected ∧ Quic.AddRef.RISCV64.LinuxExpected ∧
      Quic.Elicit.RISCV64.LinuxExpected ∧ Quic.AppFrames.RISCV64.LinuxExpected

def registered : Machine .linuxRV where
  Guest := Guest
  CPU := RAMMachine
  Log := FullLog
  charge := fullCharge .linuxRV
  schedule g := publicSchedule g.invocation
  buffers g := g.invocation.b
  calls g := g.invocation.calls
  ring g := g.ring
  layout g := g.layout
  publicHeader g := g.invocation.publicHeader
  initial g := g.invocation.initial
  memory g s := Quic.HeapFree.RISCV64.mappedBytesView g.invocation.physical s
  loaded l g := Loaded l g.invocation
  returned g := First engine .linuxRV g.invocation.b (children g.images) g.invocation.initial
  checked g es := Route engine .linuxRV g.invocation.b (children g.images) es g.invocation.initial
  status s := s.regs.get? .x10
  abi g := restores g.invocation
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.FramesOut.RISCV64
