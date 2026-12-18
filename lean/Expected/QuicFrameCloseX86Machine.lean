import Expected.QuicFrameCloseX86DrainLease
import Expected.QuicFrameCloseX86ABI
import Expected.QuicFrameCloseMachine

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) Cpu where
  cpu := engine
  initial := Invocation.initial
  buffers := Invocation.b
  children := children
  loaded l a := Loaded l a ∧ DecoderLease a ∧ DrainLease a
  memory _ s := bytes s.mem
  status := fun s => s.regs.rax
  abi := restores

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.FrameClose.X86_64
