import Expected.QuicFrameNewCidX86Engine
import Expected.QuicFrameNewCidX86ABI
import Expected.QuicFrameNewCidMachine

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) Cpu where
  cpu := engine
  initial a := a.initial
  buffers a := a.b
  loaded l a := Loaded l a
  memory _ s := bytes s.mem
  status := fun s => s.regs.rax
  abi a := restores a
  input a := a.input

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.FrameNewCid.X86_64
