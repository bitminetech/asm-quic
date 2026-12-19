import Expected.QuicFrameNewCidARM64Engine
import Expected.QuicFrameNewCidARM64ABI
import Expected.QuicFrameNewCidMachine

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) State where
  cpu := engine
  initial a := a.initial
  buffers a := a.b
  loaded l a := Loaded l a
  memory _ s := bytes s.mem
  status := fun s => reg s 0
  abi a := restores a
  input a := a.input

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.FrameNewCid.ARM64
