import Expected.QuicDerTimeARM64Engine
import Expected.QuicDerTimeARM64ABI
import Expected.QuicDerTimeMachine

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

def machine (os : OS) : Machine os.profile (Invocation os) State where
  cpu := engine
  initial a := a.initial
  buffers a := a.b
  children a := children os a.callee
  loaded l a := Loaded l a
  memory _ s := bytes s.mem
  status := fun s => reg s 0
  abi a := restores a
  input a := a.input

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.DerTime.ARM64
