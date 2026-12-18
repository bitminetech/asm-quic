import Expected.QuicOnStreamFrameARM64Engine
import Expected.QuicOnStreamFrameARM64Lease
import Expected.QuicOnStreamFrameARM64LimitLease
import Expected.QuicOnStreamFrameARM64ABI
import Expected.QuicOnStreamFrameMachine

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

structure Entry (os : OS) where
  call : Invocation os
  owned : Owned call.input

noncomputable def machine (os : OS) : Machine os.profile (Entry os) State where
  cpu := engine
  initial a := a.call.initial
  buffers a := a.call.b
  children a := children a.call
  loaded l a := Loaded l a.call ∧ Lease a.call ∧ SegmentLease a.call ∧ LimitLease a.call
  memory _ s := bytes s.mem
  status := fun s => reg s 0
  abi a := restores a.call
  input a := a.call.input
  owned a := a.owned

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.OnStreamFrame.ARM64
