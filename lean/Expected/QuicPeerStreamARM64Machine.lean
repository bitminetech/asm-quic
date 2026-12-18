import Expected.QuicPeerStreamARM64Engine
import Expected.QuicPeerStreamARM64Children
import Expected.QuicPeerStreamARM64LookupLease
import Expected.QuicPeerStreamARM64CreateLease
import Expected.QuicPeerStreamARM64ABI
import Expected.QuicPeerStreamMachine

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) State where
  cpu := engine
  initial := Invocation.initial
  buffers := Invocation.b
  children := children
  loaded l a := Loaded l a ∧ LookupLease a ∧ CreateLease a
  memory _ s := bytes s.mem
  status := fun s => reg s 0
  abi := restores
  input a := a.input

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.PeerStream.ARM64
