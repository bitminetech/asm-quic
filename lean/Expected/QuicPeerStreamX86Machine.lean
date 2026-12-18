import Expected.QuicPeerStreamX86Engine
import Expected.QuicPeerStreamX86Children
import Expected.QuicPeerStreamX86LookupLease
import Expected.QuicPeerStreamX86CreateLease
import Expected.QuicPeerStreamX86ABI
import Expected.QuicPeerStreamMachine

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) Cpu where
  cpu := engine
  initial := Invocation.initial
  buffers := Invocation.b
  children := children
  loaded l a := Loaded l a ∧ LookupLease a ∧ CreateLease a
  memory _ s := bytes s.mem
  status := fun s => s.regs.rax
  abi := restores
  input a := a.input

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.PeerStream.X86_64
