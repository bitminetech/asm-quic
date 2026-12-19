import Expected.QuicCryptoOutARM64ABI
import Expected.QuicCryptoOutMachine

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) State where
  cpu := engine
  initial := Invocation.initial
  buffers := Invocation.b
  input := Invocation.x
  children := children
  loaded := Loaded
  memory _ s := bytes s.mem
  status := fun s => reg s 0
  abi := restores

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.CryptoOut.ARM64
