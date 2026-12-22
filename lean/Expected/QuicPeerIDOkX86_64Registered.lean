import Expected.QuicPeerIDOkRegistered
import Expected.QuicPeerIDOkX86Outcome
import Expected.QuicTlsHashX86_64Registered

noncomputable section
namespace Quic.PeerIDOk.X86_64
open Quic.Baseline Quic.PeerIDOk.Registered
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

def win : System → Bool
  | .windows => true
  | _ => false

def registered (os : System) : Model where
  profile := os.profile
  wrapper := text (win os)
  sha := (Quic.TlsHash.X86_64.registered os).sha
  copy := Quic.Copy.X86_64.image
  copyAt := copyPC
  destination := (shaPC (win os))
  depth := 856
  compareAt := comparePC
  equalAt := equalPC
  hashSteps := Native.steps
  Guest := X86.Cpu
  Trace := Log
  entry := Entry (win os)
  visible := Public
  run base s t := Run (win os) base s t

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.PeerIDOk.X86_64
