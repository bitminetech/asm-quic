import Expected.QuicCopyARM64Baseline
import Expected.QuicPeerIDOkRegistered
import Expected.QuicPeerIDOkARM64Outcome
import Expected.QuicTlsHashARM64Registered

noncomputable section
namespace Quic.PeerIDOk.ARM64
open Quic.Baseline Quic.PeerIDOk.Registered
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

def delta : System → Address
  | .windows => -43228
  | _ => 65124

def registered (os : System) : Model where
  profile := os.profile
  wrapper := (wrapper 0 (delta os)).code.map UInt8.ofBitVec
  sha := (Quic.TlsHash.ARM64.registered os).sha
  copy := Quic.Copy.ARM64.image
  copyAt := copyPC
  destination := (fun base => shaPC base (delta os))
  depth := 768
  compareAt := comparePC
  equalAt := equalPC
  hashSteps := Native.budget
  Guest := Arm64.State
  Trace := Log
  entry base := Entry base (delta os)
  visible := Public
  run base s t := Run base (delta os) s t

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.PeerIDOk.ARM64
