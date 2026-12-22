import Expected.QuicCopyARM64Baseline
import Expected.QuicRandomRegistered
import Expected.QuicRandomARM64Outcome
import Expected.QuicTlsHashARM64Registered

noncomputable section
namespace Quic.Random.ARM64
open Quic.Baseline Quic.Random.Registered
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

def delta : System → Address
  | .windows => -33228
  | _ => 75124

def registered (os : System) : Model where
  profile := os.profile
  wrapper := (wrapper 0 (delta os)).code.map UInt8.ofBitVec
  sha := (Quic.TlsHash.ARM64.registered os).sha
  copy := Quic.Copy.ARM64.image
  copyAt := copyPC
  destination := (fun base => shaPC base (delta os))
  depth := 624
  overhead := 19
  perBlock := 18 + 176 + 166 + 4 + Native.budget 40
  Guest := Arm64.State
  Trace := List Event × List Round × List Event
  entry base := Entry base (delta os)
  visible := Public
  run base s t := Run base (delta os) s t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.Random.ARM64
