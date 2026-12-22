import Expected.QuicReseedRegistered
import Expected.QuicReseedARM64Outcome
import Expected.QuicTlsHashARM64Registered

noncomputable section
namespace Quic.Reseed.ARM64
open Quic.Baseline Quic.Reseed.Registered
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

def delta : System → Address
  | .windows => -33488
  | _ => 74864

def registered (os : System) : Model where
  profile := os.profile
  wrapper := (wrapper 0 (delta os)).code.map UInt8.ofBitVec
  sha := (Quic.TlsHash.ARM64.registered os).sha
  destination := (fun base => shaPC base (delta os))
  depth := 608
  budget := 33 + Native.budget 64
  Guest := Arm64.State
  Trace := Trace
  entry base := Entry base (delta os)
  visible := Public
  run base := Run base (delta os)

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.Reseed.ARM64
