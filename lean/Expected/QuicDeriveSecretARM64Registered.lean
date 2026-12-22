import Expected.QuicDeriveSecretRegistered
import Expected.QuicDeriveSecretARM64Outcome

noncomputable section
namespace Quic.DeriveSecret.ARM64
open Quic.Baseline Quic.DeriveSecret.Registered
open Quic.TlsHash.ARM64

def platform : System → Quic.ExpandLabel.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  hashAt := hashPC
  expandAt := expandPC
  shaAt := fun b => Native.target (hashPC b) (relocation os)
  depth := 1504
  budget n := 28 + (17 + Native.budget n) + 48667
  Guest := Arm64.State
  count := count
  Trace := Trace
  entry base s := Entry base (relocation os) s ∧ Grants (platform os) base s
  visible := Public
  run base s := Run (platform os) base (relocation os) s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.DeriveSecret.ARM64
