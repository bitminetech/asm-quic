import Expected.QuicInitialDeriveRegistered
import Expected.QuicInitialDeriveARM64Outcome

noncomputable section
namespace Quic.InitialDerive.ARM64
open Quic.Baseline Quic.InitialDerive.Registered
open Quic.TlsHash.ARM64

def platform : System → Quic.ExpandLabel.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  copyAt := copyPC
  extractAt := fun base => hmacPC (win (platform os)) base + 304
  expandAt := expandPC
  deriveAt := derivePC
  poolAt base := base+4472
  depth := 1904
  budget _ := 340 + 22000 + 2 * (8 + 48667 + 3 + (41 + 3 * 48667)) + 8
  Guest := Arm64.State
  count := count
  Trace := Trace
  entry base s := Entry (platform os) base s ∧ Grants (platform os) base s
  visible := Public
  run base s := Run (platform os) base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.InitialDerive.ARM64
