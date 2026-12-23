import Expected.QuicInitialKeysRegistered
import Expected.QuicInitialKeysARM64Outcome

noncomputable section
namespace Quic.InitialKeys.ARM64
open Quic.Baseline Quic.InitialKeys.Registered
open Quic.TlsHash.ARM64

def platform : System → Quic.ExpandLabel.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  childAt := childPC
  depth := 2000
  budget n := if n ≤ 20 then 24 + 411788 else 20
  Guest := Arm64.State
  count := count
  Trace := Trace
  entry base s := Entry (platform os) base s ∧ Grants (platform os) base s
  visible := Public
  run base s := Run (platform os) base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.InitialKeys.ARM64
