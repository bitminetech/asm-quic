import Expected.QuicInitialInstallRegistered
import Expected.QuicInitialInstallARM64Outcome

noncomputable section
namespace Quic.InitialInstall.ARM64
open Quic.Baseline Quic.InitialInstall.Registered
open Quic.TlsHash.ARM64

def platform : System → Quic.ExpandLabel.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  childAt := childPC
  copyAt := copyPC
  depth := 2112
  budget _ := 11 + 411788 + 16 + 294 + 15 + 294 + 13
  Guest := Arm64.State
  count := count
  Trace := Trace
  entry base s := Entry (platform os) base s ∧ Grants (platform os) base s ∧ CopyCode base s
  visible := Public
  run base s := Run (platform os) base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.InitialInstall.ARM64
