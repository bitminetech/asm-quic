import Expected.QuicInitialInstallRegistered
import Expected.QuicInitialInstallX86Outcome

noncomputable section
namespace Quic.InitialInstall.X86_64
open Quic.Baseline Quic.InitialInstall.Registered
open Quic.TlsHash.X86_64

def platform : System → Quic.ExpandLabel.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  childAt := childPC
  copyAt := copyPC
  depth := 2144
  budget _ := 10 + 784192 + 18 + 52 + 18 + 52 + 12
  Guest := X86.Cpu
  count := count
  Trace := Trace
  entry base s := Entry (platform os) base s ∧ Grants (platform os) base s ∧ CopyCode base s
  visible := Public
  run base s := Run (platform os) base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.InitialInstall.X86_64
