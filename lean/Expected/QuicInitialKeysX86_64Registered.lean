import Expected.QuicInitialKeysRegistered
import Expected.QuicInitialKeysX86Outcome

noncomputable section
namespace Quic.InitialKeys.X86_64
open Quic.Baseline Quic.InitialKeys.Registered
open Quic.TlsHash.X86_64

def platform : System → Quic.ExpandLabel.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  childAt := childPC
  depth := 2032
  budget n := if n ≤ 20 then 25 + 784192 else 21
  Guest := X86.Cpu
  count := count
  Trace := Trace
  entry base s := Entry (platform os) base s ∧ Grants (platform os) base s
  visible := Public
  run base s := Run (platform os) base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.InitialKeys.X86_64
