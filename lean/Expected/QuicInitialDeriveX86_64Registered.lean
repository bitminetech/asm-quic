import Expected.QuicInitialDeriveRegistered
import Expected.QuicInitialDeriveX86Outcome

noncomputable section
namespace Quic.InitialDerive.X86_64
open Quic.Baseline Quic.InitialDerive.Registered
open Quic.TlsHash.X86_64

def platform : System → Quic.ExpandLabel.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  copyAt := copyPC
  extractAt := extractPC (win (platform os))
  expandAt := expandPC
  deriveAt := derivePC
  poolAt base := base+3952
  depth := 1936
  budget _ := 110 + 22000 + 2 * (8 + 95246 + 3 + (42 + 3 * 95246)) + 8
  Guest := X86.Cpu
  count := count
  Trace := Trace
  entry base s := Entry (platform os) base s ∧ Grants (platform os) base s
  visible := Public
  run base s := Run (platform os) base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.InitialDerive.X86_64
