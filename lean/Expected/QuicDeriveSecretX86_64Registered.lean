import Expected.QuicDeriveSecretRegistered
import Expected.QuicDeriveSecretX86Outcome

noncomputable section
namespace Quic.DeriveSecret.X86_64
open Quic.Baseline Quic.DeriveSecret.Registered
open Quic.TlsHash.X86_64

def platform : System → Quic.ExpandLabel.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  hashAt := hashPC
  expandAt := expandPC
  shaAt := fun b => shaPC (relocation os) b
  depth := 1536
  budget n := 29 + (18 + Native.steps n) + 95246
  Guest := X86.Cpu
  count := count
  Trace := Trace
  entry base s := Entry (relocation os) base s ∧ Grants (platform os) base s
  visible := Public
  run base s := Run (platform os) (relocation os) base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.DeriveSecret.X86_64
