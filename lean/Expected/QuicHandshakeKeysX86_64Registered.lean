import Expected.QuicHandshakeKeysRegistered
import Expected.QuicHandshakeKeysX86Outcome

noncomputable section
namespace Quic.HandshakeKeys.X86_64
open Quic.Baseline Quic.HandshakeKeys.Registered
open Quic.TlsHash.X86_64

def platform : System → Quic.ExpandLabel.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  saltAt := fun b => b+18352
  secretAt := secretPC
  installAt := installPC
  expandAt := expandPC
  extractAt := extractPC
  depth := 1728
  budget n := 45 + 2 * 21259 + 2 * (29 + (18 + Native.steps n) + 95246) + (30 + 2 * (42 + 3 * 95246)) + 95246
  Guest := X86.Cpu
  count := count
  Trace := Trace
  entry base s := Entry base s ∧ Grants (platform os) (relocation os) base s
  visible := Public
  run base s := Run (platform os) (relocation os) base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.HandshakeKeys.X86_64
