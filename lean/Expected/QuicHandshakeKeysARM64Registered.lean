import Expected.QuicHandshakeKeysRegistered
import Expected.QuicHandshakeKeysARM64Outcome

noncomputable section
namespace Quic.HandshakeKeys.ARM64
open Quic.Baseline Quic.HandshakeKeys.Registered
open Quic.TlsHash.ARM64

def platform : System → Quic.ExpandLabel.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  saltAt := fun b => b+17584
  secretAt := secretPC
  installAt := installPC
  expandAt := expandPC
  extractAt := extractPC
  depth := 1696
  budget n := 44 + 2 * 21939 + 2 * (28 + (17 + Native.budget n) + 48667) + (30 + 2 * (41 + 3 * 48667)) + 48667
  Guest := Arm64.State
  count := count
  Trace := Trace
  entry base s := Entry base s ∧ Grants (platform os) base (relocation os) s
  visible := Public
  run base s := Run (platform os) base (relocation os) s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.HandshakeKeys.ARM64
