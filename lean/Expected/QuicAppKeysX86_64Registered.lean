import Expected.QuicAppKeysRegistered
import Expected.QuicAppKeysX86Outcome

noncomputable section
namespace Quic.AppKeys.X86_64
open Quic.Baseline Quic.AppKeys.Registered
open Quic.TlsHash.X86_64

def platform : System → Quic.ExpandLabel.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  trafficAt := fun b => b+18312
  secretAt := secretPC
  installAt := installPC
  nextAt := nextPC
  depth := 1808
  budget n := 30 + 2 * (29 + (18 + Native.steps n) + 95246) + (30 + 2 * (42 + 3 * 95246)) + (33 + 95246 + (42 + 3 * 95246))
  Guest := X86.Cpu
  count := count
  Trace := Trace
  entry base s := Entry base s ∧ Grants (platform os) (relocation os) base s
  visible := Public
  run base s := Run (platform os) (relocation os) base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.AppKeys.X86_64
