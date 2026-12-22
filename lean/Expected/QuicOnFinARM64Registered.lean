import Expected.QuicOnFinRegistered
import Expected.QuicOnFinARM64Outcome

noncomputable section
namespace Quic.OnFin.ARM64
open Quic.Baseline Quic.OnFin.Registered
open Quic.TlsHash.ARM64

def platform : System → Quic.ExpandLabel.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  macAt := macPC
  equalAt := equalPC
  depth := 1968
  budget n := 411 + 35 + 48667 + 2 + (17 + Native.budget n) + 11 + 30 + 9 + 21741 + 8
  Guest := Arm64.State
  count := count
  Trace := Trace
  entry base s := Entry (platform os) base s ∧ Supply (platform os) base (relocation os) s
  visible := Public
  run base s := Run (platform os) base (relocation os) s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.OnFin.ARM64
