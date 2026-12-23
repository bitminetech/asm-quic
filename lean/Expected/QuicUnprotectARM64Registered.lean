import Expected.QuicUnprotectRegistered
import Expected.QuicUnprotectARM64Outcome

noncomputable section
namespace Quic.Unprotect.ARM64
open Quic.Baseline Quic.Unprotect.Registered
open Quic.TlsHash.ARM64

def systemOS : System → Quic.ExpandLabel.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  childAt := childPC
  copyAt := copyPC
  maskAt := maskPC
  depth := 1728
  budget := 4000500
  Guest := Arm64.State × Crypto.Baseline.BorrowScope
  Trace := Trace
  entry base s := Allowed (systemOS os) base s.1 s.2
  visible a b := Public a.1 b.1
  run base s log := Run (systemOS os) base s.1 s.2 log ∧ steps log ≤ 4000500

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.Unprotect.ARM64
