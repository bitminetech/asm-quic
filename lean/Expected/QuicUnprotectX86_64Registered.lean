import Expected.QuicUnprotectRegistered
import Expected.QuicUnprotectX86Outcome

noncomputable section
namespace Quic.Unprotect.X86_64
open Quic.Baseline Quic.Unprotect.Registered
open Quic.TlsHash.X86_64

def systemOS : System → Quic.ExpandLabel.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  childAt := childPC
  copyAt := copyPC
  maskAt := maskPC
  depth := 1736
  budget := 4000500
  Guest := X86.Cpu × Crypto.Baseline.Authority
  Trace := Trace
  entry base s := Allowed (systemOS os) base s.1 s.2
  visible a b := Public a.1 b.1
  run base s log := Run (systemOS os) base s.1 s.2 log ∧ steps log ≤ 4000500

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.Unprotect.X86_64
