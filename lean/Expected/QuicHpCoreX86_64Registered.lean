import Expected.QuicHpCoreRegistered
import Expected.QuicHpCoreX86Outcome

noncomputable section
namespace Quic.HpCore.X86_64
open Quic.Baseline Quic.HpCore.Registered
open Quic.TlsHash.X86_64

def systemOS : System → Quic.ExpandLabel.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  childAt := childPC (systemOS os)
  depth := 1616
  budget := aesLimit + 37
  Guest := X86.Cpu × Crypto.Baseline.Authority
  Trace := Trace
  entry base s := Entry (systemOS os) base s.1 ∧ Grants (systemOS os) base s.1 s.2
  visible a b := Public a.1 b.1
  run base s := Run (systemOS os) base s.1 s.2

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.HpCore.X86_64
