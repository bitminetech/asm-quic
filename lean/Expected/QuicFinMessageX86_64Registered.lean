import Expected.QuicFinMessageRegistered
import Expected.QuicFinMessageX86Outcome

noncomputable section
namespace Quic.FinMessage.X86_64
open Quic.Baseline Quic.FinMessage.Registered
open Quic.TlsHash.X86_64

def platform : System → Quic.ExpandLabel.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : System) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  macAt := macPC
  depth := 1920
  budget n := 24 + 24 + 95246 + 2 + (18 + Native.steps n) + 12 + 36 + 9 + 21023 + 8
  Guest := X86.Cpu
  count := count
  Trace := Trace
  entry base s := Entry (platform os) base s ∧ Supply (platform os) (relocation os) base s
  visible := Public
  run base s := Run (platform os) (relocation os) base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.FinMessage.X86_64
