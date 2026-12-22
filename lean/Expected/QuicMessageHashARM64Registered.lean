import Expected.QuicMessageHashRegistered
import Expected.QuicMessageHashARM64Outcome

noncomputable section
namespace Quic.MessageHash.ARM64
open Quic.Baseline Quic.MessageHash.Registered
open Quic.TlsHash.ARM64

def registered (os : System) : Model where
  child := Quic.TlsHash.ARM64.registered os
  destination := hashPC
  depth := 624
  budget n := 62 + (17 + Native.budget n)
  Guest := Arm64.State
  Trace := Trace
  entry base := Entry base (relocation os)
  visible := Public
  count := count
  run base := Run base (relocation os)

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.MessageHash.ARM64
