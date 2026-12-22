import Expected.QuicDeriveKeysRegistered
import Expected.QuicDeriveKeysARM64Outcome

noncomputable section
namespace Quic.DeriveKeys.ARM64
open Quic.Baseline Quic.DeriveKeys.Registered
open Quic.ExpandLabel.ARM64 (OS)

def registered (os : OS) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  poolAt := fun b => b+4782
  expandAt := expandPC
  depth := 1504
  budget := 41 + 3 * 48667
  Guest := Arm64.State
  Trace := Trace
  entry base s := Entry base s ∧ Grants os base s
  visible := Public
  run base s := Run os base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.DeriveKeys.ARM64
