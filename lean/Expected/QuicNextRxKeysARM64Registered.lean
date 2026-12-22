import Expected.QuicNextRxKeysRegistered
import Expected.QuicNextRxKeysARM64Outcome

noncomputable section
namespace Quic.NextRxKeys.ARM64
open Quic.Baseline Quic.NextRxKeys.Registered
open Quic.ExpandLabel.ARM64 (OS)

def registered (os : OS) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  poolAt := fun b => childPC b+4782
  deriveAt := childPC
  updateAt := fun b => b+17343
  expandAt := expandPC
  depth := 1680
  budget := 35 + 48667 + (41 + 3 * 48667)
  Guest := Arm64.State
  Trace := Trace
  entry base s := Entry base s ∧ Grants os base s
  visible := Public
  run base s := Run os base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.NextRxKeys.ARM64
