import Expected.QuicInstallKeysRegistered
import Expected.QuicInstallKeysARM64Outcome

noncomputable section
namespace Quic.InstallKeys.ARM64
open Quic.Baseline Quic.InstallKeys.Registered
open Quic.ExpandLabel.ARM64 (OS)

def registered (os : OS) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  poolAt := fun b => childPC b+4782
  deriveAt := childPC
  depth := 1600
  budget := 30 + 2 * (41 + 3 * 48667)
  Guest := Arm64.State
  Trace := Trace
  entry base s := Entry base s ∧ Grants os base s
  visible := Public
  run base s := Run os base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.InstallKeys.ARM64
