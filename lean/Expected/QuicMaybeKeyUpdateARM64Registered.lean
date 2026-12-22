import Expected.QuicKeyUpdateARM64Registered
import Expected.QuicMaybeKeyUpdateRegistered
import Expected.QuicMaybeKeyUpdateARM64Outcome

noncomputable section
namespace Quic.MaybeKeyUpdate.ARM64
open Quic.Baseline Quic.MaybeKeyUpdate.Registered
open Quic.ExpandLabel.ARM64 (OS)

def registered (os : OS) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  rotation := Quic.KeyUpdate.ARM64.registered os
  updateAt := updatePC
  timerAt := timerPC
  depth := 1920
  budget := 102 + 260 + 2 * 48667 + (41 + 3 * 48667) + (35 + 48667 + (41 + 3 * 48667))
  Guest := Arm64.State
  Trace := Trace
  entry base s := Entry base s ∧ Grants os base s
  visible := Public
  run base s := Run os base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.MaybeKeyUpdate.ARM64
