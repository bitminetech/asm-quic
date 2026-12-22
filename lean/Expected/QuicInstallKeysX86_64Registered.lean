import Expected.QuicInstallKeysRegistered
import Expected.QuicInstallKeysX86Outcome

noncomputable section
namespace Quic.InstallKeys.X86_64
open Quic.Baseline Quic.InstallKeys.Registered
open Quic.ExpandLabel.X86_64 (OS)

def registered (os : OS) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  poolAt := fun b => childPC b+4230
  deriveAt := childPC
  depth := 1632
  budget := 30 + 2 * (42 + 3 * 95246)
  Guest := X86.Cpu
  Trace := Trace
  entry base s := Entry base s ∧ Grants os base s
  visible := Public
  run base s := Run os base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.InstallKeys.X86_64
