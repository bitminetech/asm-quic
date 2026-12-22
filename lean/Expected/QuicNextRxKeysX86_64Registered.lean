import Expected.QuicNextRxKeysRegistered
import Expected.QuicNextRxKeysX86Outcome

noncomputable section
namespace Quic.NextRxKeys.X86_64
open Quic.Baseline Quic.NextRxKeys.Registered
open Quic.ExpandLabel.X86_64 (OS)

def registered (os : OS) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  poolAt := fun b => childPC b+4230
  deriveAt := childPC
  updateAt := fun b => b+18111
  expandAt := expandPC
  depth := 1712
  budget := 33 + 95246 + (42 + 3 * 95246)
  Guest := X86.Cpu
  Trace := Trace
  entry base s := Entry base s ∧ Grants os base s
  visible := Public
  run base s := Run os base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.NextRxKeys.X86_64
