import Expected.QuicKeyUpdateX86_64Registered
import Expected.QuicMaybeKeyUpdateRegistered
import Expected.QuicMaybeKeyUpdateX86Outcome

noncomputable section
namespace Quic.MaybeKeyUpdate.X86_64
open Quic.Baseline Quic.MaybeKeyUpdate.Registered
open Quic.ExpandLabel.X86_64 (OS)

def registered (os : OS) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  rotation := Quic.KeyUpdate.X86_64.registered os
  updateAt := updatePC
  timerAt := timerPC
  depth := 1872
  budget := 83 + 305 + 2 * 95246 + (42 + 3 * 95246) + (33 + 95246 + (42 + 3 * 95246))
  Guest := X86.Cpu
  Trace := Trace
  entry base s := Entry os base s
  visible := Public
  run base s := Run os base s

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.MaybeKeyUpdate.X86_64
