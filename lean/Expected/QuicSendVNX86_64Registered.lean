import Expected.QuicSendVNRegistered
import Expected.QuicSendVNX86Log
import Expected.QuicTlsHashX86_64Registered

noncomputable section
namespace Quic.SendVN.X86_64
open Quic.Baseline Quic.SendVN.Registered
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

def system : OS → System
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def registered (os : OS) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  sha := (Quic.TlsHash.X86_64.registered (system os)).sha
  copy := Quic.Copy.X86_64.image
  copyAt := copyPC
  destination := (shaPC os)
  depth := 856
  randomAt := randomPC
  actionAt := actionPC
  actionCode := Quic.Action.Registered.imageX86
  hashSteps := Native.steps
  Guest := X86.Cpu
  Trace := List Event × List Quic.Action.Registered.InstructionEvent × ResultLog
  entry := Entry os
  visible := Public
  run base s t := Run os base s t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.SendVN.X86_64
