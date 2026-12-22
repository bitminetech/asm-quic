import Expected.QuicTlsHashRegistered
import Expected.QuicTlsHashX86_64Native

noncomputable section
namespace Quic.TlsHash.X86_64
open Quic.Baseline Quic.TlsHash.Registered

inductive System where
  | linux | windows | macos

def System.profile : System → Quic.Put24.Contract.Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def relocation : System → LinkProfile
  | .windows => .currentWindows
  | _ => .currentUnix

def registered (os : System) : Model where
  profile := os.profile
  wrapper := image (relocation os)
  sha := Crypto.X86_64.image.toList
  destination := target (relocation os)
  depth := 600
  budget n := 18 + Native.steps n
  Guest := X86.Cpu
  Trace := List Observation × List Crypto.X86_64.Event × List Observation
  entry := Native.Entry (relocation os)
  visible := Native.Public
  count := Native.countAt
  run base s t := ∃ out, Native.Run (relocation os) base s out t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.TlsHash.X86_64
