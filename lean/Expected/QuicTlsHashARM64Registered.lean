import Expected.QuicTlsHashRegistered
import Expected.QuicTlsHashARM64Native

noncomputable section
namespace Quic.TlsHash.ARM64
open Quic.Baseline Quic.TlsHash.Registered

inductive System where
  | linux | windows | macos

def System.profile : System → Quic.Put24.Contract.Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def relocation : System → Address
  | .windows => -0xcb94
  | _ => 0xdbac

def registered (os : System) : Model where
  profile := os.profile
  wrapper := (Native.wrapper 0 (relocation os)).code.map UInt8.ofBitVec
  sha := (Crypto.ARM64.Imported.program 0).code.map UInt8.ofBitVec
  destination base := Native.target base (relocation os)
  depth := 512
  budget n := 17 + Native.budget n
  Guest := Arm64.State
  Trace := List Observation × List Crypto.ARM64.Imported.InstructionObservation × List Observation
  entry base := Native.Entry base (relocation os)
  visible := Native.Public
  count := Native.countAt
  run base s t := Native.Run base (relocation os) s t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.TlsHash.ARM64
