import Expected.QuicMessageHashRegistered
import Expected.QuicMessageHashX86Outcome

noncomputable section
namespace Quic.MessageHash.X86_64
open Quic.Baseline Quic.MessageHash.Registered
open Quic.TlsHash.X86_64

def registered (os : System) : Model where
  child := Quic.TlsHash.X86_64.registered os
  destination := hashPC
  depth := 712
  budget n := 64 + (18 + Native.steps n)
  Guest := X86.Cpu
  Trace := Trace
  entry base := Entry (relocation os) base
  visible := Public
  count := count
  run base := Run (relocation os) base

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.MessageHash.X86_64
