import Expected.QuicReseedRegistered
import Expected.QuicReseedX86Outcome
import Expected.QuicTlsHashX86_64Registered

noncomputable section
namespace Quic.Reseed.X86_64
open Quic.Baseline Quic.Reseed.Registered
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

def win : System → Bool
  | .windows => true
  | _ => false

def registered (os : System) : Model where
  profile := os.profile
  wrapper := text (win os)
  sha := (Quic.TlsHash.X86_64.registered os).sha
  destination := (shaPC (win os))
  depth := 696
  budget := 37 + Native.steps 64
  Guest := X86.Cpu
  Trace := List Event × List Crypto.X86_64.Event × List Event
  entry := Entry (win os)
  visible := Public
  run base s t := Run (win os) base s t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.Reseed.X86_64
