import Expected.QuicRandomRegistered
import Expected.QuicRandomX86Outcome
import Expected.QuicTlsHashX86_64Registered

noncomputable section
namespace Quic.Random.X86_64
open Quic.Baseline Quic.Random.Registered
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

def win : System → Bool
  | .windows => true
  | _ => false

def registered (os : System) : Model where
  profile := os.profile
  wrapper := text (win os)
  sha := (Quic.TlsHash.X86_64.registered os).sha
  copy := Quic.Copy.X86_64.image
  copyAt := copyPC
  destination := (shaPC (win os))
  depth := 712
  overhead := 19
  perBlock := 20 + 48 + 36 + 5 + Native.steps 40
  Guest := X86.Cpu
  Trace := List Event × List Round × List Event
  entry := Entry (win os)
  visible := Public
  run base s t := Run (win os) base s t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.Random.X86_64
