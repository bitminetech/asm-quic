import Expected.QuicExpandLabelRegistered
import Expected.QuicExpandLabelX86Outcome
import Models.AsmCrypto.HKDFSHA256Image

noncomputable section
namespace Quic.ExpandLabel.X86_64
open Quic.Baseline Quic.ExpandLabel.Registered
open Quic.TlsHash.X86_64

def registered (os : OS) : Model where
  profile := os.profile
  wrapper := fetchImage os.profile
  copyAt := copyPC
  hmacAt := (hmacPC (win os))
  expandAt := fun b => (hmacPC (win os)) b + BitVec.ofInt 64 Crypto.HKDFSHA256.X86_64.expand.offset
  shaAt := fun b => (hmacPC (win os)) b + BitVec.ofInt 64 Crypto.HMACSHA256.X86_64.sha256Offset
  depth := 1440
  Guest := X86.Cpu
  Trace := Trace
  entry := Entry os
  visible := Public
  run := Executes os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.ExpandLabel.X86_64
