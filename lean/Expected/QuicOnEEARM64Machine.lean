import Expected.QuicOnEEMachine
import Expected.QuicOnEEARM64Admitted
import Expected.QuicOnEEARM64ABI

noncomputable section
namespace Quic.OnEE.ARM64
open Quic.Baseline (Equal)
open Quic.OnEE.Registered
open Arm64

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.Rd16.ARM64.LinuxExpected ∧ Quic.AlpnLibp2p.ARM64.LinuxExpected ∧
      Quic.TPRead.ARM64.LinuxExpected
  | .windows => Quic.Rd16.ARM64.WindowsExpected ∧ Quic.AlpnLibp2p.ARM64.WindowsExpected ∧
      Quic.TPRead.ARM64.WindowsExpected
  | .macos => Quic.Rd16.ARM64.MacosExpected ∧ Quic.AlpnLibp2p.ARM64.MacosExpected ∧
      Quic.TPRead.ARM64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Invocation os × ReaderPlan os.profile
  CPU := Arm64.State
  buffers a := a.1.b
  plan a := a.2
  initial a := a.1.initial
  memory _ s := bytes s.mem
  loaded l a := Admitted l a.1 a.2
  returned a := First engine os.profile a.1.b (children a.1 a.2) a.1.initial
  checked a es := Route engine os.profile a.1.b (children a.1 a.2) es a.1.initial
  status s := some (reg s 0)
  abi a := restores a.1
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.OnEE.ARM64
