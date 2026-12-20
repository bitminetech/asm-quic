import Expected.QuicTPReadARM64Environment

noncomputable section
namespace Quic.TPRead.ARM64
open Quic.Baseline (Equal)
open Quic.TPRead.Registered
open Arm64

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.Vget.ARM64.LinuxExpected ∧ Quic.CidIs.ARM64.LinuxEqual
  | .windows => Quic.Vget.ARM64.WindowsExpected ∧ Quic.CidIs.ARM64.WindowsEqual
  | .macos => Quic.Vget.ARM64.MacosExpected ∧ Quic.CidIs.ARM64.MacosEqual

def children {os : OS} (a : Invocation os) :=
  decodedChildren a (cidChildren a (copyChildren a))

def registered (os : OS) : Machine os.profile where
  Guest := Invocation os
  CPU := Arm64.State
  buffers a := a.b
  initial a := a.initial
  memory _ s := bytes s.mem
  loaded := Admitted
  returned a := First engine os.profile a.b (children a) a.initial
  checked a es := Route engine os.profile a.b (children a) es a.initial
  status s := some (reg s 0)
  abi := restores
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.TPRead.ARM64
