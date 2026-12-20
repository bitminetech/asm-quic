import Expected.QuicTPReadX86Environment

noncomputable section
namespace Quic.TPRead.X86_64
open Quic.Baseline (Equal)
open Quic.TPRead.Registered
open X86

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.Vget.X86_64.LinuxExpected ∧ Quic.CidIs.X86_64.LinuxEqual ∧
      Quic.Copy.X86_64.LinuxExpected
  | .windows => Quic.Vget.X86_64.WindowsExpected ∧ Quic.CidIs.X86_64.WindowsEqual ∧
      Quic.Copy.X86_64.WindowsExpected
  | .macos => Quic.Vget.X86_64.MacosExpected ∧ Quic.CidIs.X86_64.MacosEqual ∧
      Quic.Copy.X86_64.MacosExpected

def children {os : OS} (a : Invocation os) :=
  decodedChildren a (cidChildren a (copyChildren a))

def registered (os : OS) : Machine os.profile where
  Guest := Invocation os
  CPU := Cpu
  buffers a := a.b
  initial a := a.initial
  memory _ s := bytes s.mem
  loaded := Admitted
  returned a := First engine os.profile a.b (children a) a.initial
  checked a es := Route engine os.profile a.b (children a) es a.initial
  status s := some s.regs.rax
  abi := restores
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.TPRead.X86_64
