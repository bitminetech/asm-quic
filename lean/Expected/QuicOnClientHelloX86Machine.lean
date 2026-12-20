import Expected.QuicOnClientHelloMachine
import Expected.QuicOnClientHelloX86Admitted
import Expected.QuicOnClientHelloX86ABI

noncomputable section
namespace Quic.OnClientHello.X86_64
open Quic.Baseline (Equal)
open Quic.OnClientHello.Registered
open X86

def contracts (os : OS) : Prop :=
  match os with
  | .linux => Quic.Rd16.X86_64.LinuxExpected ∧ Quic.Rd8.X86_64.LinuxExpected ∧
      Quic.AlpnLibp2p.X86_64.LinuxExpected ∧ Quic.SigalgsOk.X86_64.LinuxExpected ∧
      Quic.TPRead.X86_64.LinuxExpected
  | .windows => Quic.Rd16.X86_64.WindowsExpected ∧ Quic.Rd8.X86_64.WindowsExpected ∧
      Quic.AlpnLibp2p.X86_64.WindowsExpected ∧ Quic.SigalgsOk.X86_64.WindowsExpected ∧
      Quic.TPRead.X86_64.WindowsExpected
  | .macos => Quic.Rd16.X86_64.MacosExpected ∧ Quic.Rd8.X86_64.MacosExpected ∧
      Quic.AlpnLibp2p.X86_64.MacosExpected ∧ Quic.SigalgsOk.X86_64.MacosExpected ∧
      Quic.TPRead.X86_64.MacosExpected

def registered (os : OS) : Machine os.profile where
  Guest := Invocation os × ReaderPlan os.profile
  CPU := Cpu
  buffers a := a.1.b
  plan a := a.2
  initial a := a.1.initial
  memory _ s := bytes s.mem
  loaded l a := Admitted l a.1 a.2
  returned a := First engine os.profile a.1.b (children a.1 a.2) a.1.initial
  checked a es := Route engine os.profile a.1.b (children a.1 a.2) es a.1.initial
  status s := some s.regs.rax
  abi a := restores a.1
  callees := contracts os

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.OnClientHello.X86_64
