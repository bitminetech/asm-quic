import Expected.QuicOnClientHelloMachine
import Expected.QuicOnClientHelloRISCV64Admitted
import Expected.QuicOnClientHelloRISCV64ABI

noncomputable section
namespace Quic.OnClientHello.RISCV64
open Quic.Baseline (Equal)
open Quic.OnClientHello.Registered
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedBytesView)

def contracts : Prop :=
  Quic.Rd16.RISCV64.LinuxExpected ∧ Quic.Rd8.RISCV64.LinuxExpected ∧
      Quic.AlpnLibp2p.RISCV64.LinuxExpected ∧ Quic.SigalgsOk.RISCV64.LinuxExpected ∧
      Quic.TPRead.RISCV64.LinuxExpected

def registered : Machine .linuxRV where
  Guest := Invocation × ReaderPlan .linuxRV
  CPU := RAMMachine
  buffers a := a.1.b
  plan a := a.2
  initial a := a.1.initial
  memory a := mappedBytesView a.1.physical
  loaded l a := Admitted l a.1 a.2
  returned a := First engine .linuxRV a.1.b (children a.1 a.2) a.1.initial
  checked a es := Route engine .linuxRV a.1.b (children a.1 a.2) es a.1.initial
  status s := s.regs.get? .x10
  abi a := restores a.1
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.OnClientHello.RISCV64
