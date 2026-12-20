import Expected.QuicTPReadRISCV64Environment

noncomputable section
namespace Quic.TPRead.RISCV64
open Quic.Baseline (Equal)
open Quic.TPRead.Registered
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (mappedBytesView)

def contracts : Prop :=
  Quic.Vget.RISCV64.LinuxExpected ∧ Quic.CidIs.RISCV64.LinuxEqual ∧
      Quic.Copy.RISCV64.LinuxExpected

def children (a : Invocation) :=
  decodedChildren a (cidChildren a (copyChildren a))

def registered : Machine .linuxRV where
  Guest := Invocation
  CPU := RAMMachine
  buffers a := a.b
  initial a := a.initial
  memory a := mappedBytesView a.physical
  loaded := Admitted
  returned a := First engine .linuxRV a.b (children a) a.initial
  checked a es := Route engine .linuxRV a.b (children a) es a.initial
  status s := s.regs.get? .x10
  abi := restores
  callees := contracts

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.TPRead.RISCV64
