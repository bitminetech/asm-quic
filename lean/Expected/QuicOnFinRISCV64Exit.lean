import Expected.QuicOnFinRISCV64Entry

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.FinishedMac (Outside)


def Exit (p : Placement) (base : Address) (s out : RAMMachine) :=
  out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
  (∀ i < 13, savedGpr out i = savedGpr s i) ∧ out.regs.get? .x10 = some (status (pointers base s) (count p s) (view p s).byteAt) ∧
  Frame s out (writes p s) ∧
  Outside (bottom s) 2112 (view p s).byteAt (view p out).byteAt

end Quic.OnFin.RISCV64
