import Expected.QuicUnprotectRISCV64Entry

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.Unprotect.Registered

def Returned (p : Placement) (s out : RAMMachine) (status : Address) :=
  out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
  (∀ i < 13, savedGpr out i = savedGpr s i) ∧ Frame s out (writes p s) ∧
  out.regs.get? .x10 = some status ∧ Post (bottom s) 1824 (pointers s) (view p s).byteAt (view p out).byteAt status

end Quic.Unprotect.RISCV64
