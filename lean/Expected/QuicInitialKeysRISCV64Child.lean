import Expected.QuicInitialDeriveRISCV64Outcome
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)


def RunTo (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) (log : Trace) :=
  ∃ a b c, Start p base s perm log.front a ∧
    SideRun p base a b perm log.client ∧ SideRun p base b c perm log.server ∧
    Path base c log.restore out ∧ log.restore.length = 15 ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, savedGpr out i = savedGpr s i) ∧ out.regs.get? .x10 = some (dst s+96) ∧
    Frame s out (writes p s) ∧
    Post (bottom s) 2048 (pointers base s) (count p s) (view p s).byteAt (view p out).byteAt

end Quic.InitialDerive.RISCV64
