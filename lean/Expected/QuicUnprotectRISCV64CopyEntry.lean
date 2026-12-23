import Expected.QuicCopyRISCV64Loop
import Expected.QuicUnprotectRISCV64Entry
noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within)


def copyInput (base : Address) (s t : RAMMachine) : Quic.Copy.RISCV64.EntryInput :=
  ⟨copyPC base,(pointers s).hp.sample,(pointers s).source,offset (stack s) 112,t⟩

def CopyResources (p : Placement) (base : Address) (s : RAMMachine) :=
  (pointers s).fits → (pointers s).source.toNat % 8 = 0 →
  ∀ t, Frame s t (writes p s) → stackPointer t = stack s →
    t.regs.get? .PC = some (copyPC base) → t.regs.get? .x1 = some (offset base 92) →
    t.regs.get? .x10 = some (pointers s).hp.sample → t.regs.get? .x11 = some (pointers s).source →
    t.regs.get? .x12 = some (offset (stack s) 112) →
    mappedBytes (view p t) (offset (stack s) 112) 8 = 16 →
    let q := copyInput base s t
    Quic.Copy.RISCV64.EntryReady q (view p t) ∧
    Quic.Copy.RISCV64.LoopGrants (view p t) p.physical (q.start (view p t) p.physical) q.eight (offset base 92) ∧
    Quic.Copy.RISCV64.DestinationPlacement q (view p t) p.physical

end Quic.Unprotect.RISCV64
