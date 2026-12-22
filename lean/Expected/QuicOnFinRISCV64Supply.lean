import Expected.QuicOnFinRISCV64Entry
import Expected.QuicFinMessageRISCV64Supply
import Expected.QuicEqualRISCV64Call

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.FinishedMac (Outside)


def compareKey (base : Address) (s : RAMMachine) : Quic.Equal.Registered.Public :=
  ⟨equalPC base,offset (stack s) 144,offset (stack s) 112,offset (stack s) 176,
    offset (stack s) 184,stack s,offset base 130,32⟩

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  mac : ∀ t, Frame s t (writes p s) → stackPointer t = stack s →
    Quic.FinishedMac.RISCV64.pointers (macPC base) t =
      child (pointers base s) (offset (stack s) 112) (offset (bottom s) 1656) (offset (bottom s) 1712) →
    Outside (bottom s) 2112 (view p s).byteAt (view p t).byteAt →
    Quic.FinishedMac.RISCV64.Resources p (macPC base) t perm ∧
    Quic.FinishedMac.RISCV64.Grants p (macPC base) t perm

  compare : ∀ t, Frame s t (writes p s) →
    ∃ footprint, Quic.Equal.RISCV64.Grant (compareKey base s) (view p t) p.physical footprint t

end Quic.OnFin.RISCV64
