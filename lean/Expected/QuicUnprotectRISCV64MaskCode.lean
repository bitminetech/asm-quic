import Expected.QuicUnprotectRISCV64Route
import Expected.QuicMaskHeaderRISCV64

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}




open Quic.MaskHeader.RISCV64 (Context StableAccess input nextHalf)

def maskContext (p : Placement) (base : Address) (s t : RAMMachine)
    (upper : BitVec 16) (status : Address) (mode : SATPMode) : Context :=
  ⟨t,view p t,(fun i => ∀ j < 8, i ≠ (offset (p.physical (pointers s).hp.sample) j).toNat),maskPC base,(pointers s).hp.sample,
    atByte (pointers s).hp.sample 8,(pointers s).hp.mask,p.physical (pointers s).hp.sample,
    offset base 276,stack s,upper,status,mode⟩

structure Access (c : Context) : Prop where
  platform : StableAccess c
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  write : OrdinaryWordWrite c.initial c.window c.physical
  fetchAt : ∀ i ∈ Quic.MaskHeader.RISCV64.sites,
    InitialFetchGranules c.mapping c.initial (c.base + BitVec.ofNat 64 i)
      (Quic.MaskHeader.RISCV64.halfword i) (nextHalf c i)

structure MaskCode (p : Placement) (base : Address) (s : RAMMachine) : Prop where
  bound : (maskPC base).toNat+56 ≤ 2^64
  clear : ∀ a, within (maskPC base) 56 a → ¬within (pointers s).hp.sample 8 a
  physical : (p.physical (pointers s).hp.sample).toNat+8 ≤ 2^64
  access : ∀ t, Frame s t (writes p s) → ∀ status mode,
    t.regs.get? .mstatus = some status → (translationMode .User).run t = .ok mode t →
    ∃ upper, Access (maskContext p base s t upper status mode)

end Quic.Unprotect.RISCV64
