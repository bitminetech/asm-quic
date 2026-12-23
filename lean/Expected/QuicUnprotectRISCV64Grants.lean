import Expected.QuicHpCoreRISCV64Outcome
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

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}



def Available (p : Placement) (s t : RAMMachine) :=
  Frame s t (writes p s) ∧ stackPointer t = stack s ∧
  Quic.HpCore.RISCV64.pointers t = (pointers s).hp

structure ChildResources (p : Placement) (base : Address) (s : RAMMachine) : Prop where
  extent : base.toNat + 122 ≤ 2^64
  loaded : ∀ i, i < 122 → (view p s).byteAt (offset base i) = (Quic.HpCore.Registered.fetchImage .linuxRV)[i]!.toBitVec
  code : ∀ i, i < 122 → ¬ Quic.HpCore.RISCV64.writes p s (p.physical (offset base i)).toNat
  contiguous : ∀ a n, Quic.HpCore.RISCV64.writeAt p s a n → ∀ i < n,
    p.physical (offset a i) = offset (p.physical a) i
  controls : ∀ t, Frame s t (Quic.HpCore.RISCV64.writes p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (Quic.HpCore.RISCV64.writes p s) → ∀ i n, (n = 2 ∨ n = 4) → i+n ≤ 122 →
    OrdinaryRead (view p t) t (offset base i) n (.InstructionFetch ())
  readProfile : ∀ t, Frame s t (Quic.HpCore.RISCV64.writes p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  reads : ∀ t, Frame s t (Quic.HpCore.RISCV64.writes p s) → ∀ a n, Quic.HpCore.RISCV64.readAt p s a n →
    OrdinaryRead (view p t) t a n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  stores : ∀ t, Frame s t (Quic.HpCore.RISCV64.writes p s) → ∀ a n, Quic.HpCore.RISCV64.writeAt p s a n → StoreGrant t a (p.physical a) n

structure Grants (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) : Prop where
  resources : ∀ t, Available p s t →
    ChildResources p (childPC base) t ∧ Quic.HpCore.RISCV64.Grants p (childPC base) t perm

end Quic.Unprotect.RISCV64
