import Proofs.QuicTPWriteRISCV64Restore

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
variable {bs : List (BitVec 8)}

theorem Assembled.success (h : Assembled a s t bs) (e : Loaded l a) (z : Environment a)
    (k : Fin 6) (ok : ¬finishShort (finalData a k s bs)) (live : Staged a t bs) :
    let u := finishCopy t (a.b.child .integer) (finalData a k s bs)
    PublishFetch u (a.b.child .integer) 336 ∧ RestoreReady a s (successStatus u (a.b.child .integer)) := by
  let d := finalData a k s bs
  let b := a.b.child .integer
  let u := finishCopy t b d
  obtain ⟨start,sp,spill⟩ := h.published e z k ok live
  have f : PlatformFrame a u := start.finish e z (h.area e k)
  obtain ⟨_,_,_,pc,reg,mem,_⟩ := copy_equal _ _ _ _ (start.entry e z (h.area e k))
  have fetch := f.publishFetch e z (off := 336) (by decide) (by decide) pc
  obtain ⟨_,target,_,same,kept⟩ := success_status_equal _ _ fetch
  refine ⟨fetch,⟨((f.next _).change .x10 _ (by simp [platformReg,volatileReg,ScratchRegister])).pc _,
    ?_,target,?_⟩⟩
  · exact (kept .x2 (by decide) (by decide) (by decide)).trans
      ((reg .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans sp)
  · intro i hi j hj
    rw [same]
    refine Eq.trans (mem _ ?_) (spill i hi j hj)
    intro m hm
    change m < bs.length at hm
    change _ ≠ (a.physical (field .linuxRV a.b 32 + 8 + BitVec.ofNat 64 m)).toNat
    rw [field_payload]
    have := h.small
    exact e.fieldSlot (by omega) (by omega) (by decide)

theorem Assembled.restoreReady (h : Assembled a s t bs) (e : Loaded l a) (z : Environment a)
    (k : Fin 6) (live : Staged a t bs) :
    RestoreReady a s (finishRestore t (a.b.child .integer) (finalData a k s bs)) := by
  let d := finalData a k s bs
  let b := a.b.child .integer
  have ready : RestoreReady a s (finishRestore t b d) := by
    unfold finishRestore
    split
    next short =>
      obtain ⟨_,pc,_,_,_,mem,reg⟩ := capacity_equal _ _ _ (h.gate e z k)
      rw [capacityTarget,if_pos ((short_test (d := d) h.small).mpr short)] at pc
      refine ⟨h.frame.gating _ _ _,(reg .x2 (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans h.sp,pc,?_⟩
      intro i hi j hj
      rw [gated,mem]
      exact h.spilled _ hi _ hj
    next fits => exact (h.success e z k fits live).2
  exact ready

theorem Assembled.finish (h : Assembled a s t bs) (e : Loaded l a) (z : Environment a)
    (pre : Prepared a k key v s) (live : Staged a t bs) :
    FinishEntry t (a.b.child .integer) (finalData a k s bs) := by
  let d := finalData a k s bs
  let b := a.b.child .integer
  have area := h.area e k
  refine ⟨h.gate e z k,h.small,rfl,rfl,h.publish e z k,fun ok =>
    (h.published e z k ok live).1.entry e z area,area.represented,area.injective e,
    h.splitOutput e k,fun ok => (h.success e z k ok live).1,?_⟩
  exact (h.restoreReady e z k live).restore e z pre

end Quic.TPWrite.RISCV64
