import Proofs.QuicTPWriteRISCV64Saved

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

theorem PlatformFrame.gating (f : PlatformFrame a s) (base : Address) (v : CapacityData) (n : Nat) :
    PlatformFrame a (capacityState s base v n) := by
  let u := capacityState s base v
  have g : PlatformFrame a (u 1) := ((f.next _).change .x11 _ (by
    simp [platformReg,volatileReg,ScratchRegister])).pc _
  have h : PlatformFrame a (u 2) := ((g.next _).change .x12 _ (by
    simp [platformReg,volatileReg,ScratchRegister])).pc _
  have m : PlatformFrame a (u 3) := ((h.next _).change .x10 _ (by
    simp [platformReg,volatileReg,ScratchRegister])).pc _
  match n with
  | 0 => exact f
  | 1 => exact g
  | 2 => exact h
  | 3 => exact m
  | _+4 =>
    change PlatformFrame a (put (if v.available.toNat < (wireSize v).toNat then put (capacityBefore (u 3) base 3) .nextPC
      (capacityTarget base v) else capacityBefore (u 3) base 3) .PC (capacityTarget base v))
    split
    · exact ((m.next _).next _).pc _
    · exact (m.next _).pc _

theorem Assembled.gate (h : Assembled a s t bs) (e : Loaded l a) (z : Environment a) (k : Fin 6) :
    CapacityEntry t (a.b.child .integer) (finishCapacity (finalData a k s bs)) := by
  let d := finishCapacity (finalData a k s bs)
  have f := h.frame.gating (a.b.child .integer) d
  refine ⟨h.pc,h.sp,?_,h.cap,?_,(e.live _ ((f 3).next _)).2.2.2.2.1,?_⟩
  · rw [h.dst,cursor,temp,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  · unfold capacityTarget
    split
    · exact z.even (off := 338) (by decide)
    · exact z.even (off := 284) (by decide)
  · intro i
    have ok : ∀ i : Fin 4, capacityOffset i.val < 368 ∧ capacityOffset i.val % 2 = 0 := by
      decide +kernel
    obtain ⟨_,_,_,_,zc,la⟩ := e.live _ (f i.val)
    exact ⟨z.even (ok i).2,zc,la,z.fetch (f _) (ok i).1 (ok i).2⟩

theorem PlatformFrame.publishFetch (f : PlatformFrame a s) (e : Loaded l a) (z : Environment a)
    {off : Nat} (fit : off < 368) (al : off % 2 = 0)
    (pc : s.regs.get? .PC = some (linkedAddress (a.b.child .integer) off)) :
    PublishFetch s (a.b.child .integer) off :=
  let ⟨_,_,_,_,zc,la⟩ := e.live _ f
  ⟨pc,z.even al,zc,la,z.fetch f fit al⟩

theorem size_exact (d : FinishData) : wireSize (finishCapacity d) = finishSize d := by
  simp only [wireSize,finishCapacity]
  bv_omega

theorem short_test {d : FinishData} (small : d.payload.wire.length ≤ 24) :
    (finishCapacity d).available.toNat < (wireSize (finishCapacity d)).toNat ↔ finishShort d := by
  rw [size_exact,finishSize,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem Assembled.publish (h : Assembled a s t bs) (e : Loaded l a) (z : Environment a)
    (k : Fin 6) (ok : ¬finishShort (finalData a k s bs)) :
    let d := finalData a k s bs
    PublishEntry (gated t (a.b.child .integer) d) (a.b.child .integer) d.output d.header (finishSize d) := by
  let d := finalData a k s bs
  let b := a.b.child .integer
  have f : PlatformFrame a (gated t b d) := h.frame.gating _ _ _
  have w := e.localField (j := 32) (by decide) (by decide)
  obtain ⟨_,pc,size,_,_,_,reg⟩ := capacity_equal _ _ _ (h.gate e z k)
  rw [capacityTarget,if_neg (mt (short_test (d := d) h.small).mp ok)] at pc
  rw [size_exact] at size
  refine ⟨f.publishFetch e z (by decide) (by decide) pc,?_,?_,size,w.aligned,e.words _ (f.next _) _ w.write⟩
  · apply (((f.next (linkedAddress b 288)).word e w (finishSize d)).pc
      (linkedAddress b 288)).publishFetch e z (by decide) (by decide)
    exact read_put _ _ _
  · exact (reg .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.out

end Quic.TPWrite.RISCV64
