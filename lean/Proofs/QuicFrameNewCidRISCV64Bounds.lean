import Proofs.QuicFrameNewCidRISCV64Byte

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem Loaded.cap (e : Loaded load a) : a.input.q.stop < 2^64 := by
  have h := e.geometry.packetCap
  change 48 + a.input.q.stop < 2^64 at h
  omega

def nonemptyLog (p : Buffers) : List Event :=
  [⟨p.entry + 46, 4, []⟩]

theorem nonempty (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < 2^64)
    (q : Reading a xs k i s) (p25 : At (a := a) load s 46) :
    ∃ t, Runs a (nonemptyLog (buffers a)) s t ∧ Reading a xs k i t ∧
      At (a := a) load t (if a.input.q.stop ≤ i then 470 else 50) := by
  have z := q
  have h := z.fixed
  have c := h.base
  have left : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  have right : (BitVec.ofNat 64 a.input.q.stop).toNat = a.input.q.stop := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt e.cap]
  have path := one_branch e p25 (by decide) (lhs := 5) (rhs := 11) (target := 470)
    .ge 424 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) z.cursor h.stop rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : a.input.q.stop ≤ i
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨run,next⟩ := path
    refine ⟨_,?_,⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,
    h.words,
    (h.state).jump,
    (h.packet).jump,
    (h.output).jump,
    (h.stop).jump,
    (h.src).jump,
    (h.ptr).jump,
    (h.mask).jump,
    h.init.jump⟩,z.cursor.jump⟩,next⟩
    simpa only [observe,nonemptyLog,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨run,next⟩ := path
    refine ⟨_,?_,⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,
    h.words,
    (h.state).skip,
    (h.packet).skip,
    (h.output).skip,
    (h.stop).skip,
    (h.src).skip,
    (h.ptr).skip,
    (h.mask).skip,
    h.init.skip⟩,z.cursor.skip⟩,next⟩
    simpa only [observe,nonemptyLog,e.entry,e.width] using run
def moreTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 84, 4, []⟩]

theorem moreTest (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    {v : Address} {endAt : Nat} (cap : endAt < 2^64) (hi : i < 2^64)
    (q : Accumulating a xs k i endAt v s) (p36 : At (a := a) load s 84) :
    ∃ t, Runs a (moreTestLog (buffers a)) s t ∧ Accumulating a xs k i endAt v t ∧
      At (a := a) load t (if endAt ≤ i then 106 else 88) := by
  have z := q.partialValue.reading
  have h := z.fixed
  have c := h.base
  have left : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  have right : (BitVec.ofNat 64 endAt).toNat = endAt := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]
  have path := one_branch e p36 (by decide) (lhs := 5) (rhs := 14) (target := 106)
    .ge 22 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) z.cursor q.bound rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : endAt ≤ i
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨run,next⟩ := path
    refine ⟨_,?_,⟨⟨⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,
    h.words,
    (h.state).jump,
    (h.packet).jump,
    (h.output).jump,
    (h.stop).jump,
    (h.src).jump,
    (h.ptr).jump,
    (h.mask).jump,
    h.init.jump⟩,z.cursor.jump⟩,q.partialValue.result.jump⟩,q.bound.jump⟩,next⟩
    simpa only [observe,moreTestLog,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨run,next⟩ := path
    refine ⟨_,?_,⟨⟨⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,
    h.words,
    (h.state).skip,
    (h.packet).skip,
    (h.output).skip,
    (h.stop).skip,
    (h.src).skip,
    (h.ptr).skip,
    (h.mask).skip,
    h.init.skip⟩,z.cursor.skip⟩,q.partialValue.result.skip⟩,q.bound.skip⟩,next⟩
    simpa only [observe,moreTestLog,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
