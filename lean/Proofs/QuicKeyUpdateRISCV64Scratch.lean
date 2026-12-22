import Proofs.QuicKeyUpdateRISCV64Jump
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


variable {i j : Nat} {next d : Address}

theorem workAligned (e : Entry p base s perm) (hi : i < 20) :
    (slot s i).toNat % 8 = 0 := by
  have := e.spAligned
  have low := e.lower
  have sn := stackNat e
  rw [slot,offset,offset_nat _ _ (by omega)]
  omega

theorem workGrant (s : RAMMachine) (hi : i < 20) : writeAt s (slot s i) 8 :=
  .inl ⟨rfl,i,by omega,rfl⟩

theorem workOwn (p : Placement) (s : RAMMachine) (hi : i < 20) (hj : j < 8) :
    outer p s (p.physical (offset (slot s i) j)).toNat := by
  refine ⟨8 * i+j,by omega,?_⟩
  simp only [slot,offset,BitVec.ofNat_add,BitVec.add_assoc]

theorem workOther (e : Entry p base s perm) (hi : i < 20) (hj : j < 20) (ne : i ≠ j) :
    mappedBytes (view p (store p t next (slot s i) 8 d)) (slot s j) 8 =
      mappedBytes (view p t) (slot s j) 8 := by
  apply mapped_agrees
  intro k hk
  apply outside e (workGrant s hi)
  intro l hl eq
  change offset (stack s) (8 * j) + BitVec.ofNat 64 k =
    offset (stack s) (8 * i) + BitVec.ofNat 64 l at eq
  rw [addOffset,addOffset] at eq
  have := offsetInj (by omega) (by omega) eq
  omega


theorem workOutside (e : Entry p base s perm) (hi : i < 20) :
    Outside (bottom s) 1984 (view p t).byteAt
      (view p (store p t next (slot s i) 8 d)).byteAt := by
  intro z f
  apply outside e (workGrant s hi)
  intro k hk eq
  subst z
  exact e.stackAlias _ f (workOwn p s hi hk)

theorem Resident.work (r : Resident p base s t) (e : Entry p base s perm) (hi : i < 20) (lo : 13 ≤ i)
    (f : Frame s (store p t next (slot s i) 8 d) (writes p s)) :
    Resident p base s (store p t next (slot s i) 8 d) := by
  refine ⟨r.sp.stored,r.owner.stored,initializedStore r.init,?_,f,?_⟩
  · intro j hj
    exact (workOther e hi (by omega) (by omega)).trans (r.slots j hj)
  · intro z g w
    exact (workOutside e hi z g).trans (r.effect z g w)

theorem mask (z : Address) (h : z.toNat % 8 = 0) : z &&& 7#64 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change z.toNat &&& (2^3-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem ptrAligned (e : Entry p base s perm) {i : Nat} (fit : i < 2024) (al : i % 8 = 0) :
    field (pointers base s) i &&& 7#64 = 0 := by
  apply mask
  rw [e.inputs.loc fit]
  have := e.inputs.aligned
  omega


theorem alignedPair {x y : Address} (hx : x &&& 7#64 = 0) (hy : y &&& 7#64 = 0) :
    (x ||| y) &&& 7#64 = 0 := by
  rw [BitVec.and_or_distrib_right,hx,hy]
  rfl


theorem fieldAligned (e : Entry p base s perm) (fit : i < 2024) (al : i % 8 = 0) :
    (field (pointers base s) i).toNat % 8 = 0 := by
  rw [e.inputs.loc fit]
  have := e.inputs.aligned
  omega

theorem At.slli (h : At p base s t 202) (e : Entry p base s perm)
    (r : HasWord t 20 d) :
    let u := set t (offset base 206) 5 (d <<< 5)
    Path base t [quiet base 202] u ∧ At p base s u 206 := by
  apply h.setReg e site202
  have read := stage_reads (offset base 206) 20 _ (.inr (valid 20 (by decide))) r
  change (execute_SHIFTIOP 5 (rx 20) (rx 5) .SLLI).run (stage t (offset base 206)) = _
  simp only [execute_SHIFTIOP,run_bind,run_pure,read]
  rfl

theorem At.xori (h : At p base s t 378) (e : Entry p base s perm)
    (r : HasWord t 5 d) :
    let u := set t (offset base 382) 5 (d ^^^ 1)
    Path base t [quiet base 378] u ∧ At p base s u 382 := by
  apply h.setReg e site378
  have read := stage_reads (offset base 382) 5 _ (.inr (valid 5 (by decide))) r
  change (execute_ITYPE 1 (rx 5) (rx 5) .XORI).run (stage t (offset base 382)) = _
  simp only [execute_ITYPE,run_bind,run_pure,read]
  rfl

end Quic.KeyUpdate.RISCV64
