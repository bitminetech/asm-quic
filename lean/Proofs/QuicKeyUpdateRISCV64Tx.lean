import Proofs.QuicKeyUpdateRISCV64HP
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash (offset)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


open Quic.ExpandLabel (collect)

def txLog (base : Address) (s : RAMMachine) : List Event :=
  [⟨offset base 338,fetchWidth (offset base 338) 338,[(.read,(conn s+1336)+352,8)]⟩,
   ⟨offset base 342,fetchWidth (offset base 342) 342,[(.read,(conn s+1336)+360,8)]⟩,
   ⟨offset base 346,fetchWidth (offset base 346) 346,[(.write,(stack s)+112,8)]⟩,
   ⟨offset base 348,fetchWidth (offset base 348) 348,[(.write,(stack s)+120,8)]⟩,
   quiet base 350,
   quiet base 354]

theorem txPath (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 338)
    (block : HasWord t 19 (conn s+1336))
    (src : HasWord t 10 (ownSlot (pointers base s) (view p s).byteAt)) :
    ∃ u, Path base t (txLog base s) u ∧ ReadyTx p base s u ∧
      HasWord u 19 (conn s+1336) ∧ Outside (bottom s) 1984 (view p t).byteAt (view p u).byteAt ∧
      collect (view p u).byteAt (tmp s) 16 = read (pointers base s) 1688 16 (view p t).byteAt := by
  let t342 := set t (offset base 342) 5 (mappedBytes (view p t) (field (pointers base s) 1688) 8)
  obtain ⟨p338,a342⟩ := pos.load8 e block (.inr (valid 19 (by decide))) 5 (valid 5 (by decide)) 352 site338
    (d:=field (pointers base s) 1688) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inl (fieldGrant s (i:=1688) (by decide))) (fieldAligned e (i:=1688) (by decide) (by decide))
  change At p base s t342 342 at a342
  have obs338 : observe (offset base 338) 338 t =
      ⟨offset base 338,fetchWidth (offset base 338) 338,[(.read,(conn s+1336)+352,8)]⟩ := by rw [← reg19 block];rfl
  rw [obs338] at p338
  have h342 : Resident p base s t342 := h.setReg (by decide) (by decide) a342.frame
  have r342x19 : HasWord t342 19 (conn s+1336) := by
    refine HasWord.keep ?_ (by decide)
    exact block
  let t346 := set t342 (offset base 346) 6 (mappedBytes (view p t342) (field (pointers base s) 1696) 8)
  obtain ⟨p342,a346⟩ := a342.load8 e r342x19 (.inr (valid 19 (by decide))) 6 (valid 6 (by decide)) 360 site342
    (d:=field (pointers base s) 1696) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inl (fieldGrant s (i:=1696) (by decide))) (fieldAligned e (i:=1696) (by decide) (by decide))
  change At p base s t346 346 at a346
  have obs342 : observe (offset base 342) 342 t342 =
      ⟨offset base 342,fetchWidth (offset base 342) 342,[(.read,(conn s+1336)+360,8)]⟩ := by rw [← reg19 r342x19];rfl
  rw [obs342] at p342
  have h346 : Resident p base s t346 := h342.setReg (by decide) (by decide) a346.frame
  have r346x5 : HasWord t346 5 (mappedBytes (view p t) (field (pointers base s) 1688) 8) := by
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t348 := store p t346 (offset base 348) (slot s 14) 8 (mappedBytes (view p t) (field (pointers base s) 1688) 8)
  obtain ⟨p346,a348⟩ := a346.store8 e h346.sp r346x5 (.inr (valid 2 (by decide))) (.inr (valid 5 (by decide))) 112 site346
    (d:=slot s 14) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (workGrant s (i:=14) (by decide)) (workAligned e (i:=14) (by decide))
  change At p base s t348 348 at a348
  have obs346 : observe (offset base 346) 346 t346 =
      ⟨offset base 346,fetchWidth (offset base 346) 346,[(.write,(stack s)+112,8)]⟩ := by rw [← reg2 h346.sp];rfl
  rw [obs346] at p346
  have h348 : Resident p base s t348 := h346.work e (i:=14) (by decide) (by decide) a348.frame
  have r348x6 : HasWord t348 6 (mappedBytes (view p t342) (field (pointers base s) 1696) 8) := by
    refine HasWord.stored ?_
    exact (wrote _ _ _ _ (by decide))
  let t350 := store p t348 (offset base 350) (slot s 15) 8 (mappedBytes (view p t342) (field (pointers base s) 1696) 8)
  obtain ⟨p348,a350⟩ := a348.store8 e h348.sp r348x6 (.inr (valid 2 (by decide))) (.inr (valid 6 (by decide))) 120 site348
    (d:=slot s 15) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (workGrant s (i:=15) (by decide)) (workAligned e (i:=15) (by decide))
  change At p base s t350 350 at a350
  have obs348 : observe (offset base 348) 348 t348 =
      ⟨offset base 348,fetchWidth (offset base 348) 348,[(.write,(stack s)+120,8)]⟩ := by rw [← reg2 h348.sp];rfl
  rw [obs348] at p348
  have h350 : Resident p base s t350 := h348.work e (i:=15) (by decide) (by decide) a350.frame
  have r350x19 : HasWord t350 19 (conn s+1336) := by
    iterate 2 refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact block
  let t354 := set t350 (offset base 354) 11 (conn s+1656)
  obtain ⟨p350,a354⟩ := a350.addi e r350x19 (.inr (valid 19 (by decide))) 11 (valid 11 (by decide)) (320) site350
  have val350 : (conn s+1336 : Address) + sign_extend (m:=64) (320 : BitVec 12) = (conn s+1656 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val350] at p350 a354
  change At p base s t354 354 at a354
  have h354 : Resident p base s t354 := h350.setReg (by decide) (by decide) a354.frame
  have p354 := a354.invoke (target:=childPC base) (by have := e.childAlign;omega) e site354
    (by simp only [childPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let t358 := invoked base (childPC base) 358 t354
  have h358 : Prepared p base s t358 358 := h354.invoked a354 _ (by decide) (by decide) _
  have endReg10 : t358.regs.get? .x10 = some (ownSlot (pointers base s) (view p s).byteAt) := by
    change HasWord t358 10 (ownSlot (pointers base s) (view p s).byteAt)
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    iterate 2 refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact src
  have endReg11 : t358.regs.get? .x11 = some (conn s+1656) := by
    change HasWord t358 11 (conn s+1656)
    refine invokedWord ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg19 : HasWord t358 19 (conn s+1336) := by
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    iterate 2 refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact block
  refine ⟨t358,(p338.trans (p342.trans (p346.trans (p348.trans (p350.trans p354))))),⟨h358,read_put _ _ _,?_⟩,endReg19,?_,?_⟩
  · simp only [Quic.DeriveKeys.RISCV64.pointers,Quic.DeriveKeys.RISCV64.srcPtr,
      Quic.DeriveKeys.RISCV64.dstPtr,endReg10,endReg11,Option.getD_some]
    rfl
  · exact (workOutside (t:=t346) (next:=offset base 348) (d:=mappedBytes (view p t) (field (pointers base s) 1688) 8) e (i:=14) (by decide)).trans
      (workOutside (t:=t348) (next:=offset base 350) (d:=mappedBytes (view p t342) (field (pointers base s) 1696) 8) e (i:=15) (by decide))
  · apply hpEq p t358 t (tmp s) (field (pointers base s) 1688)
    · exact (workOther (t:=t348) (next:=offset base 350) (d:=mappedBytes (view p t342) (field (pointers base s) 1696) 8)
        e (i:=15) (j:=14) (by decide) (by decide) (by decide)).trans
        (storedWord (t:=t346) (next:=offset base 348) e (workGrant s (i:=14) (by decide)) _)
    · rw [tmp,Quic.NextRxKeys.RISCV64.nested,show field (pointers base s) 1688 = offset (conn s) 1688 by rfl,
        Quic.NextRxKeys.RISCV64.nested]
      exact storedWord (t:=t348) (next:=offset base 350) e (workGrant s (i:=15) (by decide)) _

end Quic.KeyUpdate.RISCV64
