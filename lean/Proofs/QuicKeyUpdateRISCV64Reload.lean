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

def reloadLog (base : Address) (s : RAMMachine) : List Event :=
  [⟨offset base 358,fetchWidth (offset base 358) 358,[(.read,(stack s)+112,8)]⟩,
   ⟨offset base 360,fetchWidth (offset base 360) 360,[(.read,(stack s)+120,8)]⟩,
   ⟨offset base 362,fetchWidth (offset base 362) 362,[(.write,(conn s+1336)+352,8)]⟩,
   ⟨offset base 366,fetchWidth (offset base 366) 366,[(.write,(conn s+1336)+360,8)]⟩,
   quiet base 370]

theorem reloadPath (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 358)
    (block : HasWord t 19 (conn s+1336)) :
    ∃ u, Path base t (reloadLog base s) u ∧ ReadyNext p base s u ∧
      Change (bottom s) 1984 (pointers base s) 1688 16 (view p t).byteAt (view p u).byteAt ∧
      read (pointers base s) 1688 16 (view p u).byteAt = collect (view p t).byteAt (tmp s) 16 := by
  let t360 := set t (offset base 360) 5 (mappedBytes (view p t) (slot s 14) 8)
  obtain ⟨p358,a360⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 5 (valid 5 (by decide)) 112 site358
    (d:=slot s 14) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inl (workGrant s (i:=14) (by decide))) (workAligned e (i:=14) (by decide))
  change At p base s t360 360 at a360
  have obs358 : observe (offset base 358) 358 t =
      ⟨offset base 358,fetchWidth (offset base 358) 358,[(.read,(stack s)+112,8)]⟩ := by rw [← reg2 h.sp];rfl
  rw [obs358] at p358
  have h360 : Resident p base s t360 := h.setReg (by decide) (by decide) a360.frame
  let t362 := set t360 (offset base 362) 6 (mappedBytes (view p t360) (slot s 15) 8)
  obtain ⟨p360,a362⟩ := a360.load8 e h360.sp (.inr (valid 2 (by decide))) 6 (valid 6 (by decide)) 120 site360
    (d:=slot s 15) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inl (workGrant s (i:=15) (by decide))) (workAligned e (i:=15) (by decide))
  change At p base s t362 362 at a362
  have obs360 : observe (offset base 360) 360 t360 =
      ⟨offset base 360,fetchWidth (offset base 360) 360,[(.read,(stack s)+120,8)]⟩ := by rw [← reg2 h360.sp];rfl
  rw [obs360] at p360
  have h362 : Resident p base s t362 := h360.setReg (by decide) (by decide) a362.frame
  have r362x19 : HasWord t362 19 (conn s+1336) := by
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact block
  have r362x5 : HasWord t362 5 (mappedBytes (view p t) (slot s 14) 8) := by
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t366 := store p t362 (offset base 366) (field (pointers base s) 1688) 8 (mappedBytes (view p t) (slot s 14) 8)
  obtain ⟨p362,a366⟩ := a362.store8 e r362x19 r362x5 (.inr (valid 19 (by decide))) (.inr (valid 5 (by decide))) 352 site362
    (d:=field (pointers base s) 1688) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (fieldGrant s (i:=1688) (by decide)) (fieldAligned e (i:=1688) (by decide) (by decide))
  change At p base s t366 366 at a366
  have obs362 : observe (offset base 362) 362 t362 =
      ⟨offset base 362,fetchWidth (offset base 362) 362,[(.write,(conn s+1336)+352,8)]⟩ := by rw [← reg19 r362x19];rfl
  rw [obs362] at p362
  have h366 : Resident p base s t366 := h362.fieldStore e (i:=1688) (by decide) a366.frame
  have r366x19 : HasWord t366 19 (conn s+1336) := by
    refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact block
  have r366x6 : HasWord t366 6 (mappedBytes (view p t360) (slot s 15) 8) := by
    refine HasWord.stored ?_
    exact (wrote _ _ _ _ (by decide))
  let t370 := store p t366 (offset base 370) (field (pointers base s) 1696) 8 (mappedBytes (view p t360) (slot s 15) 8)
  obtain ⟨p366,a370⟩ := a366.store8 e r366x19 r366x6 (.inr (valid 19 (by decide))) (.inr (valid 6 (by decide))) 360 site366
    (d:=field (pointers base s) 1696) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (fieldGrant s (i:=1696) (by decide)) (fieldAligned e (i:=1696) (by decide) (by decide))
  change At p base s t370 370 at a370
  have obs366 : observe (offset base 366) 366 t366 =
      ⟨offset base 366,fetchWidth (offset base 366) 366,[(.write,(conn s+1336)+360,8)]⟩ := by rw [← reg19 r366x19];rfl
  rw [obs366] at p366
  have h370 : Resident p base s t370 := h366.fieldStore e (i:=1696) (by decide) a370.frame
  have p370 := a370.invoke (target:=nextPC base) (by have := e.nextAlign;omega) e site370
    (by simp only [nextPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let t374 := invoked base (nextPC base) 374 t370
  have h374 : Prepared p base s t374 374 := h370.invoked a370 _ (by decide) (by decide) _
  refine ⟨t374,(p358.trans (p360.trans (p362.trans (p366.trans p370)))),⟨h374,read_put _ _ _,nextAddress h374.toResident⟩,?_,?_⟩
  · intro a far w
    have low := e.inputs.loc (i:=1688) (by decide)
    have high := e.inputs.loc (i:=1696) (by decide)
    have earlier : ¬within (field (pointers base s) 1688) 8 a := by unfold within at *;omega
    have later : ¬within (field (pointers base s) 1696) 8 a := by unfold within at *;omega
    exact (fieldChange (t:=t366) (z:=offset base 370) (w:=mappedBytes (view p t360) (slot s 15) 8) e (i:=1696) (by decide) a far later).trans
      (fieldChange (t:=t362) (z:=offset base 366) (w:=mappedBytes (view p t) (slot s 14) 8) e (i:=1688) (by decide) a far earlier)
  · apply hpEq p t374 t (field (pointers base s) 1688) (tmp s)
    · exact (otherField (t:=t366) (z:=offset base 370) (w:=mappedBytes (view p t360) (slot s 15) 8)
        e (i:=1696) (j:=1688) (by decide) (by decide) (by decide)).trans
        (readField (t:=t362) (z:=offset base 366) e (i:=1688) (by decide))
    · rw [tmp,Quic.NextRxKeys.RISCV64.nested,show field (pointers base s) 1688 = offset (conn s) 1688 by rfl,
        Quic.NextRxKeys.RISCV64.nested]
      exact readField (t:=t366) (z:=offset base 370) e (i:=1696) (by decide)

end Quic.KeyUpdate.RISCV64
