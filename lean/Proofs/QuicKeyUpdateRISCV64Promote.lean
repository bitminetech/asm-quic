import Proofs.QuicKeyUpdateRISCV64Util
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


def moveLog (base : Address) (s : RAMMachine) : List Event :=
  [quiet base 114,
   quiet base 118,
   quiet base 122,
   ⟨offset base 126,fetchWidth (offset base 126) 126,[(.write,(stack s)+144,8)]⟩,
   quiet base 128,
   ⟨offset base 130,fetchWidth (offset base 130) 130,[(.write,(stack s)+152,8)]⟩,
   quiet base 132,
   quiet base 136,
   quiet base 138,
   quiet base 140,
   quiet base 142]

theorem movePath (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 114) (block : HasWord t 19 (conn s+1336))
    (al : (field (pointers base s) 1608 ||| (conn s+1896)) &&& 7#64 = 0) :
    ∃ u, Path base t (moveLog base s) u ∧
      ReadyCopy p base s u (conn s+1896) 1608 48 146 ∧ HasWord u 19 (conn s+1336) ∧
      Outside (bottom s) 1984 (view p t).byteAt (view p u).byteAt := by
  let t118 := set t (offset base 118) 10 (field (pointers base s) 1608)
  obtain ⟨p114,a118⟩ := pos.addi e block (.inr (valid 19 (by decide))) 10 (valid 10 (by decide)) (272) site114
  have val114 : (conn s+1336 : Address) + sign_extend (m:=64) (272 : BitVec 12) = (field (pointers base s) 1608 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val114] at p114 a118
  change At p base s t118 118 at a118
  have h118 : Resident p base s t118 := h.setReg (by decide) (by decide) a118.frame
  let t122 := set t118 (offset base 122) 11 (conn s+1896)
  obtain ⟨p118,a122⟩ := a118.addi e h118.owner (.inr (valid 9 (by decide))) 11 (valid 11 (by decide)) (1896) site118
  have val118 : (conn s : Address) + sign_extend (m:=64) (1896 : BitVec 12) = (conn s+1896 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val118] at p118 a122
  change At p base s t122 122 at a122
  have h122 : Resident p base s t122 := h118.setReg (by decide) (by decide) a122.frame
  let t126 := set t122 (offset base 126) 12 (48)
  obtain ⟨p122,a126⟩ := a122.addi e (zero t122) (.inl rfl) 12 (valid 12 (by decide)) (48) site122
  have val122 : (0 : Address) + sign_extend (m:=64) (48 : BitVec 12) = (48 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val122] at p122 a126
  change At p base s t126 126 at a126
  have h126 : Resident p base s t126 := h122.setReg (by decide) (by decide) a126.frame
  have r126x12 : HasWord t126 12 (48) := by
    exact (wrote _ _ _ _ (by decide))
  let t128 := store p t126 (offset base 128) (slot s 18) 8 (48)
  obtain ⟨p126,a128⟩ := a126.store8 e h126.sp r126x12 (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide))) 144 site126
    (d:=slot s 18) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (workGrant s (i:=18) (by decide)) (workAligned e (i:=18) (by decide))
  change At p base s t128 128 at a128
  have obs126 : observe (offset base 126) 126 t126 =
      ⟨offset base 126,fetchWidth (offset base 126) 126,[(.write,(stack s)+144,8)]⟩ := by rw [← reg2 h126.sp];rfl
  rw [obs126] at p126
  have h128 : Resident p base s t128 := h126.work e (i:=18) (by decide) (by decide) a128.frame
  have r128x12 : HasWord t128 12 (48) := by
    refine HasWord.stored ?_
    exact (wrote _ _ _ _ (by decide))
  have r128x10 : HasWord t128 10 (field (pointers base s) 1608) := by
    refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t130 := set t128 (offset base 130) 12 ((48 : Address) + (field (pointers base s) 1608 : Address))
  obtain ⟨p128,a130⟩ := a128.addReg e r128x12 r128x10 (.inr (valid 12 (by decide))) (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site128
  change At p base s t130 130 at a130
  have h130 : Resident p base s t130 := h128.setReg (by decide) (by decide) a130.frame
  have r130x12 : HasWord t130 12 ((48 : Address) + (field (pointers base s) 1608 : Address)) := by
    exact (wrote _ _ _ _ (by decide))
  let t132 := store p t130 (offset base 132) (slot s 19) 8 ((48 : Address) + (field (pointers base s) 1608 : Address))
  obtain ⟨p130,a132⟩ := a130.store8 e h130.sp r130x12 (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide))) 152 site130
    (d:=slot s 19) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (workGrant s (i:=19) (by decide)) (workAligned e (i:=19) (by decide))
  change At p base s t132 132 at a132
  have obs130 : observe (offset base 130) 130 t130 =
      ⟨offset base 130,fetchWidth (offset base 130) 130,[(.write,(stack s)+152,8)]⟩ := by rw [← reg2 h130.sp];rfl
  rw [obs130] at p130
  have h132 : Resident p base s t132 := h130.work e (i:=19) (by decide) (by decide) a132.frame
  have r132x10 : HasWord t132 10 (field (pointers base s) 1608) := by
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have r132x11 : HasWord t132 11 (conn s+1896) := by
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t136 := set t132 (offset base 136) 12 ((field (pointers base s) 1608 : Address) ||| (conn s+1896 : Address))
  obtain ⟨p132,a136⟩ := a132.orReg e r132x10 r132x11 (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide))) 12 (valid 12 (by decide)) site132
  change At p base s t136 136 at a136
  have h136 : Resident p base s t136 := h132.setReg (by decide) (by decide) a136.frame
  have r136x12 : HasWord t136 12 ((field (pointers base s) 1608 : Address) ||| (conn s+1896 : Address)) := by
    exact (wrote _ _ _ _ (by decide))
  let t138 := set t136 (offset base 138) 12 (0)
  obtain ⟨p136,a138⟩ := a136.andi e r136x12 (valid 12 (by decide)) 7 site136
  have val136 : ((field (pointers base s) 1608 : Address) ||| (conn s+1896 : Address) : Address) &&& sign_extend (m:=64) (7 : BitVec 12) = (0 : Address) := by
    exact al
  rw [val136] at p136 a138
  change At p base s t138 138 at a138
  have h138 : Resident p base s t138 := h136.setReg (by decide) (by decide) a138.frame
  have r138x12 : HasWord t138 12 (0) := by
    exact (wrote _ _ _ _ (by decide))
  let t140 := skipped t138 (offset base 140)
  obtain ⟨p138,a140⟩ := a138.branch e r138x12 (.inr (valid 12 (by decide))) (zero t138) (.inl rfl) .ne (12) site138
    (dest:=150) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,not_true_eq_false,decide_false,if_false] at p138 a140
  change At p base s t140 140 at a140
  have h140 : Resident p base s t140 := h138.skip a140.frame
  let t142 := set t140 (offset base 142) 12 (offset (stack s) 144)
  obtain ⟨p140,a142⟩ := a140.addi e h140.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) (144) site140
  have val140 : (stack s : Address) + sign_extend (m:=64) (144 : BitVec 12) = (offset (stack s) 144 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val140] at p140 a142
  change At p base s t142 142 at a142
  have h142 : Resident p base s t142 := h140.setReg (by decide) (by decide) a142.frame
  have p142 := a142.invoke (target:=copyPC base) (by have := e.copyAlign;omega) e site142
    (by simp only [copyPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let t146 := invoked base (copyPC base) 146 t142
  have h146 : Prepared p base s t146 146 := h142.invoked a142 _ (by decide) (by decide) _
  have endReg10 : HasWord t146 10 (field (pointers base s) 1608) := by
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg11 : HasWord t146 11 (conn s+1896) := by
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg12 : HasWord t146 12 (offset (stack s) 144) := by
    refine invokedWord ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg19 : HasWord t146 19 (conn s+1336) := by
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact block
  have count : mappedBytes (view p t132) (slot s 18) 8 = 48 :=
    (workOther (t:=t130) (next:=(offset base 132)) (d:=(48 : Address) + (field (pointers base s) 1608 : Address)) e (i:=19) (j:=18) (by decide) (by decide) (by decide)).trans
      (storedWord e (workGrant s (i:=18) (by decide)) _)
  have outside1 : Outside (bottom s) 1984 (view p t).byteAt (view p t128).byteAt :=
    workOutside (t:=t126) (next:=(offset base 128)) (d:=48) e (i:=18) (by decide)
  have outside2 : Outside (bottom s) 1984 (view p t128).byteAt (view p t132).byteAt :=
    workOutside (t:=t130) (next:=(offset base 132)) (d:=(48 : Address) + (field (pointers base s) 1608 : Address)) e (i:=19) (by decide)
  refine ⟨t146,(p114.trans (p118.trans (p122.trans (p126.trans (p128.trans (p130.trans (p132.trans (p136.trans (p138.trans (p140.trans p142)))))))))),⟨h146,read_put _ _ _,endReg10,endReg11,endReg12,count⟩,endReg19,outside1.trans outside2⟩

end Quic.KeyUpdate.RISCV64
