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


def saveLog (base : Address) (s : RAMMachine) : List Event :=
  [quiet base 28,
   quiet base 32,
   quiet base 36,
   quiet base 40,
   ⟨offset base 44,fetchWidth (offset base 44) 44,[(.write,(stack s)+144,8)]⟩,
   quiet base 46,
   ⟨offset base 48,fetchWidth (offset base 48) 48,[(.write,(stack s)+152,8)]⟩,
   quiet base 50,
   quiet base 54,
   quiet base 56,
   quiet base 58,
   quiet base 60]

theorem savePath (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 28)
    (al : (field (pointers base s) 1944 ||| (conn s+1608)) &&& 7#64 = 0) :
    ∃ u, Path base t (saveLog base s) u ∧
      ReadyCopy p base s u (conn s+1608) 1944 48 64 ∧ HasWord u 19 (conn s+1336) ∧
      Outside (bottom s) 1984 (view p t).byteAt (view p u).byteAt := by
  let t32 := set t (offset base 32) 19 (conn s+1336)
  obtain ⟨p28,a32⟩ := pos.addi e h.owner (.inr (valid 9 (by decide))) 19 (valid 19 (by decide)) (1336) site28
  have val28 : (conn s : Address) + sign_extend (m:=64) (1336 : BitVec 12) = (conn s+1336 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val28] at p28 a32
  change At p base s t32 32 at a32
  have h32 : Resident p base s t32 := h.setReg (by decide) (by decide) a32.frame
  let t36 := set t32 (offset base 36) 10 (field (pointers base s) 1944)
  obtain ⟨p32,a36⟩ := a32.addi e h32.owner (.inr (valid 9 (by decide))) 10 (valid 10 (by decide)) (1944) site32
  have val32 : (conn s : Address) + sign_extend (m:=64) (1944 : BitVec 12) = (field (pointers base s) 1944 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val32] at p32 a36
  change At p base s t36 36 at a36
  have h36 : Resident p base s t36 := h32.setReg (by decide) (by decide) a36.frame
  have r36x19 : HasWord t36 19 (conn s+1336) := by
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t40 := set t36 (offset base 40) 11 (conn s+1608)
  obtain ⟨p36,a40⟩ := a36.addi e r36x19 (.inr (valid 19 (by decide))) 11 (valid 11 (by decide)) (272) site36
  have val36 : (conn s+1336 : Address) + sign_extend (m:=64) (272 : BitVec 12) = (conn s+1608 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val36] at p36 a40
  change At p base s t40 40 at a40
  have h40 : Resident p base s t40 := h36.setReg (by decide) (by decide) a40.frame
  let t44 := set t40 (offset base 44) 12 (48)
  obtain ⟨p40,a44⟩ := a40.addi e (zero t40) (.inl rfl) 12 (valid 12 (by decide)) (48) site40
  have val40 : (0 : Address) + sign_extend (m:=64) (48 : BitVec 12) = (48 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val40] at p40 a44
  change At p base s t44 44 at a44
  have h44 : Resident p base s t44 := h40.setReg (by decide) (by decide) a44.frame
  have r44x12 : HasWord t44 12 (48) := by
    exact (wrote _ _ _ _ (by decide))
  let t46 := store p t44 (offset base 46) (slot s 18) 8 (48)
  obtain ⟨p44,a46⟩ := a44.store8 e h44.sp r44x12 (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide))) 144 site44
    (d:=slot s 18) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (workGrant s (i:=18) (by decide)) (workAligned e (i:=18) (by decide))
  change At p base s t46 46 at a46
  have obs44 : observe (offset base 44) 44 t44 =
      ⟨offset base 44,fetchWidth (offset base 44) 44,[(.write,(stack s)+144,8)]⟩ := by rw [← reg2 h44.sp];rfl
  rw [obs44] at p44
  have h46 : Resident p base s t46 := h44.work e (i:=18) (by decide) (by decide) a46.frame
  have r46x12 : HasWord t46 12 (48) := by
    refine HasWord.stored ?_
    exact (wrote _ _ _ _ (by decide))
  have r46x10 : HasWord t46 10 (field (pointers base s) 1944) := by
    refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t48 := set t46 (offset base 48) 12 ((48 : Address) + (field (pointers base s) 1944 : Address))
  obtain ⟨p46,a48⟩ := a46.addReg e r46x12 r46x10 (.inr (valid 12 (by decide))) (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site46
  change At p base s t48 48 at a48
  have h48 : Resident p base s t48 := h46.setReg (by decide) (by decide) a48.frame
  have r48x12 : HasWord t48 12 ((48 : Address) + (field (pointers base s) 1944 : Address)) := by
    exact (wrote _ _ _ _ (by decide))
  let t50 := store p t48 (offset base 50) (slot s 19) 8 ((48 : Address) + (field (pointers base s) 1944 : Address))
  obtain ⟨p48,a50⟩ := a48.store8 e h48.sp r48x12 (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide))) 152 site48
    (d:=slot s 19) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (workGrant s (i:=19) (by decide)) (workAligned e (i:=19) (by decide))
  change At p base s t50 50 at a50
  have obs48 : observe (offset base 48) 48 t48 =
      ⟨offset base 48,fetchWidth (offset base 48) 48,[(.write,(stack s)+152,8)]⟩ := by rw [← reg2 h48.sp];rfl
  rw [obs48] at p48
  have h50 : Resident p base s t50 := h48.work e (i:=19) (by decide) (by decide) a50.frame
  have r50x10 : HasWord t50 10 (field (pointers base s) 1944) := by
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have r50x11 : HasWord t50 11 (conn s+1608) := by
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t54 := set t50 (offset base 54) 12 ((field (pointers base s) 1944 : Address) ||| (conn s+1608 : Address))
  obtain ⟨p50,a54⟩ := a50.orReg e r50x10 r50x11 (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide))) 12 (valid 12 (by decide)) site50
  change At p base s t54 54 at a54
  have h54 : Resident p base s t54 := h50.setReg (by decide) (by decide) a54.frame
  have r54x12 : HasWord t54 12 ((field (pointers base s) 1944 : Address) ||| (conn s+1608 : Address)) := by
    exact (wrote _ _ _ _ (by decide))
  let t56 := set t54 (offset base 56) 12 (0)
  obtain ⟨p54,a56⟩ := a54.andi e r54x12 (valid 12 (by decide)) 7 site54
  have val54 : ((field (pointers base s) 1944 : Address) ||| (conn s+1608 : Address) : Address) &&& sign_extend (m:=64) (7 : BitVec 12) = (0 : Address) := by
    exact al
  rw [val54] at p54 a56
  change At p base s t56 56 at a56
  have h56 : Resident p base s t56 := h54.setReg (by decide) (by decide) a56.frame
  have r56x12 : HasWord t56 12 (0) := by
    exact (wrote _ _ _ _ (by decide))
  let t58 := skipped t56 (offset base 58)
  obtain ⟨p56,a58⟩ := a56.branch e r56x12 (.inr (valid 12 (by decide))) (zero t56) (.inl rfl) .ne (12) site56
    (dest:=68) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,not_true_eq_false,decide_false,if_false] at p56 a58
  change At p base s t58 58 at a58
  have h58 : Resident p base s t58 := h56.skip a58.frame
  let t60 := set t58 (offset base 60) 12 (offset (stack s) 144)
  obtain ⟨p58,a60⟩ := a58.addi e h58.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) (144) site58
  have val58 : (stack s : Address) + sign_extend (m:=64) (144 : BitVec 12) = (offset (stack s) 144 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val58] at p58 a60
  change At p base s t60 60 at a60
  have h60 : Resident p base s t60 := h58.setReg (by decide) (by decide) a60.frame
  have p60 := a60.invoke (target:=copyPC base) (by have := e.copyAlign;omega) e site60
    (by simp only [copyPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let t64 := invoked base (copyPC base) 64 t60
  have h64 : Prepared p base s t64 64 := h60.invoked a60 _ (by decide) (by decide) _
  have endReg10 : HasWord t64 10 (field (pointers base s) 1944) := by
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg11 : HasWord t64 11 (conn s+1608) := by
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg12 : HasWord t64 12 (offset (stack s) 144) := by
    refine invokedWord ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg19 : HasWord t64 19 (conn s+1336) := by
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have count : mappedBytes (view p t50) (slot s 18) 8 = 48 :=
    (workOther (t:=t48) (next:=(offset base 50)) (d:=(48 : Address) + (field (pointers base s) 1944 : Address)) e (i:=19) (j:=18) (by decide) (by decide) (by decide)).trans
      (storedWord e (workGrant s (i:=18) (by decide)) _)
  have outside1 : Outside (bottom s) 1984 (view p t).byteAt (view p t46).byteAt :=
    workOutside (t:=t44) (next:=(offset base 46)) (d:=48) e (i:=18) (by decide)
  have outside2 : Outside (bottom s) 1984 (view p t46).byteAt (view p t50).byteAt :=
    workOutside (t:=t48) (next:=(offset base 50)) (d:=(48 : Address) + (field (pointers base s) 1944 : Address)) e (i:=19) (by decide)
  refine ⟨t64,(p28.trans (p32.trans (p36.trans (p40.trans (p44.trans (p46.trans (p48.trans (p50.trans (p54.trans (p56.trans (p58.trans p60))))))))))),⟨h64,read_put _ _ _,endReg10,endReg11,endReg12,count⟩,endReg19,outside1.trans outside2⟩

end Quic.KeyUpdate.RISCV64
