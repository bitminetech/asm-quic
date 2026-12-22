import Proofs.QuicKeyUpdateRISCV64Fields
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


def roleLog (p : Placement) (base : Address) (s : RAMMachine) : List Event :=
  [⟨offset base 322,fetchWidth (offset base 322) 322,[(.read,conn s+16,8)]⟩,
    quiet base 326,quiet base 330] ++
    if role (pointers base s) (view p s).byteAt = 0 then [] else [quiet base 334]

theorem role0 (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 322)
    (block : HasWord t 19 (conn s+1336)) (eq : role (pointers base s) (view p s).byteAt = 0) :
    ∃ u, Path base t (roleLog p base s) u ∧ u.mem = t.mem ∧ Resident p base s u ∧
      At p base s u 338 ∧ HasWord u 19 (conn s+1336) ∧
      HasWord u 10 (ownSlot (pointers base s) (view p s).byteAt) := by
  simp only [roleLog,ownSlot,eq,if_true]
  let t326 := set t (offset base 326) 5 (0)
  obtain ⟨p322,a326⟩ := pos.load8 e h.owner (.inr (valid 9 (by decide))) 5 (valid 5 (by decide)) 16 site322
    (d:=field (pointers base s) 16) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inr ⟨rfl,rfl⟩) (fieldAligned e (i:=16) (by decide) (by decide))
  have val322 : mappedBytes (view p t) (field (pointers base s) 16) 8 = (0 : Address) := by
    exact (Quic.NextRxKeys.RISCV64.wordRead _ _).trans ((h.effect.roleEq e.inputs).trans eq)
  rw [val322] at p322 a326
  change At p base s t326 326 at a326
  have obs322 : observe (offset base 322) 322 t =
      ⟨offset base 322,fetchWidth (offset base 322) 322,[(.read,(conn s)+16,8)]⟩ := by rw [← reg9 h.owner];rfl
  rw [obs322] at p322
  have h326 : Resident p base s t326 := h.setReg (by decide) (by decide) a326.frame
  let t330 := set t326 (offset base 330) 10 (conn s+1832)
  obtain ⟨p326,a330⟩ := a326.addi e h326.owner (.inr (valid 9 (by decide))) 10 (valid 10 (by decide)) (1832) site326
  have val326 : (conn s : Address) + sign_extend (m:=64) (1832 : BitVec 12) = (conn s+1832 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val326] at p326 a330
  change At p base s t330 330 at a330
  have h330 : Resident p base s t330 := h326.setReg (by decide) (by decide) a330.frame
  have r330x5 : HasWord t330 5 (0) := by
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t334 := jumped t330 (offset base 334) (offset base 338)
  obtain ⟨p330,a334⟩ := a330.branch e r330x5 (.inr (valid 5 (by decide))) (zero t330) (.inl rfl) .eq (8) site330
    (dest:=338) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [show Quic.HeapFree.RISCV64.Condition.holds .eq 0 0 = true by decide,if_true] at p330 a334
  change At p base s t334 338 at a334
  have h334 : Resident p base s t334 := h330.jump a334.frame
  have endReg19 : HasWord t334 19 (conn s+1336) := by
    refine HasWord.jump ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact block
  have endReg10 : HasWord t334 10 (conn s+1832) := by
    refine HasWord.jump ?_
    exact (wrote _ _ _ _ (by decide))
  exact ⟨t334,(p322.trans (p326.trans p330)),rfl,h334,a334,endReg19,endReg10⟩

theorem role1 (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 322)
    (block : HasWord t 19 (conn s+1336)) (eq : role (pointers base s) (view p s).byteAt = 1) :
    ∃ u, Path base t (roleLog p base s) u ∧ u.mem = t.mem ∧ Resident p base s u ∧
      At p base s u 338 ∧ HasWord u 19 (conn s+1336) ∧
      HasWord u 10 (ownSlot (pointers base s) (view p s).byteAt) := by
  simp only [roleLog,ownSlot,eq,show (1 : Address) ≠ 0 by decide,if_false]
  let t326 := set t (offset base 326) 5 (1)
  obtain ⟨p322,a326⟩ := pos.load8 e h.owner (.inr (valid 9 (by decide))) 5 (valid 5 (by decide)) 16 site322
    (d:=field (pointers base s) 16) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inr ⟨rfl,rfl⟩) (fieldAligned e (i:=16) (by decide) (by decide))
  have val322 : mappedBytes (view p t) (field (pointers base s) 16) 8 = (1 : Address) := by
    exact (Quic.NextRxKeys.RISCV64.wordRead _ _).trans ((h.effect.roleEq e.inputs).trans eq)
  rw [val322] at p322 a326
  change At p base s t326 326 at a326
  have obs322 : observe (offset base 322) 322 t =
      ⟨offset base 322,fetchWidth (offset base 322) 322,[(.read,(conn s)+16,8)]⟩ := by rw [← reg9 h.owner];rfl
  rw [obs322] at p322
  have h326 : Resident p base s t326 := h.setReg (by decide) (by decide) a326.frame
  let t330 := set t326 (offset base 330) 10 (conn s+1832)
  obtain ⟨p326,a330⟩ := a326.addi e h326.owner (.inr (valid 9 (by decide))) 10 (valid 10 (by decide)) (1832) site326
  have val326 : (conn s : Address) + sign_extend (m:=64) (1832 : BitVec 12) = (conn s+1832 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val326] at p326 a330
  change At p base s t330 330 at a330
  have h330 : Resident p base s t330 := h326.setReg (by decide) (by decide) a330.frame
  have r330x5 : HasWord t330 5 (1) := by
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t334 := skipped t330 (offset base 334)
  obtain ⟨p330,a334⟩ := a330.branch e r330x5 (.inr (valid 5 (by decide))) (zero t330) (.inl rfl) .eq (8) site330
    (dest:=338) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [show Quic.HeapFree.RISCV64.Condition.holds .eq 1 0 = false by decide,if_false] at p330 a334
  change At p base s t334 334 at a334
  have h334 : Resident p base s t334 := h330.skip a334.frame
  have r334x10 : HasWord t334 10 (conn s+1832) := by
    refine HasWord.skip ?_
    exact (wrote _ _ _ _ (by decide))
  let t338 := set t334 (offset base 338) 10 (conn s+1864)
  obtain ⟨p334,a338⟩ := a334.addi e r334x10 (.inr (valid 10 (by decide))) 10 (valid 10 (by decide)) (32) site334
  have val334 : (conn s+1832 : Address) + sign_extend (m:=64) (32 : BitVec 12) = (conn s+1864 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val334] at p334 a338
  change At p base s t338 338 at a338
  have h338 : Resident p base s t338 := h334.setReg (by decide) (by decide) a338.frame
  have endReg19 : HasWord t338 19 (conn s+1336) := by
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact block
  have endReg10 : HasWord t338 10 (conn s+1864) := by
    exact (wrote _ _ _ _ (by decide))
  exact ⟨t338,(p322.trans (p326.trans (p330.trans p334))),rfl,h338,a338,endReg19,endReg10⟩

theorem choose (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 322)
    (block : HasWord t 19 (conn s+1336)) :
    ∃ u, Path base t (roleLog p base s) u ∧ u.mem = t.mem ∧ Resident p base s u ∧
      At p base s u 338 ∧ HasWord u 19 (conn s+1336) ∧
      HasWord u 10 (ownSlot (pointers base s) (view p s).byteAt) :=
  e.roleValue.elim (role0 e h pos block) (role1 e h pos block)

end Quic.KeyUpdate.RISCV64
