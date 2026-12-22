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


def savedLog (base : Address) (s : RAMMachine) : List Event :=
  [⟨offset base 64,fetchWidth (offset base 64) 64,[(.read,(stack s)+152,8)]⟩,
   quiet base 66]

theorem savedPath (e : Entry p base s perm) (h : Resident p base s t)
    (pos : At p base s t 64) (block : HasWord t 19 (conn s+1336)) :
    ∃ u, Path base t (savedLog base s) u ∧ u.mem = t.mem ∧ Resident p base s u ∧
      At p base s u 114 ∧ HasWord u 19 (conn s+1336) := by
  let t66 := set t (offset base 66) 10 (mappedBytes (view p t) (slot s 19) 8)
  obtain ⟨p64,a66⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 152 site64
    (d:=slot s 19) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inl (workGrant s (i:=19) (by decide))) (workAligned e (i:=19) (by decide))
  change At p base s t66 66 at a66
  have obs64 : observe (offset base 64) 64 t =
      ⟨offset base 64,fetchWidth (offset base 64) 64,[(.read,(stack s)+152,8)]⟩ := by rw [← reg2 h.sp];rfl
  rw [obs64] at p64
  have h66 : Resident p base s t66 := h.setReg (by decide) (by decide) a66.frame
  let t68 := jumped t66 (offset base 68) (offset base 114)
  obtain ⟨p66,a68⟩ := a66.go e (48) site66
    (dest:=114) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  change At p base s t68 114 at a68
  have h68 : Resident p base s t68 := h66.jump a68.frame
  have endReg19 : HasWord t68 19 (conn s+1336) := by
    refine HasWord.jump ?_
    refine HasWord.keep ?_ (by decide)
    exact block
  exact ⟨t68,(p64.trans p66),rfl,h68,a68,endReg19⟩

def movedLog (base : Address) (s : RAMMachine) : List Event :=
  [⟨offset base 146,fetchWidth (offset base 146) 146,[(.read,(stack s)+152,8)]⟩,
   quiet base 148,
   quiet base 196]

theorem movedPath (e : Entry p base s perm) (h : Resident p base s t)
    (pos : At p base s t 146) (block : HasWord t 19 (conn s+1336)) :
    ∃ u, Path base t (movedLog base s) u ∧ u.mem = t.mem ∧ Resident p base s u ∧
      At p base s u 198 ∧ HasWord u 19 (conn s+1336) ∧ HasWord u 20 0 := by
  let t148 := set t (offset base 148) 10 (mappedBytes (view p t) (slot s 19) 8)
  obtain ⟨p146,a148⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 152 site146
    (d:=slot s 19) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inl (workGrant s (i:=19) (by decide))) (workAligned e (i:=19) (by decide))
  change At p base s t148 148 at a148
  have obs146 : observe (offset base 146) 146 t =
      ⟨offset base 146,fetchWidth (offset base 146) 146,[(.read,(stack s)+152,8)]⟩ := by rw [← reg2 h.sp];rfl
  rw [obs146] at p146
  have h148 : Resident p base s t148 := h.setReg (by decide) (by decide) a148.frame
  let t150 := jumped t148 (offset base 150) (offset base 196)
  obtain ⟨p148,a150⟩ := a148.go e (48) site148
    (dest:=196) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  change At p base s t150 196 at a150
  have h150 : Resident p base s t150 := h148.jump a150.frame
  let t198 := set t150 (offset base 198) 20 (0)
  obtain ⟨p196,a198⟩ := a150.addi e (zero t150) (.inl rfl) 20 (valid 20 (by decide)) (0) site196
  have val196 : (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = (0 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val196] at p196 a198
  change At p base s t198 198 at a198
  have h198 : Resident p base s t198 := h150.setReg (by decide) (by decide) a198.frame
  have endReg19 : HasWord t198 19 (conn s+1336) := by
    refine HasWord.keep ?_ (by decide)
    refine HasWord.jump ?_
    refine HasWord.keep ?_ (by decide)
    exact block
  have endReg20 : HasWord t198 20 (0) := by
    exact (wrote _ _ _ _ (by decide))
  exact ⟨t198,(p146.trans (p148.trans p196)),rfl,h198,a198,endReg19,endReg20⟩

def againLog (base : Address) (s : RAMMachine) : List Event :=
  [⟨offset base 264,fetchWidth (offset base 264) 264,[(.read,(stack s)+152,8)]⟩,
   quiet base 266,
   quiet base 314,
   quiet base 316,
   quiet base 318]

theorem againPath (e : Entry p base s perm) (h : Resident p base s t)
    (pos : At p base s t 264) (block : HasWord t 19 (conn s+1336)) (idx : HasWord t 20 0) :
    ∃ u, Path base t (againLog base s) u ∧ u.mem = t.mem ∧ Resident p base s u ∧
      At p base s u 198 ∧ HasWord u 19 (conn s+1336) ∧ HasWord u 20 1 := by
  let t266 := set t (offset base 266) 10 (mappedBytes (view p t) (slot s 19) 8)
  obtain ⟨p264,a266⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 152 site264
    (d:=slot s 19) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inl (workGrant s (i:=19) (by decide))) (workAligned e (i:=19) (by decide))
  change At p base s t266 266 at a266
  have obs264 : observe (offset base 264) 264 t =
      ⟨offset base 264,fetchWidth (offset base 264) 264,[(.read,(stack s)+152,8)]⟩ := by rw [← reg2 h.sp];rfl
  rw [obs264] at p264
  have h266 : Resident p base s t266 := h.setReg (by decide) (by decide) a266.frame
  let t268 := jumped t266 (offset base 268) (offset base 314)
  obtain ⟨p266,a268⟩ := a266.go e (48) site266
    (dest:=314) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  change At p base s t268 314 at a268
  have h268 : Resident p base s t268 := h266.jump a268.frame
  have r314x20 : HasWord t268 20 (0) := by
    refine HasWord.jump ?_
    refine HasWord.keep ?_ (by decide)
    exact idx
  let t316 := set t268 (offset base 316) 20 (1)
  obtain ⟨p314,a316⟩ := a268.addi e r314x20 (.inr (valid 20 (by decide))) 20 (valid 20 (by decide)) (1) site314
  have val314 : (0 : Address) + sign_extend (m:=64) (1 : BitVec 12) = (1 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val314] at p314 a316
  change At p base s t316 316 at a316
  have h316 : Resident p base s t316 := h268.setReg (by decide) (by decide) a316.frame
  let t318 := set t316 (offset base 318) 5 (2)
  obtain ⟨p316,a318⟩ := a316.addi e (zero t316) (.inl rfl) 5 (valid 5 (by decide)) (2) site316
  have val316 : (0 : Address) + sign_extend (m:=64) (2 : BitVec 12) = (2 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val316] at p316 a318
  change At p base s t318 318 at a318
  have h318 : Resident p base s t318 := h316.setReg (by decide) (by decide) a318.frame
  have r318x20 : HasWord t318 20 (1) := by
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have r318x5 : HasWord t318 5 (2) := by
    exact (wrote _ _ _ _ (by decide))
  let t322 := jumped t318 (offset base 322) (offset base 198)
  obtain ⟨p318,a322⟩ := a318.bltu e r318x20 (.inr (valid 20 (by decide))) r318x5 (.inr (valid 5 (by decide))) (-120) site318
    (dest:=198) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [show decide ((1 : Address).toNat < (2 : Address).toNat) = true by decide,if_true] at p318 a322
  change At p base s t322 198 at a322
  have h322 : Resident p base s t322 := h318.jump a322.frame
  have endReg19 : HasWord t322 19 (conn s+1336) := by
    refine HasWord.jump ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.jump ?_
    refine HasWord.keep ?_ (by decide)
    exact block
  have endReg20 : HasWord t322 20 (1) := by
    refine HasWord.jump ?_
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  exact ⟨t322,(p264.trans (p266.trans (p314.trans (p316.trans p318)))),rfl,h322,a322,endReg19,endReg20⟩


theorem donePath (e : Entry p base s perm) (h : Resident p base s t)
    (pos : At p base s t 264) (block : HasWord t 19 (conn s+1336)) (idx : HasWord t 20 1) :
    ∃ u, Path base t (againLog base s) u ∧ u.mem = t.mem ∧ Resident p base s u ∧
      At p base s u 322 ∧ HasWord u 19 (conn s+1336) := by
  let t266 := set t (offset base 266) 10 (mappedBytes (view p t) (slot s 19) 8)
  obtain ⟨p264,a266⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 152 site264
    (d:=slot s 19) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (.inl (workGrant s (i:=19) (by decide))) (workAligned e (i:=19) (by decide))
  change At p base s t266 266 at a266
  have obs264 : observe (offset base 264) 264 t =
      ⟨offset base 264,fetchWidth (offset base 264) 264,[(.read,(stack s)+152,8)]⟩ := by rw [← reg2 h.sp];rfl
  rw [obs264] at p264
  have h266 : Resident p base s t266 := h.setReg (by decide) (by decide) a266.frame
  let t268 := jumped t266 (offset base 268) (offset base 314)
  obtain ⟨p266,a268⟩ := a266.go e (48) site266
    (dest:=314) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  change At p base s t268 314 at a268
  have h268 : Resident p base s t268 := h266.jump a268.frame
  have r314x20 : HasWord t268 20 (1) := by
    refine HasWord.jump ?_
    refine HasWord.keep ?_ (by decide)
    exact idx
  let t316 := set t268 (offset base 316) 20 (2)
  obtain ⟨p314,a316⟩ := a268.addi e r314x20 (.inr (valid 20 (by decide))) 20 (valid 20 (by decide)) (1) site314
  have val314 : (1 : Address) + sign_extend (m:=64) (1 : BitVec 12) = (2 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val314] at p314 a316
  change At p base s t316 316 at a316
  have h316 : Resident p base s t316 := h268.setReg (by decide) (by decide) a316.frame
  let t318 := set t316 (offset base 318) 5 (2)
  obtain ⟨p316,a318⟩ := a316.addi e (zero t316) (.inl rfl) 5 (valid 5 (by decide)) (2) site316
  have val316 : (0 : Address) + sign_extend (m:=64) (2 : BitVec 12) = (2 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val316] at p316 a318
  change At p base s t318 318 at a318
  have h318 : Resident p base s t318 := h316.setReg (by decide) (by decide) a318.frame
  have r318x20 : HasWord t318 20 (2) := by
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have r318x5 : HasWord t318 5 (2) := by
    exact (wrote _ _ _ _ (by decide))
  let t322 := skipped t318 (offset base 322)
  obtain ⟨p318,a322⟩ := a318.bltu e r318x20 (.inr (valid 20 (by decide))) r318x5 (.inr (valid 5 (by decide))) (-120) site318
    (dest:=198) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [show decide ((2 : Address).toNat < (2 : Address).toNat) = false by decide,if_false] at p318 a322
  change At p base s t322 322 at a322
  have h322 : Resident p base s t322 := h318.skip a322.frame
  have endReg19 : HasWord t322 19 (conn s+1336) := by
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.jump ?_
    refine HasWord.keep ?_ (by decide)
    exact block
  exact ⟨t322,(p264.trans (p266.trans (p314.trans (p316.trans p318)))),rfl,h322,a322,endReg19⟩

end Quic.KeyUpdate.RISCV64
