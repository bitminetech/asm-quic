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


theorem workTemp {i : Nat} {next d : Address} (e : Entry p base s perm) (lo : 18 ≤ i) (hi : i < 20) :
    Quic.ExpandLabel.collect (view p (store p t next (slot s i) 8 d)).byteAt (tmp s) 32 =
      Quic.ExpandLabel.collect (view p t).byteAt (tmp s) 32 := by
  apply Quic.ExpandLabel.collect_eq
  intro j hj
  apply outside e (workGrant s hi)
  intro k hk eq
  change offset (stack s) 112 + BitVec.ofNat 64 j = offset (stack s) (8 * i) + BitVec.ofNat 64 k at eq
  rw [addOffset,addOffset] at eq
  have := offsetInj (by omega) (by omega) eq
  omega

def sealLog (base : Address) (s : RAMMachine) : List Event :=
  [quiet base 236,
   quiet base 238,
   quiet base 240,
   ⟨offset base 244,fetchWidth (offset base 244) 244,[(.write,(stack s)+144,8)]⟩,
   quiet base 246,
   ⟨offset base 248,fetchWidth (offset base 248) 248,[(.write,(stack s)+152,8)]⟩,
   quiet base 250,
   quiet base 254,
   quiet base 256,
   quiet base 258,
   quiet base 260]

theorem sealPath {i : Nat} (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 236) (dst : HasWord t 21 (field (pointers base s) i))
    (al : (field (pointers base s) i ||| (tmp s)) &&& 7#64 = 0) :
    ∃ u, Path base t (sealLog base s) u ∧
      ReadyCopy p base s u (tmp s) i 32 264 ∧
      Outside (bottom s) 1984 (view p t).byteAt (view p u).byteAt ∧
      Quic.ExpandLabel.collect (view p u).byteAt (tmp s) 32 = Quic.ExpandLabel.collect (view p t).byteAt (tmp s) 32 ∧
      (∀ {z}, HasWord t 19 z → HasWord u 19 z) ∧
      (∀ {z}, HasWord t 20 z → HasWord u 20 z) := by
  let t238 := set t (offset base 238) 10 (field (pointers base s) i)
  obtain ⟨p236,a238⟩ := pos.addReg e (zero t) dst (.inl rfl) (.inr (valid 21 (by decide))) 10 (valid 10 (by decide)) site236
  have val236 : (0 : Address) + (field (pointers base s) i : Address) = (field (pointers base s) i : Address) := by
    exact BitVec.zero_add _
  rw [val236] at p236 a238
  change At p base s t238 238 at a238
  have h238 : Resident p base s t238 := h.setReg (by decide) (by decide) a238.frame
  let t240 := set t238 (offset base 240) 11 (tmp s)
  obtain ⟨p238,a240⟩ := a238.addi e h238.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) (112) site238
  have val238 : (stack s : Address) + sign_extend (m:=64) (112 : BitVec 12) = (tmp s : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val238] at p238 a240
  change At p base s t240 240 at a240
  have h240 : Resident p base s t240 := h238.setReg (by decide) (by decide) a240.frame
  let t244 := set t240 (offset base 244) 12 (32)
  obtain ⟨p240,a244⟩ := a240.addi e (zero t240) (.inl rfl) 12 (valid 12 (by decide)) (32) site240
  have val240 : (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = (32 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val240] at p240 a244
  change At p base s t244 244 at a244
  have h244 : Resident p base s t244 := h240.setReg (by decide) (by decide) a244.frame
  have r244x12 : HasWord t244 12 (32) := by
    exact (wrote _ _ _ _ (by decide))
  let t246 := store p t244 (offset base 246) (slot s 18) 8 (32)
  obtain ⟨p244,a246⟩ := a244.store8 e h244.sp r244x12 (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide))) 144 site244
    (d:=slot s 18) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (workGrant s (i:=18) (by decide)) (workAligned e (i:=18) (by decide))
  change At p base s t246 246 at a246
  have obs244 : observe (offset base 244) 244 t244 =
      ⟨offset base 244,fetchWidth (offset base 244) 244,[(.write,(stack s)+144,8)]⟩ := by rw [← reg2 h244.sp];rfl
  rw [obs244] at p244
  have h246 : Resident p base s t246 := h244.work e (i:=18) (by decide) (by decide) a246.frame
  have r246x12 : HasWord t246 12 (32) := by
    refine HasWord.stored ?_
    exact (wrote _ _ _ _ (by decide))
  have r246x10 : HasWord t246 10 (field (pointers base s) i) := by
    refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t248 := set t246 (offset base 248) 12 ((32 : Address) + (field (pointers base s) i : Address))
  obtain ⟨p246,a248⟩ := a246.addReg e r246x12 r246x10 (.inr (valid 12 (by decide))) (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site246
  change At p base s t248 248 at a248
  have h248 : Resident p base s t248 := h246.setReg (by decide) (by decide) a248.frame
  have r248x12 : HasWord t248 12 ((32 : Address) + (field (pointers base s) i : Address)) := by
    exact (wrote _ _ _ _ (by decide))
  let t250 := store p t248 (offset base 250) (slot s 19) 8 ((32 : Address) + (field (pointers base s) i : Address))
  obtain ⟨p248,a250⟩ := a248.store8 e h248.sp r248x12 (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide))) 152 site248
    (d:=slot s 19) (by first | rfl | simp only [field,pointers,atByte,BitVec.add_assoc] <;> rfl)
    (workGrant s (i:=19) (by decide)) (workAligned e (i:=19) (by decide))
  change At p base s t250 250 at a250
  have obs248 : observe (offset base 248) 248 t248 =
      ⟨offset base 248,fetchWidth (offset base 248) 248,[(.write,(stack s)+152,8)]⟩ := by rw [← reg2 h248.sp];rfl
  rw [obs248] at p248
  have h250 : Resident p base s t250 := h248.work e (i:=19) (by decide) (by decide) a250.frame
  have r250x10 : HasWord t250 10 (field (pointers base s) i) := by
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have r250x11 : HasWord t250 11 (tmp s) := by
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  let t254 := set t250 (offset base 254) 12 ((field (pointers base s) i : Address) ||| (tmp s : Address))
  obtain ⟨p250,a254⟩ := a250.orReg e r250x10 r250x11 (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide))) 12 (valid 12 (by decide)) site250
  change At p base s t254 254 at a254
  have h254 : Resident p base s t254 := h250.setReg (by decide) (by decide) a254.frame
  have r254x12 : HasWord t254 12 ((field (pointers base s) i : Address) ||| (tmp s : Address)) := by
    exact (wrote _ _ _ _ (by decide))
  let t256 := set t254 (offset base 256) 12 (0)
  obtain ⟨p254,a256⟩ := a254.andi e r254x12 (valid 12 (by decide)) 7 site254
  have val254 : ((field (pointers base s) i : Address) ||| (tmp s : Address) : Address) &&& sign_extend (m:=64) (7 : BitVec 12) = (0 : Address) := by
    exact al
  rw [val254] at p254 a256
  change At p base s t256 256 at a256
  have h256 : Resident p base s t256 := h254.setReg (by decide) (by decide) a256.frame
  have r256x12 : HasWord t256 12 (0) := by
    exact (wrote _ _ _ _ (by decide))
  let t258 := skipped t256 (offset base 258)
  obtain ⟨p256,a258⟩ := a256.branch e r256x12 (.inr (valid 12 (by decide))) (zero t256) (.inl rfl) .ne (12) site256
    (dest:=268) (by simp only [offset,sign_extend,BitVec.add_assoc] <;> rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,not_true_eq_false,decide_false,if_false] at p256 a258
  change At p base s t258 258 at a258
  have h258 : Resident p base s t258 := h256.skip a258.frame
  let t260 := set t258 (offset base 260) 12 (offset (stack s) 144)
  obtain ⟨p258,a260⟩ := a258.addi e h258.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) (144) site258
  have val258 : (stack s : Address) + sign_extend (m:=64) (144 : BitVec 12) = (offset (stack s) 144 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val258] at p258 a260
  change At p base s t260 260 at a260
  have h260 : Resident p base s t260 := h258.setReg (by decide) (by decide) a260.frame
  have p260 := a260.invoke (target:=copyPC base) (by have := e.copyAlign;omega) e site260
    (by simp only [copyPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let t264 := invoked base (copyPC base) 264 t260
  have h264 : Prepared p base s t264 264 := h260.invoked a260 _ (by decide) (by decide) _
  have endReg10 : HasWord t264 10 (field (pointers base s) i) := by
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg11 : HasWord t264 11 (tmp s) := by
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg12 : HasWord t264 12 (offset (stack s) 144) := by
    refine invokedWord ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have count : mappedBytes (view p t250) (slot s 18) 8 = 32 :=
    (workOther (t:=t248) (next:=(offset base 250)) (d:=(32 : Address) + (field (pointers base s) i : Address)) e (i:=19) (j:=18) (by decide) (by decide) (by decide)).trans
      (storedWord e (workGrant s (i:=18) (by decide)) _)
  have outside1 : Outside (bottom s) 1984 (view p t).byteAt (view p t246).byteAt :=
    workOutside (t:=t244) (next:=(offset base 246)) (d:=32) e (i:=18) (by decide)
  have outside2 : Outside (bottom s) 1984 (view p t246).byteAt (view p t250).byteAt :=
    workOutside (t:=t248) (next:=(offset base 250)) (d:=(32 : Address) + (field (pointers base s) i : Address)) e (i:=19) (by decide)
  refine ⟨t264,(p236.trans (p238.trans (p240.trans (p244.trans (p246.trans (p248.trans (p250.trans (p254.trans (p256.trans (p258.trans p260)))))))))),⟨h264,read_put _ _ _,endReg10,endReg11,endReg12,count⟩,outside1.trans outside2,?_,?_,?_⟩
  · exact (workTemp (t:=t248) (next:=(offset base 250)) (d:=(32 : Address) + (field (pointers base s) i : Address)) e (i:=19) (by decide) (by decide)).trans
      (workTemp (t:=t244) (next:=(offset base 246)) (d:=32) e (i:=18) (by decide) (by decide))
  · intro z hz
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact hz
  · intro z hz
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    refine HasWord.skip ?_
    iterate 2 refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    refine HasWord.keep ?_ (by decide)
    refine HasWord.stored ?_
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact hz

end Quic.KeyUpdate.RISCV64
