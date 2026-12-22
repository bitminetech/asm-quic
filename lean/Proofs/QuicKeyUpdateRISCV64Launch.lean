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


def index : Side → Address
  | .client => 0
  | .server => 1

def launchLog (base : Address) : List Event :=
  [quiet base 198,
   quiet base 202,
   quiet base 206,
   quiet base 208,
   quiet base 210,
   quiet base 214,
   quiet base 218,
   quiet base 220,
   quiet base 222,
   quiet base 224,
   quiet base 228,
   quiet base 232]

structure Launched (p : Placement) (base : Address) (s t : RAMMachine) (d : Side) : Prop
    extends ReadyExpand p base s t d 236 where
  block : HasWord t 19 (conn s+1336)
  idx : HasWord t 20 (index d)
  dst : HasWord t 21 (field (pointers base s) d.slot)

theorem launchPath {d : Side} (e : Entry p base s perm) (h : Resident p base s t)
    (pos : At p base s t 198) (block : HasWord t 19 (conn s+1336)) (idx : HasWord t 20 (index d)) :
    ∃ u, Path base t (launchLog base) u ∧ u.mem = t.mem ∧ Launched p base s u d := by
  let t202 := set t (offset base 202) 21 (conn s+1832)
  obtain ⟨p198,a202⟩ := pos.addi e h.owner (.inr (valid 9 (by decide))) 21 (valid 21 (by decide)) (1832) site198
  have val198 : (conn s : Address) + sign_extend (m:=64) (1832 : BitVec 12) = (conn s+1832 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val198] at p198 a202
  change At p base s t202 202 at a202
  have h202 : Resident p base s t202 := h.setReg (by decide) (by decide) a202.frame
  have r202x20 : HasWord t202 20 (index d) := by
    refine HasWord.keep ?_ (by decide)
    exact idx
  let t206 := set t202 (offset base 206) 5 ((index d : Address) <<< 5)
  obtain ⟨p202,a206⟩ := a202.slli e r202x20
  change At p base s t206 206 at a206
  have h206 : Resident p base s t206 := h202.setReg (by decide) (by decide) a206.frame
  have r206x21 : HasWord t206 21 (conn s+1832) := by
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have r206x5 : HasWord t206 5 ((index d : Address) <<< 5) := by
    exact (wrote _ _ _ _ (by decide))
  let t208 := set t206 (offset base 208) 21 (field (pointers base s) d.slot)
  obtain ⟨p206,a208⟩ := a206.addReg e r206x21 r206x5 (.inr (valid 21 (by decide))) (.inr (valid 5 (by decide))) 21 (valid 21 (by decide)) site206
  have val206 : (conn s+1832 : Address) + ((index d : Address) <<< 5 : Address) = (field (pointers base s) d.slot : Address) := by
    cases d <;> simp only [index,Side.slot,field,atByte,pointers,BitVec.add_assoc] <;> rfl
  rw [val206] at p206 a208
  change At p base s t208 208 at a208
  have h208 : Resident p base s t208 := h206.setReg (by decide) (by decide) a208.frame
  have r208x21 : HasWord t208 21 (field (pointers base s) d.slot) := by
    exact (wrote _ _ _ _ (by decide))
  let t210 := set t208 (offset base 210) 10 (field (pointers base s) d.slot)
  obtain ⟨p208,a210⟩ := a208.addReg e (zero t208) r208x21 (.inl rfl) (.inr (valid 21 (by decide))) 10 (valid 10 (by decide)) site208
  have val208 : (0 : Address) + (field (pointers base s) d.slot : Address) = (field (pointers base s) d.slot : Address) := by
    exact BitVec.zero_add _
  rw [val208] at p208 a210
  change At p base s t210 210 at a210
  have h210 : Resident p base s t210 := h208.setReg (by decide) (by decide) a210.frame
  let t214 := set t210 (offset base 214) 11 (offset base 210 + 12288)
  obtain ⟨p210,a214⟩ := a210.upper e site210
  change At p base s t214 214 at a214
  have h214 : Resident p base s t214 := h210.setReg (by decide) (by decide) a214.frame
  have r214x11 : HasWord t214 11 (offset base 210 + 12288) := by
    exact (wrote _ _ _ _ (by decide))
  let t218 := set t214 (offset base 218) 11 (base+13839)
  obtain ⟨p214,a218⟩ := a214.addi e r214x11 (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) (1341) site214
  have val214 : (offset base 210 + 12288 : Address) + sign_extend (m:=64) (1341 : BitVec 12) = (base+13839 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val214] at p214 a218
  change At p base s t218 218 at a218
  have h218 : Resident p base s t218 := h214.setReg (by decide) (by decide) a218.frame
  let t220 := set t218 (offset base 220) 12 (7)
  obtain ⟨p218,a220⟩ := a218.addi e (zero t218) (.inl rfl) 12 (valid 12 (by decide)) (7) site218
  have val218 : (0 : Address) + sign_extend (m:=64) (7 : BitVec 12) = (7 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val218] at p218 a220
  change At p base s t220 220 at a220
  have h220 : Resident p base s t220 := h218.setReg (by decide) (by decide) a220.frame
  let t222 := set t220 (offset base 222) 13 (0)
  obtain ⟨p220,a222⟩ := a220.addi e (zero t220) (.inl rfl) 13 (valid 13 (by decide)) (0) site220
  have val220 : (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = (0 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val220] at p220 a222
  change At p base s t222 222 at a222
  have h222 : Resident p base s t222 := h220.setReg (by decide) (by decide) a222.frame
  let t224 := set t222 (offset base 224) 14 (0)
  obtain ⟨p222,a224⟩ := a222.addi e (zero t222) (.inl rfl) 14 (valid 14 (by decide)) (0) site222
  have val222 : (0 : Address) + sign_extend (m:=64) (0 : BitVec 12) = (0 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val222] at p222 a224
  change At p base s t224 224 at a224
  have h224 : Resident p base s t224 := h222.setReg (by decide) (by decide) a224.frame
  let t228 := set t224 (offset base 228) 15 (32)
  obtain ⟨p224,a228⟩ := a224.addi e (zero t224) (.inl rfl) 15 (valid 15 (by decide)) (32) site224
  have val224 : (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = (32 : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val224] at p224 a228
  change At p base s t228 228 at a228
  have h228 : Resident p base s t228 := h224.setReg (by decide) (by decide) a228.frame
  let t232 := set t228 (offset base 232) 16 (tmp s)
  obtain ⟨p228,a232⟩ := a228.addi e h228.sp (.inr (valid 2 (by decide))) 16 (valid 16 (by decide)) (112) site228
  have val228 : (stack s : Address) + sign_extend (m:=64) (112 : BitVec 12) = (tmp s : Address) := by
    first | rfl | simp only [field,pointers,atByte,offset,tmp,BitVec.zero_add,BitVec.add_assoc] <;> rfl
  rw [val228] at p228 a232
  change At p base s t232 232 at a232
  have h232 : Resident p base s t232 := h228.setReg (by decide) (by decide) a232.frame
  have p232 := a232.invoke (target:=expandPC base) (by have := e.expandAlign;omega) e site232
    (by simp only [expandPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let t236 := invoked base (expandPC base) 236 t232
  have h236 : Prepared p base s t236 236 := h232.invoked a232 _ (by decide) (by decide) _
  have endReg10 : t236.regs.get? .x10 = some (field (pointers base s) d.slot) := by
    change HasWord t236 10 (field (pointers base s) d.slot)
    refine invokedWord ?_ (by decide)
    iterate 7 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg11 : t236.regs.get? .x11 = some (base+13839) := by
    change HasWord t236 11 (base+13839)
    refine invokedWord ?_ (by decide)
    iterate 5 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg12 : t236.regs.get? .x12 = some (7) := by
    change HasWord t236 12 (7)
    refine invokedWord ?_ (by decide)
    iterate 4 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg13 : t236.regs.get? .x13 = some (0) := by
    change HasWord t236 13 (0)
    refine invokedWord ?_ (by decide)
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg14 : t236.regs.get? .x14 = some (0) := by
    change HasWord t236 14 (0)
    refine invokedWord ?_ (by decide)
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg15 : t236.regs.get? .x15 = some (32) := by
    change HasWord t236 15 (32)
    refine invokedWord ?_ (by decide)
    refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg16 : t236.regs.get? .x16 = some (tmp s) := by
    change HasWord t236 16 (tmp s)
    refine invokedWord ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  have endReg19 : HasWord t236 19 (conn s+1336) := by
    refine invokedWord ?_ (by decide)
    iterate 11 refine HasWord.keep ?_ (by decide)
    exact block
  have endReg20 : HasWord t236 20 (index d) := by
    refine invokedWord ?_ (by decide)
    iterate 11 refine HasWord.keep ?_ (by decide)
    exact idx
  have endReg21 : HasWord t236 21 (field (pointers base s) d.slot) := by
    refine invokedWord ?_ (by decide)
    iterate 8 refine HasWord.keep ?_ (by decide)
    exact (wrote _ _ _ _ (by decide))
  refine ⟨t236,(p198.trans (p202.trans (p206.trans (p208.trans (p210.trans (p214.trans (p218.trans (p220.trans (p222.trans (p224.trans (p228.trans p232))))))))))),rfl,⟨h236,read_put _ _ _,?_⟩,endReg19,endReg20,endReg21⟩
  simp only [Quic.ExpandLabel.RISCV64.pointers,endReg10,endReg11,endReg12,endReg13,endReg14,endReg15,endReg16,Option.getD_some]
  rfl

end Quic.KeyUpdate.RISCV64
