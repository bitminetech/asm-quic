import Proofs.QuicFramesOutPair
import Proofs.QuicFramesOutRISCV64PairSites
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)

def pairLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 646,fetchWidth (address b.entry 646) 646,[(.read,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 648,fetchWidth (address b.entry 648) 648,[(.read,scratchAt .linuxRV b 8,1)]⟩,
   ⟨address b.entry 652,fetchWidth (address b.entry 652) 652,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 656,fetchWidth (address b.entry 656) 656,[(.read,scratchAt .linuxRV b 8+1,1)]⟩,
   ⟨address b.entry 660,fetchWidth (address b.entry 660) 660,[(.write,b.atByte n+1,1)]⟩,
   ⟨address b.entry 664,fetchWidth (address b.entry 664) 664,[]⟩]

theorem pairScope (e : Loaded l a) (fit : a.b.start+n+2 ≤ 1184) : Scoped .linuxRV a.b (pairLog a.b n) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 646)
    (by change 646 + _ ≤ 1012;have := (fw 646).2;omega) (fw 646).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 128,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) (g.frameWord (off := 128) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 648)
    (by change 648 + _ ≤ 1012;have := (fw 648).2;omega) (fw 648).1 (singleAccess
      (x := (.read,scratchAt .linuxRV a.b 8,1)) ((lengthReads g).1))) ?_
  refine Scoped.cons (g.observed (d := 652)
    (by change 652 + _ ≤ 1012;have := (fw 652).2;omega) (fw 652).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 656)
    (by change 656 + _ ≤ 1012;have := (fw 656).2;omega) (fw 656).1 (singleAccess
      (x := (.read,scratchAt .linuxRV a.b 8+1,1)) ((lengthReads g).2))) ?_
  refine Scoped.cons (g.observed (d := 660)
    (by change 660 + _ ≤ 1012;have := (fw 660).2;omega) (fw 660).1 (singleAccess
      (x := (.write,a.b.atByte n+1,1)) (by rw [atByte_next];exact g.atByteWrite (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 664)
    (by change 664 + _ ≤ 1012;have := (fw 664).2;omega) (fw 664).1 noAccess) ?_
  exact .empty

theorem pairRoom (go : emitCrypto a.b q = true) :
    a.b.start + offsetEnd a.b q + 2 + sendCount a.b q ≤ 1184 := by
  have room : 11 < 1184 - (a.b.start + q.app.wire.length) :=
    ((cryptoCondition a.b (bytes a a.initial) q).mp go).2.2
  have := VarField.offset.small a.b
  unfold offsetEnd sendCount free
  omega

theorem writePair (e : Loaded l a) (w : AfterLength l a s q) (go : emitCrypto a.b q = true) :
    let n := offsetEnd a.b q
    ∃ t, Path engine .linuxRV a.b (pairLog a.b n) s t ∧
      Active l a t 666 (sizeCursor a.b q) ∧
      HasWord t 10 (a.b.atByte (n+2)) ∧
      Placed (bytes a s) (bytes a t) (a.b.atByte n) (lengthBytes a.b q) := by
  intro n
  have h := w.active
  have g := e.geometry
  have fit : a.b.start+n+2 ≤ 1184 := Nat.le_trans (Nat.le_add_right _ _) (pairRoom go)
  obtain ⟨m,bank,view⟩ := w.state
  have hit : (128,a.b.atByte n) ∈ sizeSlots a q := .head _
  have p0 := h.atSite
  have ok : canRead a.b (cell .linuxRV a.b 128) 8 :=
    ⟨by decide,(wordSlot g (d := 128) (by decide) (by decide)).1.2.1,bank.cellRead g hit⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst646 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 128 rfl (cell .linuxRV a.b 128) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have get : mappedBytes (mapping a s) (cell .linuxRV a.b 128) 8 = a.b.atByte n :=
    (mappedWord (bank.cellValid g hit) rfl).trans (bank.value _ _ hit)
  rw [get] at mv0 p1
  let u1 := regStep l.actualEntry 646 s 10 (a.b.atByte n)
  change At (a := a) l u1 648 at p1
  have h1 : Active l a u1 648 (sizeCursor a.b q) := h.regNext p1 (by decide)
  have dst1 : HasWord u1 10 (a.b.atByte n) := word_set (validReg _ (by decide)) _
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 646,fetchWidth (address l.actualEntry 646) 646,[(.read,reg s .x2+128,8)]⟩] s u1 at r0
  rw [reg2 h.sp] at r0
  have read0 : canRead a.b (scratchAt .linuxRV a.b 8) 1 :=
    ⟨by decide,Nat.mod_one _,(lengthReads g).1⟩
  have write0 : canWrite a.b (a.b.atByte n) 1 := by
    exact ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  have slot0 : a.b.fp .linuxRV+120 = scratchAt .linuxRV a.b 8 := by rfl
  obtain ⟨mv1,p2⟩ := one_load1 e p1 (src := 2) (dst := 12) (by decide +kernel)
    (inst648 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h1.sp 120 rfl (scratchAt .linuxRV a.b 8) slot0 read0 (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [readByte] at mv1 p2
  let x0 := bytes a u1 (scratchAt .linuxRV a.b 8).toNat
  let u2 := regStep l.actualEntry 648 u1 12 (x0.toBitVec.zeroExtend 64)
  change At (a := a) l u2 652 at p2
  have h2 : Active l a u2 652 (sizeCursor a.b q) := h1.regNext p2 (by decide)
  have value0 : HasWord u2 12 (x0.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have dst2 : HasWord u2 10 (a.b.atByte n) := dst1.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_store1 e p2 (base := 10) (src := 12) (by decide +kernel)
    (inst652 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.atByte n) dst2 value0 0 rfl (BitVec.add_zero _) write0 write0.2.1
  have trunc0 : (x0.toBitVec.zeroExtend 64).setWidth (8*1) = x0.toBitVec := by simp
  rw [trunc0] at mv2 p3
  let u3 := storeStep l.actualEntry 652 u2 (a.physical (a.b.atByte n)) 1 x0.toBitVec
  change At (a := a) l u3 656 at p3
  have h3 : Active l a u3 656 (sizeCursor a.b q) := h2.storeNext p3
  have dst3 : HasWord u3 10 (a.b.atByte n) := dst2.storeKeep
  have wrote0 : ByteWrite (bytes a s) (bytes a u3) (a.b.atByte n) x0 :=
    byteWrite e (stage l.actualEntry 652 u2) write0 x0.toBitVec
  have r1 := mv1.path
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 648,fetchWidth (address l.actualEntry 648) 648,
    [(.read,reg u1 .x2+120,1)]⟩] u1 u2 at r1
  change Path engine .linuxRV a.b [⟨address l.actualEntry 652,fetchWidth (address l.actualEntry 652) 652,
    [(.write,reg u2 .x10,1)]⟩] u2 u3 at r2
  have dest0 : reg u2 .x10 = a.b.atByte n := by
    have eq : u2.regs.get? .x10 = some (a.b.atByte n) := dst2
    simp [reg,eq]
  rw [reg2 h1.sp,slot0] at r1
  rw [dest0] at r2
  have read1 : canRead a.b (scratchAt .linuxRV a.b 8+1) 1 :=
    ⟨by decide,Nat.mod_one _,(lengthReads g).2⟩
  have write1 : canWrite a.b (a.b.atByte n+1) 1 := by
    rw [atByte_next]
    exact ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  have slot1 : a.b.fp .linuxRV+121 = scratchAt .linuxRV a.b 8+1 := by unfold scratchAt cell;rw [BitVec.add_assoc];rfl
  obtain ⟨mv3,p4⟩ := one_load1 e p3 (src := 2) (dst := 12) (by decide +kernel)
    (inst656 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h3.sp 121 rfl (scratchAt .linuxRV a.b 8+1) slot1 read1 (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [readByte] at mv3 p4
  let x1 := bytes a u3 (scratchAt .linuxRV a.b 8+1).toNat
  let u4 := regStep l.actualEntry 656 u3 12 (x1.toBitVec.zeroExtend 64)
  change At (a := a) l u4 660 at p4
  have h4 : Active l a u4 660 (sizeCursor a.b q) := h3.regNext p4 (by decide)
  have value1 : HasWord u4 12 (x1.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have dst4 : HasWord u4 10 (a.b.atByte n) := dst3.regKeep (by decide)
  obtain ⟨mv4,p5⟩ := one_store1 e p4 (base := 10) (src := 12) (by decide +kernel)
    (inst660 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.atByte n+1) dst4 value1 1 rfl rfl write1 write1.2.1
  have trunc1 : (x1.toBitVec.zeroExtend 64).setWidth (8*1) = x1.toBitVec := by simp
  rw [trunc1] at mv4 p5
  let u5 := storeStep l.actualEntry 660 u4 (a.physical (a.b.atByte n+1)) 1 x1.toBitVec
  change At (a := a) l u5 664 at p5
  have h5 : Active l a u5 664 (sizeCursor a.b q) := h4.storeNext p5
  have dst5 : HasWord u5 10 (a.b.atByte n) := dst4.storeKeep
  have wrote1 : ByteWrite (bytes a u3) (bytes a u5) (a.b.atByte n+1) x1 :=
    byteWrite e (stage l.actualEntry 660 u4) write1 x1.toBitVec
  have r3 := mv3.path
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 656,fetchWidth (address l.actualEntry 656) 656,
    [(.read,reg u3 .x2+121,1)]⟩] u3 u4 at r3
  change Path engine .linuxRV a.b [⟨address l.actualEntry 660,fetchWidth (address l.actualEntry 660) 660,
    [(.write,reg u4 .x10+1,1)]⟩] u4 u5 at r4
  have dest1 : reg u4 .x10 = a.b.atByte n := by
    have eq : u4.regs.get? .x10 = some (a.b.atByte n) := dst4
    simp [reg,eq]
  rw [reg2 h3.sp,slot1] at r3
  rw [dest1] at r4
  obtain ⟨step,p6⟩ := one_addi e p5 (src := 10) (dst := 10) (by decide +kernel)
    (inst664 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ dst5 2 rfl
  let t := regStep l.actualEntry 664 u5 10 (a.b.atByte n+2)
  change At (a := a) l t 666 at p6
  refine ⟨t,?_,h5.regNext p6 (by decide),?_,w.pair.transfer g fit wrote0 wrote1⟩
  · rw [pairLog,e.located.entry]
    exact r0.append (r1.append (r2.append (r3.append (r4.append step.path))))
  · rw [← atByte_add];exact word_set (validReg _ (by decide)) _

end Quic.FramesOut.RISCV64
