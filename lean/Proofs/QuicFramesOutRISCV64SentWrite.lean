import Proofs.QuicFramesOutRISCV64CommitCursor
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


open Quic.StreamFree.Registered (written)
variable {t : RAMMachine}

def sentWriteLog (b : Buffers) : List Event :=
  [⟨address b.entry 752,fetchWidth (address b.entry 752) 752,[(.read,cell .linuxRV b 192,8)]⟩,
   ⟨address b.entry 754,fetchWidth (address b.entry 754) 754,[(.read,cell .linuxRV b 200,8)]⟩,
   ⟨address b.entry 756,fetchWidth (address b.entry 756) 756,[]⟩,
   ⟨address b.entry 760,fetchWidth (address b.entry 760) 760,[(.write,b.sprec+384,8)]⟩]

theorem sentWriteScope (e : Loaded l a) : Scoped .linuxRV a.b (sentWriteLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 752)
    (by change 752 + _ ≤ 1012;have := (fw 752).2;omega) (fw 752).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 192,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) (g.frameWord (off := 192) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 754)
    (by change 754 + _ ≤ 1012;have := (fw 754).2;omega) (fw 754).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 200,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) (g.frameWord (off := 200) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 756)
    (by change 756 + _ ≤ 1012;have := (fw 756).2;omega) (fw 756).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 760)
    (by change 760 + _ ≤ 1012;have := (fw 760).2;omega) (fw 760).1 (singleAccess
      (x := (.write,a.b.sprec+384,8)) (Field.crypto.write a.b .linuxRV))) ?_
  exact .empty

theorem sentWrite (e : Loaded l a) (h : Active l a s 752 (payloadEnd a.b q))
    (bank : Installed .linuxRV a.b m (bytes a s) (cryptoSlots a q)) :
    ∃ t, Path engine .linuxRV a.b (sentWriteLog a.b) s t ∧
      Active l a t 764 (payloadEnd a.b q) ∧
      HasWord t 5 q.sent.toBitVec ∧ HasWord t 28 (sendWord a.b q) ∧
      Installed .linuxRV a.b (written m (a.b.sprec+384) (q.sent.toBitVec + sendWord a.b q)) (bytes a t) (dataSlots a) := by
  have g := e.geometry
  have wr : writes .linuxRV a.b (a.b.sprec+384) 8 := Field.crypto.write _ _
  have hit0 : (192,q.sent.toBitVec) ∈ cryptoSlots a q := .tail _ (.head _)
  have hit1 : (200,sendWord a.b q) ∈ cryptoSlots a q := .head _
  have h0 := h
  have p0 := h.atSite
  have ok0 : canRead a.b (cell .linuxRV a.b 192) 8 :=
    ⟨by decide,(wordSlot g (d := 192) (by decide) (by decide)).1.2.1,bank.cellRead g hit0⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 5) (by decide +kernel)
    (inst752 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h0.sp 192 rfl (cell .linuxRV a.b 192) rfl ok0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have word0 : mappedBytes (mapping a s) (cell .linuxRV a.b 192) 8 = q.sent.toBitVec :=
    (mappedWord (bank.cellValid g hit0) rfl).trans (bank.value _ _ hit0)
  rw [word0] at mv0 p1
  let u1 := regStep l.actualEntry 752 s 5 (q.sent.toBitVec)
  change At (a := a) l u1 754 at p1
  have h1 : Active l a u1 754 (payloadEnd a.b q) := h0.regNext p1 (by decide)
  have arg1 : HasWord u1 5 (q.sent.toBitVec) := word_set (validReg _ (by decide)) _
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 752,fetchWidth (address l.actualEntry 752) 752,[(.read,reg s .x2+192,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h0.sp] at r0
  have ok1 : canRead a.b (cell .linuxRV a.b 200) 8 :=
    ⟨by decide,(wordSlot g (d := 200) (by decide) (by decide)).1.2.1,bank.cellRead g hit1⟩
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 28) (by decide +kernel)
    (inst754 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h1.sp 200 rfl (cell .linuxRV a.b 200) rfl ok1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have word1 : mappedBytes (mapping a u1) (cell .linuxRV a.b 200) 8 = sendWord a.b q :=
    (mappedWord (bank.cellValid g hit1) rfl).trans (bank.value _ _ hit1)
  rw [word1] at mv1 p2
  let u2 := regStep l.actualEntry 754 u1 28 (sendWord a.b q)
  change At (a := a) l u2 756 at p2
  have h2 : Active l a u2 756 (payloadEnd a.b q) := h1.regNext p2 (by decide)
  have arg2 : HasWord u2 28 (sendWord a.b q) := word_set (validReg _ (by decide)) _
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 754,fetchWidth (address l.actualEntry 754) 754,[(.read,reg u1 .x2+200,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 h1.sp] at r1
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 5) (rhs := 28) (dst := 6) (by decide +kernel)
    (inst756 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _
    (arg1.regKeep (by decide)) arg2 rfl
  let u3 := regStep l.actualEntry 756 u2 6 (q.sent.toBitVec + sendWord a.b q)
  change At (a := a) l u3 760 at p3
  have h3 : Active l a u3 760 (payloadEnd a.b q) := h2.regNext p3 (by decide)
  have sum : HasWord u3 6 (q.sent.toBitVec + sendWord a.b q) := word_set (validReg _ (by decide)) _
  have permit : canWrite a.b (a.b.sprec+384) 8 :=
    ⟨by decide,g.spaceAligned (i := 384) (by decide) (by decide),wr⟩
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 24) (src := 6) (by decide +kernel)
    (inst760 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.sprec+384) h3.sprec sum 384 rfl rfl permit permit.2.1
  let t := storeStep l.actualEntry 760 u3 (a.physical (a.b.sprec+384)) 8 ((q.sent.toBitVec + sendWord a.b q).setWidth (8*8))
  change At (a := a) l t 764 at p4
  have wrote : bytes a t = written (bytes a s) (a.b.sprec+384) (q.sent.toBitVec + sendWord a.b q) :=
    slot_store (s := u3) (w := q.sent.toBitVec + sendWord a.b q) (off := 760) e ⟨permit,g.writeValid wr⟩
  have src : reg u3 .x24 = a.b.sprec := by
    have eq : u3.regs.get? .x24 = some a.b.sprec := h3.sprec
    simp [reg,eq]
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 760,fetchWidth (address l.actualEntry 760) 760,
      [(.write,reg u3 .x24+384,8)]⟩] u3 t at r3
  rw [src,← e.located.entry] at r3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 756,fetchWidth (address l.actualEntry 756) 756,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  exact ⟨_,r0.append (r1.append (r2.append r3)),h3.storeNext p4,
    ((arg1.regKeep (by decide)).regKeep (by decide)).storeKeep,(arg2.regKeep (by decide)).storeKeep,
    bank.drop.drop.writeState g (Field.crypto.valid g) wrote⟩

end Quic.FramesOut.RISCV64
