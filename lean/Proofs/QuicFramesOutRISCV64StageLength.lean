import Proofs.QuicFramesOutRISCV64ThroughOffset
import Proofs.QuicFramesOutRISCV64LengthSites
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


def sizeCursor (_b : Buffers) (q : Quic.FramesOut.State) :=
  q.app.wire.length + 1

def sizeSlots (a : Invocation) (q : Quic.FramesOut.State) :=
  (128,a.b.atByte (offsetEnd a.b q))::(112,sendWord a.b q)::cryptoSlots a q

structure BeforeLength (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (q : Quic.FramesOut.State) : Prop where
  active : Active l a s 642 (sizeCursor a.b q)
  arg : HasWord s 10 (scratchAt .linuxRV a.b 0)
  out : HasWord s 11 (scratchAt .linuxRV a.b 8)
  state : ∃ m, Installed .linuxRV a.b m (bytes a s) (sizeSlots a q) ∧
    DataView .linuxRV a.b (bytes a a.initial) m (offsetState a.b q)

def stageLengthLog (b : Buffers) : List Event :=
  [⟨address b.entry 632,fetchWidth (address b.entry 632) 632,[(.read,cell .linuxRV b 200,8)]⟩,
   ⟨address b.entry 634,fetchWidth (address b.entry 634) 634,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 636,fetchWidth (address b.entry 636) 636,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 638,fetchWidth (address b.entry 638) 638,[]⟩,
   ⟨address b.entry 640,fetchWidth (address b.entry 640) 640,[]⟩]

theorem stageLengthScope (e : Loaded l a) : Scoped .linuxRV a.b (stageLengthLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 632)
    (by change 632 + _ ≤ 1012;have := (fw 632).2;omega) (fw 632).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 200,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) (g.frameWord (off := 200) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 634)
    (by change 634 + _ ≤ 1012;have := (fw 634).2;omega) (fw 634).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (g.cellWrite (i := 112) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 636)
    (by change 636 + _ ≤ 1012;have := (fw 636).2;omega) (fw 636).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 128,8)) (g.cellWrite (i := 128) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 638)
    (by change 638 + _ ≤ 1012;have := (fw 638).2;omega) (fw 638).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 640)
    (by change 640 + _ ≤ 1012;have := (fw 640).2;omega) (fw 640).1 noAccess) ?_
  exact .empty

theorem stageLength (e : Loaded l a) (ready : AfterOffset l a s q) :
    ∃ t, Path engine .linuxRV a.b (stageLengthLog a.b) s t ∧ BeforeLength l a t q := by
  have g := e.geometry
  have h := ready.active
  obtain ⟨m,bank,view⟩ := ready.state
  have hit : (200,sendWord a.b q) ∈ cryptoSlots a q := .head _
  have p0 := h.atSite
  have ok : canRead a.b (cell .linuxRV a.b 200) 8 :=
    ⟨by decide,(wordSlot g (d := 200) (by decide) (by decide)).1.2.1,bank.cellRead g hit⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 11) (by decide +kernel)
    (inst632 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 200 rfl (cell .linuxRV a.b 200) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have get : mappedBytes (mapping a s) (cell .linuxRV a.b 200) 8 = sendWord a.b q :=
    (mappedWord (bank.cellValid g hit) rfl).trans (bank.value _ _ hit)
  rw [get] at mv0 p1
  let u1 := regStep l.actualEntry 632 s 11 (sendWord a.b q)
  change At (a := a) l u1 634 at p1
  have h1 : Active l a u1 634 (sizeCursor a.b q) := h.regNext p1 (by decide)
  have w : HasWord u1 11 (sendWord a.b q) := word_set (validReg _ (by decide)) _
  have dst : HasWord u1 10 (a.b.atByte (offsetEnd a.b q)) := ready.dst.regKeep (by decide)
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 632,fetchWidth (address l.actualEntry 632) 632,[(.read,reg s .x2+200,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h.sp] at r0
  have slot1 := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 11) (by decide +kernel)
    (inst634 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) h1.sp w 112 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 634 u1 (a.physical (cell .linuxRV a.b 112)) 8 ((sendWord a.b q : Address).setWidth (8*8))
  have mem1 := slot_store (off := 634) (w := sendWord a.b q) (s := u1) e slot1
  change At (a := a) l u2 636 at p2
  have h2 : Active l a u2 636 (sizeCursor a.b q) := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 634,fetchWidth (address l.actualEntry 634) 634,[(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 h1.sp] at r1
  have bank1 := bank.push (i := 112) (w := sendWord a.b q) g (by decide) (by decide)
    (by simp [cryptoSlots,dataSlots,saved]) mem1
  have slot2 := wordSlot g (d := 128) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 10) (by decide +kernel)
    (inst636 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 128) h2.sp dst.storeKeep 128 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 636 u2 (a.physical (cell .linuxRV a.b 128)) 8 ((a.b.atByte (offsetEnd a.b q) : Address).setWidth (8*8))
  have mem2 := slot_store (off := 636) (w := a.b.atByte (offsetEnd a.b q)) (s := u2) e slot2
  change At (a := a) l u3 638 at p3
  have h3 : Active l a u3 638 (sizeCursor a.b q) := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 636,fetchWidth (address l.actualEntry 636) 636,[(.write,reg u2 .x2+128,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 h2.sp] at r2
  have bank2 := bank1.push (i := 128) (w := a.b.atByte (offsetEnd a.b q)) g (by decide) (by decide)
    (by simp [cryptoSlots,dataSlots,saved]) mem2
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 10) (by decide +kernel)
    (inst638 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 112 rfl
  let u4 := regStep l.actualEntry 638 u3 10 (cell .linuxRV a.b 112)
  change At (a := a) l u4 640 at p4
  have h4 : Active l a u4 640 (sizeCursor a.b q) := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 638,fetchWidth (address l.actualEntry 638) 638,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 10 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 11) (by decide +kernel)
    (inst640 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 120 rfl
  let u5 := regStep l.actualEntry 640 u4 11 (cell .linuxRV a.b 120)
  change At (a := a) l u5 642 at p5
  have h5 : Active l a u5 642 (sizeCursor a.b q) := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 640,fetchWidth (address l.actualEntry 640) 640,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg4 : HasWord u5 11 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),h5,arg3.regKeep (by decide),arg4,m,bank2,view⟩

end Quic.FramesOut.RISCV64
