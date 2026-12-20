import Proofs.QuicAppFramesRISCV64StoreNext
import Proofs.QuicAppFramesRecordArea
import Expected.QuicAppFramesRISCV64RecordCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64RecordSites

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

def refStart : Recorded → Nat
  | .done => 128
  | .retire => 354
  | .data => 482
  | .streams => 610

def refSetupLog (b : Buffers) : Recorded → List Event
  | .done =>
    [⟨address b.entry 128,fetchWidth (address b.entry 128) 128,[]⟩,
     ⟨address b.entry 130,fetchWidth (address b.entry 130) 130,[(.write,cell .linuxRV b 144,8)]⟩,
     ⟨address b.entry 132,fetchWidth (address b.entry 132) 132,[(.write,cell .linuxRV b 152,8)]⟩,
     ⟨address b.entry 134,fetchWidth (address b.entry 134) 134,[]⟩,
     ⟨address b.entry 136,fetchWidth (address b.entry 136) 136,[]⟩]
  | .retire =>
    [⟨address b.entry 354,fetchWidth (address b.entry 354) 354,[]⟩,
     ⟨address b.entry 356,fetchWidth (address b.entry 356) 356,[(.write,cell .linuxRV b 144,8)]⟩,
     ⟨address b.entry 358,fetchWidth (address b.entry 358) 358,[(.write,cell .linuxRV b 152,8)]⟩,
     ⟨address b.entry 360,fetchWidth (address b.entry 360) 360,[]⟩,
     ⟨address b.entry 362,fetchWidth (address b.entry 362) 362,[]⟩]
  | .data =>
    [⟨address b.entry 482,fetchWidth (address b.entry 482) 482,[]⟩,
     ⟨address b.entry 484,fetchWidth (address b.entry 484) 484,[(.write,cell .linuxRV b 144,8)]⟩,
     ⟨address b.entry 486,fetchWidth (address b.entry 486) 486,[(.write,cell .linuxRV b 152,8)]⟩,
     ⟨address b.entry 488,fetchWidth (address b.entry 488) 488,[]⟩,
     ⟨address b.entry 490,fetchWidth (address b.entry 490) 490,[]⟩]
  | .streams =>
    [⟨address b.entry 610,fetchWidth (address b.entry 610) 610,[]⟩,
     ⟨address b.entry 612,fetchWidth (address b.entry 612) 612,[(.write,cell .linuxRV b 144,8)]⟩,
     ⟨address b.entry 614,fetchWidth (address b.entry 614) 614,[(.write,cell .linuxRV b 152,8)]⟩,
     ⟨address b.entry 616,fetchWidth (address b.entry 616) 616,[]⟩,
     ⟨address b.entry 618,fetchWidth (address b.entry 618) 618,[]⟩]

private theorem setup_done (e : Loaded l a) (h : Active l a s 128 n)
    (pre : Prepared a m s .done) :
    ∃ t, Path engine .linuxRV a.b (refSetupLog a.b .done) s t ∧
      BeforeRecord l a m n .done t ∧ Scoped .linuxRV a.b (refSetupLog a.b .done) := by
  have g := e.geometry
  have bank := pre.1
  have wr := g.cellWrite (i := 144) (by decide)
  have hi := g.cellWrite (i := 152) (by decide)
  have p0 : At (a := a) l s 128 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst128 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 6 rfl
  let u1 := regStep l.actualEntry 128 s 5 6
  change At (a := a) l u1 130 at p1
  have h1 : Active l a u1 130 n := h.regNext p1 (by decide)
  have kind : HasWord u1 5 6 := word_set (validReg _ (by decide)) _
  have slot1 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst130 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h1.sp kind 144 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 130 u1 (a.physical (cell .linuxRV a.b 144)) 8
    ((6 : Address).setWidth (8*8))
  change At (a := a) l u2 132 at p2
  have h2 : Active l a u2 132 n := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 130,fetchWidth (address l.actualEntry 130) 130,
    [(.write,reg u1 .x2+144,8)]⟩] u1 u2 at r1
  rw [reg2 h1.sp] at r1
  have mem1 := slot_store (off := 130) (w := 6) (s := u1) e slot1
  have bank1 := bank.push (i := 144) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem1
  have slot2 := wordSlot g (d := 152) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 0) (by decide +kernel)
    (inst132 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (cell .linuxRV a.b 152) h2.sp rfl 152 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 132 u2 (a.physical (cell .linuxRV a.b 152)) 8
    ((0 : Address).setWidth (8*8))
  change At (a := a) l u3 134 at p3
  have h3 : Active l a u3 134 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 132,fetchWidth (address l.actualEntry 132) 132,
    [(.write,reg u2 .x2+152,8)]⟩] u2 u3 at r2
  rw [reg2 h2.sp] at r2
  have mem2 := slot_store (off := 132) (w := 0) (s := u2) e slot2
  have bank2 := bank1.push (i := 152) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem2
  obtain ⟨r3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 21) (dst := 10) (by decide +kernel)
    (inst134 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h3.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at p4 r3
  let u4 := regStep l.actualEntry 134 u3 10 a.b.packet
  change At (a := a) l u4 136 at p4
  have h4 : Active l a u4 136 n := h3.regNext p4 (by decide)
  have arg3 : HasWord u4 10 a.b.packet := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 2) (dst := 11) (by decide +kernel)
    (inst136 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 144 rfl
  let u5 := regStep l.actualEntry 136 u4 11 (cell .linuxRV a.b 144)
  change At (a := a) l u5 138 at p5
  have h5 : Active l a u5 138 n := h4.regNext p5 (by decide)
  have arg4 : HasWord u5 11 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  refine ⟨u5,?_,⟨h5,bank2,arg3.regKeep (by decide),arg4⟩,?_⟩
  · rw [refSetupLog,e.located.entry]
    exact r0.path.append (r1.append (r2.append (r3.path.append r4.path)))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 128)
    (by change 128 + _ ≤ 774;have := (fw 128).2;omega) (fw 128).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 130)
    (by change 130 + _ ≤ 774;have := (fw 130).2;omega) (fw 130).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 132)
    (by change 132 + _ ≤ 774;have := (fw 132).2;omega) (fw 132).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 152,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 134)
    (by change 134 + _ ≤ 774;have := (fw 134).2;omega) (fw 134).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 136)
    (by change 136 + _ ≤ 774;have := (fw 136).2;omega) (fw 136).1 noAccess) ?_
  exact .empty

private theorem setup_retire (e : Loaded l a) (h : Active l a s 354 n)
    (pre : Prepared a m s .retire) :
    ∃ t, Path engine .linuxRV a.b (refSetupLog a.b .retire) s t ∧
      BeforeRecord l a m n .retire t ∧ Scoped .linuxRV a.b (refSetupLog a.b .retire) := by
  have g := e.geometry
  have bank := pre.1
  have wr := g.cellWrite (i := 144) (by decide)
  have hi := g.cellWrite (i := 152) (by decide)
  have p0 : At (a := a) l s 354 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst354 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 9 rfl
  let u1 := regStep l.actualEntry 354 s 5 9
  change At (a := a) l u1 356 at p1
  have h1 : Active l a u1 356 n := h.regNext p1 (by decide)
  have kind : HasWord u1 5 9 := word_set (validReg _ (by decide)) _
  have slot1 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst356 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h1.sp kind 144 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 356 u1 (a.physical (cell .linuxRV a.b 144)) 8
    ((9 : Address).setWidth (8*8))
  change At (a := a) l u2 358 at p2
  have h2 : Active l a u2 358 n := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 356,fetchWidth (address l.actualEntry 356) 356,
    [(.write,reg u1 .x2+144,8)]⟩] u1 u2 at r1
  rw [reg2 h1.sp] at r1
  have mem1 := slot_store (off := 356) (w := 9) (s := u1) e slot1
  have bank1 := bank.push (i := 144) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem1
  have slot2 := wordSlot g (d := 152) (by decide) (by decide)
  have payload : HasWord u2 22 a.b.q.sequence.toBitVec := ((pre.2 rfl).regKeep (by decide)).storeKeep
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 22) (by decide +kernel)
    (inst358 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 152) h2.sp payload 152 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 358 u2 (a.physical (cell .linuxRV a.b 152)) 8
    ((a.b.q.sequence.toBitVec : Address).setWidth (8*8))
  change At (a := a) l u3 360 at p3
  have h3 : Active l a u3 360 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 358,fetchWidth (address l.actualEntry 358) 358,
    [(.write,reg u2 .x2+152,8)]⟩] u2 u3 at r2
  rw [reg2 h2.sp] at r2
  have mem2 := slot_store (off := 358) (w := a.b.q.sequence.toBitVec) (s := u2) e slot2
  have bank2 := bank1.push (i := 152) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem2
  obtain ⟨r3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 21) (dst := 10) (by decide +kernel)
    (inst360 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h3.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at p4 r3
  let u4 := regStep l.actualEntry 360 u3 10 a.b.packet
  change At (a := a) l u4 362 at p4
  have h4 : Active l a u4 362 n := h3.regNext p4 (by decide)
  have arg3 : HasWord u4 10 a.b.packet := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 2) (dst := 11) (by decide +kernel)
    (inst362 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 144 rfl
  let u5 := regStep l.actualEntry 362 u4 11 (cell .linuxRV a.b 144)
  change At (a := a) l u5 364 at p5
  have h5 : Active l a u5 364 n := h4.regNext p5 (by decide)
  have arg4 : HasWord u5 11 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  refine ⟨u5,?_,⟨h5,bank2,arg3.regKeep (by decide),arg4⟩,?_⟩
  · rw [refSetupLog,e.located.entry]
    exact r0.path.append (r1.append (r2.append (r3.path.append r4.path)))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 354)
    (by change 354 + _ ≤ 774;have := (fw 354).2;omega) (fw 354).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 356)
    (by change 356 + _ ≤ 774;have := (fw 356).2;omega) (fw 356).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 358)
    (by change 358 + _ ≤ 774;have := (fw 358).2;omega) (fw 358).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 152,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 360)
    (by change 360 + _ ≤ 774;have := (fw 360).2;omega) (fw 360).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 362)
    (by change 362 + _ ≤ 774;have := (fw 362).2;omega) (fw 362).1 noAccess) ?_
  exact .empty

private theorem setup_data (e : Loaded l a) (h : Active l a s 482 n)
    (pre : Prepared a m s .data) :
    ∃ t, Path engine .linuxRV a.b (refSetupLog a.b .data) s t ∧
      BeforeRecord l a m n .data t ∧ Scoped .linuxRV a.b (refSetupLog a.b .data) := by
  have g := e.geometry
  have bank := pre.1
  have wr := g.cellWrite (i := 144) (by decide)
  have hi := g.cellWrite (i := 152) (by decide)
  have p0 : At (a := a) l s 482 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst482 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 3 rfl
  let u1 := regStep l.actualEntry 482 s 5 3
  change At (a := a) l u1 484 at p1
  have h1 : Active l a u1 484 n := h.regNext p1 (by decide)
  have kind : HasWord u1 5 3 := word_set (validReg _ (by decide)) _
  have slot1 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst484 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h1.sp kind 144 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 484 u1 (a.physical (cell .linuxRV a.b 144)) 8
    ((3 : Address).setWidth (8*8))
  change At (a := a) l u2 486 at p2
  have h2 : Active l a u2 486 n := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 484,fetchWidth (address l.actualEntry 484) 484,
    [(.write,reg u1 .x2+144,8)]⟩] u1 u2 at r1
  rw [reg2 h1.sp] at r1
  have mem1 := slot_store (off := 484) (w := 3) (s := u1) e slot1
  have bank1 := bank.push (i := 144) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem1
  have slot2 := wordSlot g (d := 152) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 0) (by decide +kernel)
    (inst486 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (cell .linuxRV a.b 152) h2.sp rfl 152 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 486 u2 (a.physical (cell .linuxRV a.b 152)) 8
    ((0 : Address).setWidth (8*8))
  change At (a := a) l u3 488 at p3
  have h3 : Active l a u3 488 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 486,fetchWidth (address l.actualEntry 486) 486,
    [(.write,reg u2 .x2+152,8)]⟩] u2 u3 at r2
  rw [reg2 h2.sp] at r2
  have mem2 := slot_store (off := 486) (w := 0) (s := u2) e slot2
  have bank2 := bank1.push (i := 152) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem2
  obtain ⟨r3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 21) (dst := 10) (by decide +kernel)
    (inst488 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h3.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at p4 r3
  let u4 := regStep l.actualEntry 488 u3 10 a.b.packet
  change At (a := a) l u4 490 at p4
  have h4 : Active l a u4 490 n := h3.regNext p4 (by decide)
  have arg3 : HasWord u4 10 a.b.packet := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 2) (dst := 11) (by decide +kernel)
    (inst490 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 144 rfl
  let u5 := regStep l.actualEntry 490 u4 11 (cell .linuxRV a.b 144)
  change At (a := a) l u5 492 at p5
  have h5 : Active l a u5 492 n := h4.regNext p5 (by decide)
  have arg4 : HasWord u5 11 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  refine ⟨u5,?_,⟨h5,bank2,arg3.regKeep (by decide),arg4⟩,?_⟩
  · rw [refSetupLog,e.located.entry]
    exact r0.path.append (r1.append (r2.append (r3.path.append r4.path)))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 482)
    (by change 482 + _ ≤ 774;have := (fw 482).2;omega) (fw 482).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 484)
    (by change 484 + _ ≤ 774;have := (fw 484).2;omega) (fw 484).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 486)
    (by change 486 + _ ≤ 774;have := (fw 486).2;omega) (fw 486).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 152,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by change 488 + _ ≤ 774;have := (fw 488).2;omega) (fw 488).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 490)
    (by change 490 + _ ≤ 774;have := (fw 490).2;omega) (fw 490).1 noAccess) ?_
  exact .empty

private theorem setup_streams (e : Loaded l a) (h : Active l a s 610 n)
    (pre : Prepared a m s .streams) :
    ∃ t, Path engine .linuxRV a.b (refSetupLog a.b .streams) s t ∧
      BeforeRecord l a m n .streams t ∧ Scoped .linuxRV a.b (refSetupLog a.b .streams) := by
  have g := e.geometry
  have bank := pre.1
  have wr := g.cellWrite (i := 144) (by decide)
  have hi := g.cellWrite (i := 152) (by decide)
  have p0 : At (a := a) l s 610 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst610 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 5 rfl
  let u1 := regStep l.actualEntry 610 s 5 5
  change At (a := a) l u1 612 at p1
  have h1 : Active l a u1 612 n := h.regNext p1 (by decide)
  have kind : HasWord u1 5 5 := word_set (validReg _ (by decide)) _
  have slot1 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst612 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h1.sp kind 144 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 612 u1 (a.physical (cell .linuxRV a.b 144)) 8
    ((5 : Address).setWidth (8*8))
  change At (a := a) l u2 614 at p2
  have h2 : Active l a u2 614 n := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 612,fetchWidth (address l.actualEntry 612) 612,
    [(.write,reg u1 .x2+144,8)]⟩] u1 u2 at r1
  rw [reg2 h1.sp] at r1
  have mem1 := slot_store (off := 612) (w := 5) (s := u1) e slot1
  have bank1 := bank.push (i := 144) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem1
  have slot2 := wordSlot g (d := 152) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 0) (by decide +kernel)
    (inst614 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (cell .linuxRV a.b 152) h2.sp rfl 152 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 614 u2 (a.physical (cell .linuxRV a.b 152)) 8
    ((0 : Address).setWidth (8*8))
  change At (a := a) l u3 616 at p3
  have h3 : Active l a u3 616 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 614,fetchWidth (address l.actualEntry 614) 614,
    [(.write,reg u2 .x2+152,8)]⟩] u2 u3 at r2
  rw [reg2 h2.sp] at r2
  have mem2 := slot_store (off := 614) (w := 0) (s := u2) e slot2
  have bank2 := bank1.push (i := 152) g (by decide) (by decide) (by simp [controlSlots,dataSlots,saved]) mem2
  obtain ⟨r3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 21) (dst := 10) (by decide +kernel)
    (inst616 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h3.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at p4 r3
  let u4 := regStep l.actualEntry 616 u3 10 a.b.packet
  change At (a := a) l u4 618 at p4
  have h4 : Active l a u4 618 n := h3.regNext p4 (by decide)
  have arg3 : HasWord u4 10 a.b.packet := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 2) (dst := 11) (by decide +kernel)
    (inst618 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 144 rfl
  let u5 := regStep l.actualEntry 618 u4 11 (cell .linuxRV a.b 144)
  change At (a := a) l u5 620 at p5
  have h5 : Active l a u5 620 n := h4.regNext p5 (by decide)
  have arg4 : HasWord u5 11 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  refine ⟨u5,?_,⟨h5,bank2,arg3.regKeep (by decide),arg4⟩,?_⟩
  · rw [refSetupLog,e.located.entry]
    exact r0.path.append (r1.append (r2.append (r3.path.append r4.path)))
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 610)
    (by change 610 + _ ≤ 774;have := (fw 610).2;omega) (fw 610).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 612)
    (by change 612 + _ ≤ 774;have := (fw 612).2;omega) (fw 612).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 614)
    (by change 614 + _ ≤ 774;have := (fw 614).2;omega) (fw 614).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 152,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 616)
    (by change 616 + _ ≤ 774;have := (fw 616).2;omega) (fw 616).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 618)
    (by change 618 + _ ≤ 774;have := (fw 618).2;omega) (fw 618).1 noAccess) ?_
  exact .empty

theorem setupRecord (e : Loaded l a) (c : Recorded) (h : Active l a s (refStart c) n)
    (bank : Prepared a m s c.control) :
    ∃ t, Path engine .linuxRV a.b (refSetupLog a.b c) s t ∧
      BeforeRecord l a m n c t ∧ Scoped .linuxRV a.b (refSetupLog a.b c) := by
  cases c
  · exact setup_done e h bank
  · exact setup_retire e h bank
  · exact setup_data e h bank
  · exact setup_streams e h bank

end Quic.AppFrames.RISCV64
