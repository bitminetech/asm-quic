import Proofs.QuicStreamOutRecordArea
import Expected.QuicStreamOutRISCV64RecordCall
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64RecordSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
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

def refSlots (a : Invocation) (c : Control) := (152,a.b.q.slot.toBitVec.setWidth 64)::(144,c.kind)::controlSlots a

def refStart : Control → Nat
  | .reset => 262
  | .stop => 428
  | .credit => 594

structure BeforeRecord (l : Load .linuxRV) (a : Invocation) (m : Bytes) (n : Nat)
    (c : Control) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset (recordCall c)) n
  bank : Installed .linuxRV a.b m (bytes a s) (refSlots a c)
  kind : HasWord s 10 (refKind .linuxRV a.b)
  generation : HasWord s 11 (a.b.stream)
  slot : HasWord s 12 (refSlot .linuxRV a.b)
  packet : HasWord s 13 (a.b.packet)

def refSetupLog (b : Buffers) : Control → List Event
  | .reset =>
    [⟨address b.entry 262,fetchWidth (address b.entry 262) 262,[]⟩,
     ⟨address b.entry 264,fetchWidth (address b.entry 264) 264,[(.write,cell .linuxRV b 144,8)]⟩,
     ⟨address b.entry 266,fetchWidth (address b.entry 266) 266,[(.write,cell .linuxRV b 152,8)]⟩,
     ⟨address b.entry 268,fetchWidth (address b.entry 268) 268,[]⟩,
     ⟨address b.entry 270,fetchWidth (address b.entry 270) 270,[]⟩,
     ⟨address b.entry 272,fetchWidth (address b.entry 272) 272,[]⟩,
     ⟨address b.entry 276,fetchWidth (address b.entry 276) 276,[]⟩]
  | .stop =>
    [⟨address b.entry 428,fetchWidth (address b.entry 428) 428,[]⟩,
     ⟨address b.entry 430,fetchWidth (address b.entry 430) 430,[(.write,cell .linuxRV b 144,8)]⟩,
     ⟨address b.entry 432,fetchWidth (address b.entry 432) 432,[(.write,cell .linuxRV b 152,8)]⟩,
     ⟨address b.entry 434,fetchWidth (address b.entry 434) 434,[]⟩,
     ⟨address b.entry 436,fetchWidth (address b.entry 436) 436,[]⟩,
     ⟨address b.entry 438,fetchWidth (address b.entry 438) 438,[]⟩,
     ⟨address b.entry 442,fetchWidth (address b.entry 442) 442,[]⟩]
  | .credit =>
    [⟨address b.entry 594,fetchWidth (address b.entry 594) 594,[]⟩,
     ⟨address b.entry 596,fetchWidth (address b.entry 596) 596,[(.write,cell .linuxRV b 144,8)]⟩,
     ⟨address b.entry 598,fetchWidth (address b.entry 598) 598,[(.write,cell .linuxRV b 152,8)]⟩,
     ⟨address b.entry 600,fetchWidth (address b.entry 600) 600,[]⟩,
     ⟨address b.entry 602,fetchWidth (address b.entry 602) 602,[]⟩,
     ⟨address b.entry 604,fetchWidth (address b.entry 604) 604,[]⟩,
     ⟨address b.entry 608,fetchWidth (address b.entry 608) 608,[]⟩]

private theorem setup_reset (e : Loaded l a) (h : Active l a s 262 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (refSetupLog a.b .reset) s t ∧
      BeforeRecord l a m n .reset t ∧ Scoped .linuxRV a.b (refSetupLog a.b .reset) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 144) (by decide)
  have hi := g.cellWrite (i := 152) (by decide)
  have p0 : At (a := a) l s 262 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst262 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 7 rfl
  let u1 := regStep l.actualEntry 262 s 5 7
  change At (a := a) l u1 264 at p1
  have h1 : Active l a u1 264 n := h.regNext p1 (by decide)
  have kind : HasWord u1 5 7 := word_set (validReg _ (by decide)) _
  have slot1 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst264 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h1.sp kind 144 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 264 u1 (a.physical (cell .linuxRV a.b 144)) 8
    ((7 : Address).setWidth (8*8))
  change At (a := a) l u2 266 at p2
  have h2 : Active l a u2 266 n := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 264,fetchWidth (address l.actualEntry 264) 264,
    [(.write,reg u1 .x2+144,8)]⟩] u1 u2 at r1
  rw [reg2 h1.sp] at r1
  have mem1 := slot_store (off := 264) (w := 7) (s := u1) e slot1
  have bank1 := bank.push (i := 144) g (by decide) (by decide) (by simp [controlSlots,saved]) mem1
  have slot2 := wordSlot g (d := 152) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 23) (by decide +kernel)
    (inst266 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 152) h2.sp h2.slot 152 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 266 u2 (a.physical (cell .linuxRV a.b 152)) 8
    ((a.b.q.slot.toBitVec.setWidth 64 : Address).setWidth (8*8))
  change At (a := a) l u3 268 at p3
  have h3 : Active l a u3 268 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 266,fetchWidth (address l.actualEntry 266) 266,
    [(.write,reg u2 .x2+152,8)]⟩] u2 u3 at r2
  rw [reg2 h2.sp] at r2
  have mem2 := slot_store (off := 266) (w := a.b.q.slot.toBitVec.setWidth 64) (s := u2) e slot2
  have bank2 := bank1.push (i := 152) g (by decide) (by decide) (by simp [controlSlots,saved]) mem2
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 2) (dst := 10) (by decide +kernel)
    (inst268 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 144 rfl
  let u4 := regStep l.actualEntry 268 u3 10 (cell .linuxRV a.b 144)
  change At (a := a) l u4 270 at p4
  have h4 : Active l a u4 270 n := h3.regNext p4 (by decide)
  have arg3 : HasWord u4 10 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 18) (dst := 11) (by decide +kernel)
    (inst270 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.stream rfl
  rw [show (0 : Address) + a.b.stream = a.b.stream by simp] at p5 r4
  let u5 := regStep l.actualEntry 270 u4 11 (a.b.stream)
  change At (a := a) l u5 272 at p5
  have h5 : Active l a u5 272 n := h4.regNext p5 (by decide)
  have arg4 : HasWord u5 11 (a.b.stream) := word_set (validReg _ (by decide)) _
  have kindPtr : HasWord u5 10 (cell .linuxRV a.b 144) := arg3.regKeep (by decide)
  obtain ⟨r5,p6⟩ := one_addi e p5 (src := 10) (dst := 12) (by decide +kernel)
    (inst272 u5 (e.controls _ p5.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ kindPtr 8 rfl
  rw [show sign_extend (m := 64) (8 : BitVec 12) = (8 : Address) by rfl,show cell .linuxRV a.b 144+8 = cell .linuxRV a.b 152 by unfold cell;rw [BitVec.add_assoc];rfl] at r5 p6
  let u6 := regStep l.actualEntry 272 u5 12 (cell .linuxRV a.b 152)
  change At (a := a) l u6 276 at p6
  have h6 : Active l a u6 276 n := h5.regNext p6 (by decide)
  have arg5 : HasWord u6 12 (cell .linuxRV a.b 152) := word_set (validReg _ (by decide)) _
  obtain ⟨r6,p7⟩ := one_add e p6 (lhs := 0) (rhs := 21) (dst := 13) (by decide +kernel)
    (inst276 u6 (e.controls _ p6.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h6.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at p7 r6
  let u7 := regStep l.actualEntry 276 u6 13 (a.b.packet)
  change At (a := a) l u7 278 at p7
  have h7 : Active l a u7 278 n := h6.regNext p7 (by decide)
  have arg6 : HasWord u7 13 (a.b.packet) := word_set (validReg _ (by decide)) _
  refine ⟨u7,?_,⟨h7,bank2,?_,?_,arg5.regKeep (by decide),arg6⟩,?_⟩
  · rw [refSetupLog,e.located.entry]
    exact r0.path.append (r1.append (r2.append (r3.path.append (r4.path.append (r5.path.append r6.path)))))
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact kindPtr
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg4
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 262)
    (by change 262 + _ ≤ 1040;have := (fw 262).2;omega) (fw 262).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by change 264 + _ ≤ 1040;have := (fw 264).2;omega) (fw 264).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 266)
    (by change 266 + _ ≤ 1040;have := (fw 266).2;omega) (fw 266).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 152,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 268)
    (by change 268 + _ ≤ 1040;have := (fw 268).2;omega) (fw 268).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 270)
    (by change 270 + _ ≤ 1040;have := (fw 270).2;omega) (fw 270).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 272)
    (by change 272 + _ ≤ 1040;have := (fw 272).2;omega) (fw 272).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 276)
    (by change 276 + _ ≤ 1040;have := (fw 276).2;omega) (fw 276).1 noAccess) ?_
  exact .empty

private theorem setup_stop (e : Loaded l a) (h : Active l a s 428 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (refSetupLog a.b .stop) s t ∧
      BeforeRecord l a m n .stop t ∧ Scoped .linuxRV a.b (refSetupLog a.b .stop) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 144) (by decide)
  have hi := g.cellWrite (i := 152) (by decide)
  have p0 : At (a := a) l s 428 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst428 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u1 := regStep l.actualEntry 428 s 5 8
  change At (a := a) l u1 430 at p1
  have h1 : Active l a u1 430 n := h.regNext p1 (by decide)
  have kind : HasWord u1 5 8 := word_set (validReg _ (by decide)) _
  have slot1 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst430 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h1.sp kind 144 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 430 u1 (a.physical (cell .linuxRV a.b 144)) 8
    ((8 : Address).setWidth (8*8))
  change At (a := a) l u2 432 at p2
  have h2 : Active l a u2 432 n := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 430,fetchWidth (address l.actualEntry 430) 430,
    [(.write,reg u1 .x2+144,8)]⟩] u1 u2 at r1
  rw [reg2 h1.sp] at r1
  have mem1 := slot_store (off := 430) (w := 8) (s := u1) e slot1
  have bank1 := bank.push (i := 144) g (by decide) (by decide) (by simp [controlSlots,saved]) mem1
  have slot2 := wordSlot g (d := 152) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 23) (by decide +kernel)
    (inst432 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 152) h2.sp h2.slot 152 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 432 u2 (a.physical (cell .linuxRV a.b 152)) 8
    ((a.b.q.slot.toBitVec.setWidth 64 : Address).setWidth (8*8))
  change At (a := a) l u3 434 at p3
  have h3 : Active l a u3 434 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 432,fetchWidth (address l.actualEntry 432) 432,
    [(.write,reg u2 .x2+152,8)]⟩] u2 u3 at r2
  rw [reg2 h2.sp] at r2
  have mem2 := slot_store (off := 432) (w := a.b.q.slot.toBitVec.setWidth 64) (s := u2) e slot2
  have bank2 := bank1.push (i := 152) g (by decide) (by decide) (by simp [controlSlots,saved]) mem2
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 2) (dst := 10) (by decide +kernel)
    (inst434 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 144 rfl
  let u4 := regStep l.actualEntry 434 u3 10 (cell .linuxRV a.b 144)
  change At (a := a) l u4 436 at p4
  have h4 : Active l a u4 436 n := h3.regNext p4 (by decide)
  have arg3 : HasWord u4 10 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 18) (dst := 11) (by decide +kernel)
    (inst436 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.stream rfl
  rw [show (0 : Address) + a.b.stream = a.b.stream by simp] at p5 r4
  let u5 := regStep l.actualEntry 436 u4 11 (a.b.stream)
  change At (a := a) l u5 438 at p5
  have h5 : Active l a u5 438 n := h4.regNext p5 (by decide)
  have arg4 : HasWord u5 11 (a.b.stream) := word_set (validReg _ (by decide)) _
  have kindPtr : HasWord u5 10 (cell .linuxRV a.b 144) := arg3.regKeep (by decide)
  obtain ⟨r5,p6⟩ := one_addi e p5 (src := 10) (dst := 12) (by decide +kernel)
    (inst438 u5 (e.controls _ p5.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ kindPtr 8 rfl
  rw [show sign_extend (m := 64) (8 : BitVec 12) = (8 : Address) by rfl,show cell .linuxRV a.b 144+8 = cell .linuxRV a.b 152 by unfold cell;rw [BitVec.add_assoc];rfl] at r5 p6
  let u6 := regStep l.actualEntry 438 u5 12 (cell .linuxRV a.b 152)
  change At (a := a) l u6 442 at p6
  have h6 : Active l a u6 442 n := h5.regNext p6 (by decide)
  have arg5 : HasWord u6 12 (cell .linuxRV a.b 152) := word_set (validReg _ (by decide)) _
  obtain ⟨r6,p7⟩ := one_add e p6 (lhs := 0) (rhs := 21) (dst := 13) (by decide +kernel)
    (inst442 u6 (e.controls _ p6.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h6.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at p7 r6
  let u7 := regStep l.actualEntry 442 u6 13 (a.b.packet)
  change At (a := a) l u7 444 at p7
  have h7 : Active l a u7 444 n := h6.regNext p7 (by decide)
  have arg6 : HasWord u7 13 (a.b.packet) := word_set (validReg _ (by decide)) _
  refine ⟨u7,?_,⟨h7,bank2,?_,?_,arg5.regKeep (by decide),arg6⟩,?_⟩
  · rw [refSetupLog,e.located.entry]
    exact r0.path.append (r1.append (r2.append (r3.path.append (r4.path.append (r5.path.append r6.path)))))
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact kindPtr
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg4
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 428)
    (by change 428 + _ ≤ 1040;have := (fw 428).2;omega) (fw 428).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 430)
    (by change 430 + _ ≤ 1040;have := (fw 430).2;omega) (fw 430).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 432)
    (by change 432 + _ ≤ 1040;have := (fw 432).2;omega) (fw 432).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 152,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 434)
    (by change 434 + _ ≤ 1040;have := (fw 434).2;omega) (fw 434).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by change 436 + _ ≤ 1040;have := (fw 436).2;omega) (fw 436).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 438)
    (by change 438 + _ ≤ 1040;have := (fw 438).2;omega) (fw 438).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 442)
    (by change 442 + _ ≤ 1040;have := (fw 442).2;omega) (fw 442).1 noAccess) ?_
  exact .empty

private theorem setup_credit (e : Loaded l a) (h : Active l a s 594 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (refSetupLog a.b .credit) s t ∧
      BeforeRecord l a m n .credit t ∧ Scoped .linuxRV a.b (refSetupLog a.b .credit) := by
  have g := e.geometry
  have wr := g.cellWrite (i := 144) (by decide)
  have hi := g.cellWrite (i := 152) (by decide)
  have p0 : At (a := a) l s 594 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst594 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 4 rfl
  let u1 := regStep l.actualEntry 594 s 5 4
  change At (a := a) l u1 596 at p1
  have h1 : Active l a u1 596 n := h.regNext p1 (by decide)
  have kind : HasWord u1 5 4 := word_set (validReg _ (by decide)) _
  have slot1 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst596 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h1.sp kind 144 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 596 u1 (a.physical (cell .linuxRV a.b 144)) 8
    ((4 : Address).setWidth (8*8))
  change At (a := a) l u2 598 at p2
  have h2 : Active l a u2 598 n := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 596,fetchWidth (address l.actualEntry 596) 596,
    [(.write,reg u1 .x2+144,8)]⟩] u1 u2 at r1
  rw [reg2 h1.sp] at r1
  have mem1 := slot_store (off := 596) (w := 4) (s := u1) e slot1
  have bank1 := bank.push (i := 144) g (by decide) (by decide) (by simp [controlSlots,saved]) mem1
  have slot2 := wordSlot g (d := 152) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 23) (by decide +kernel)
    (inst598 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 152) h2.sp h2.slot 152 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 598 u2 (a.physical (cell .linuxRV a.b 152)) 8
    ((a.b.q.slot.toBitVec.setWidth 64 : Address).setWidth (8*8))
  change At (a := a) l u3 600 at p3
  have h3 : Active l a u3 600 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 598,fetchWidth (address l.actualEntry 598) 598,
    [(.write,reg u2 .x2+152,8)]⟩] u2 u3 at r2
  rw [reg2 h2.sp] at r2
  have mem2 := slot_store (off := 598) (w := a.b.q.slot.toBitVec.setWidth 64) (s := u2) e slot2
  have bank2 := bank1.push (i := 152) g (by decide) (by decide) (by simp [controlSlots,saved]) mem2
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 2) (dst := 10) (by decide +kernel)
    (inst600 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.sp 144 rfl
  let u4 := regStep l.actualEntry 600 u3 10 (cell .linuxRV a.b 144)
  change At (a := a) l u4 602 at p4
  have h4 : Active l a u4 602 n := h3.regNext p4 (by decide)
  have arg3 : HasWord u4 10 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 18) (dst := 11) (by decide +kernel)
    (inst602 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h4.stream rfl
  rw [show (0 : Address) + a.b.stream = a.b.stream by simp] at p5 r4
  let u5 := regStep l.actualEntry 602 u4 11 (a.b.stream)
  change At (a := a) l u5 604 at p5
  have h5 : Active l a u5 604 n := h4.regNext p5 (by decide)
  have arg4 : HasWord u5 11 (a.b.stream) := word_set (validReg _ (by decide)) _
  have kindPtr : HasWord u5 10 (cell .linuxRV a.b 144) := arg3.regKeep (by decide)
  obtain ⟨r5,p6⟩ := one_addi e p5 (src := 10) (dst := 12) (by decide +kernel)
    (inst604 u5 (e.controls _ p5.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ kindPtr 8 rfl
  rw [show sign_extend (m := 64) (8 : BitVec 12) = (8 : Address) by rfl,show cell .linuxRV a.b 144+8 = cell .linuxRV a.b 152 by unfold cell;rw [BitVec.add_assoc];rfl] at r5 p6
  let u6 := regStep l.actualEntry 604 u5 12 (cell .linuxRV a.b 152)
  change At (a := a) l u6 608 at p6
  have h6 : Active l a u6 608 n := h5.regNext p6 (by decide)
  have arg5 : HasWord u6 12 (cell .linuxRV a.b 152) := word_set (validReg _ (by decide)) _
  obtain ⟨r6,p7⟩ := one_add e p6 (lhs := 0) (rhs := 21) (dst := 13) (by decide +kernel)
    (inst608 u6 (e.controls _ p6.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h6.packet rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at p7 r6
  let u7 := regStep l.actualEntry 608 u6 13 (a.b.packet)
  change At (a := a) l u7 610 at p7
  have h7 : Active l a u7 610 n := h6.regNext p7 (by decide)
  have arg6 : HasWord u7 13 (a.b.packet) := word_set (validReg _ (by decide)) _
  refine ⟨u7,?_,⟨h7,bank2,?_,?_,arg5.regKeep (by decide),arg6⟩,?_⟩
  · rw [refSetupLog,e.located.entry]
    exact r0.path.append (r1.append (r2.append (r3.path.append (r4.path.append (r5.path.append r6.path)))))
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact kindPtr
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg4
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 594)
    (by change 594 + _ ≤ 1040;have := (fw 594).2;omega) (fw 594).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 596)
    (by change 596 + _ ≤ 1040;have := (fw 596).2;omega) (fw 596).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 598)
    (by change 598 + _ ≤ 1040;have := (fw 598).2;omega) (fw 598).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 152,8)) hi)) ?_
  refine Scoped.cons (g.observed (d := 600)
    (by change 600 + _ ≤ 1040;have := (fw 600).2;omega) (fw 600).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 602)
    (by change 602 + _ ≤ 1040;have := (fw 602).2;omega) (fw 602).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 604)
    (by change 604 + _ ≤ 1040;have := (fw 604).2;omega) (fw 604).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 608)
    (by change 608 + _ ≤ 1040;have := (fw 608).2;omega) (fw 608).1 noAccess) ?_
  exact .empty

theorem setupRecord (e : Loaded l a) (c : Control) (h : Active l a s (refStart c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (refSetupLog a.b c) s t ∧
      BeforeRecord l a m n c t ∧ Scoped .linuxRV a.b (refSetupLog a.b c) := by
  cases c
  · exact setup_reset e h bank
  · exact setup_stop e h bank
  · exact setup_credit e h bank

end Quic.StreamOut.RISCV64
