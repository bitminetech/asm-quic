import Proofs.QuicFrameAckRISCV64FirstRead
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64FirstSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def firstAdvanceLog (b : Buffers) : List Event :=
  [⟨address b.entry 220,fetchWidth (address b.entry 220) 220,[(.read,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 222,fetchWidth (address b.entry 222) 222,[(.read,cell .linuxRV b 136,8)]⟩,
   ⟨address b.entry 224,fetchWidth (address b.entry 224) 224,[(.read,cell .linuxRV b 144,8)]⟩,
   ⟨address b.entry 226,fetchWidth (address b.entry 226) 226,[]⟩,
   ⟨address b.entry 228,fetchWidth (address b.entry 228) 228,[]⟩]

theorem firstAdvanceScope (e : Loaded l a) : Scoped .linuxRV a.b (firstAdvanceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 220)
    (by change 220 + _ ≤ 536;have := (fw 220).2;omega) (fw 220).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 128,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 128) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 222)
    (by change 222 + _ ≤ 536;have := (fw 222).2;omega) (fw 222).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 136,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 136) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 224)
    (by change 224 + _ ≤ 536;have := (fw 224).2;omega) (fw 224).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 144,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 144) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 226)
    (by change 226 + _ ≤ 536;have := (fw 226).2;omega) (fw 226).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 228)
    (by change 228 + _ ≤ 536;have := (fw 228).2;omega) (fw 228).1 noAccess) ?_
  exact .empty

theorem firstAdvance (e : Loaded l a) {q : Input} {u0 : RAMMachine} {cur width value : Address}
    (act : Active l a q u0 220)
    (at128 : wordAt (bytes a u0) (cell .linuxRV a.b 128) = width)
    (at136 : wordAt (bytes a u0) (cell .linuxRV a.b 136) = value)
    (at144 : wordAt (bytes a u0) (cell .linuxRV a.b 144) = cur) :
    ∃ t, Path engine .linuxRV a.b (firstAdvanceLog a.b) u0 t ∧
      Active l a q t 234 ∧ bytes a t = bytes a u0 ∧
      HasWord t 10 (cur+width) ∧
      HasWord t 11 (value) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have g := e.geometry
  have p0 := act.atSite
  have sp0 : HasWord u0 2 (a.b.fp .linuxRV) := act.sp
  have rd0 : canRead a.b (cell .linuxRV a.b 128) 8 :=
    ⟨by decide,g.cellAlign (d := 128) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 128) (by decide) (by decide))))))⟩
  have val0 : mappedBytes (mapping a u0) (cell .linuxRV a.b 128) 8 = width :=
    (mappedWord (g.frameFit (d := 128) (by decide)) rfl).trans at128
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 12) (by decide +kernel)
    (inst220 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ sp0 128 rfl (cell .linuxRV a.b 128) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 220 u0 12 width
  change At (a := a) l u1 222 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 220,
    fetchWidth (address l.actualEntry 220) 220,[(.read,reg u0 .x2+128,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,reg2 sp0] at r0
  have h1 : HasWord u1 12 width := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp0.regKeep (by decide)
  have rd1 : canRead a.b (cell .linuxRV a.b 136) 8 :=
    ⟨by decide,g.cellAlign (d := 136) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 136) (by decide) (by decide))))))⟩
  have val1 : mappedBytes (mapping a u1) (cell .linuxRV a.b 136) 8 = value :=
    (mappedWord (g.frameFit (d := 136) (by decide)) rfl).trans at136
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 11) (by decide +kernel)
    (inst222 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ sp1 136 rfl (cell .linuxRV a.b 136) rfl rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 222 u1 11 value
  change At (a := a) l u2 224 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 222,
    fetchWidth (address l.actualEntry 222) 222,[(.read,reg u1 .x2+136,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have h2 : HasWord u2 11 value := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have rd2 : canRead a.b (cell .linuxRV a.b 144) 8 :=
    ⟨by decide,g.cellAlign (d := 144) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 144) (by decide) (by decide))))))⟩
  have val2 : mappedBytes (mapping a u2) (cell .linuxRV a.b 144) 8 = cur :=
    (mappedWord (g.frameFit (d := 144) (by decide)) rfl).trans at144
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 2) (dst := 10) (by decide +kernel)
    (inst224 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ sp2 144 rfl (cell .linuxRV a.b 144) rfl rd2 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at mv2 p3
  let u3 := regStep l.actualEntry 224 u2 10 cur
  change At (a := a) l u3 226 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 224,
    fetchWidth (address l.actualEntry 224) 224,[(.read,reg u2 .x2+144,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 sp2] at r2
  have h3 : HasWord u3 10 cur := word_set (validReg _ (by decide)) _
  have earlier : HasWord u3 12 width := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv,p4⟩ := one_add e p3 (lhs := 10) (rhs := 12) (dst := 10) (by decide +kernel)
    (inst226 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ h3 earlier rfl
  let u4 := regStep l.actualEntry 226 u3 10 (cur+width)
  change At (a := a) l u4 228 at p4
  have r3 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 226,
    fetchWidth (address l.actualEntry 226) 226,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have sum : HasWord u4 10 (cur+width) := word_set (validReg _ (by decide)) _
  have result : HasWord u4 11 value := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h2
  obtain ⟨jump,pc⟩ := one_jal e p4 (dest := 234) (by decide +kernel)
    (inst228 u4 (e.controls _ p4.frame).2.1) 6 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 228 u4 (address l.actualEntry 234)
  have r4 := jump.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 228,
    fetchWidth (address l.actualEntry 228) 228,[]⟩] u4 t at r4
  rw [← e.located.entry] at r4
  refine ⟨t,r0.append (r1.append (r2.append (r3.append (r4)))),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,sum.jump,result.jump,?_,?_,?_,?_,?_⟩
  all_goals try intro v vh
  all_goals
    apply jump_keeps _ (by decide) (by decide)
    iterate 4 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  · exact vh
  · exact vh
  · exact vh
  · exact vh
  · exact vh

def extraAdvanceLog (b : Buffers) : List Event :=
  [⟨address b.entry 332,fetchWidth (address b.entry 332) 332,[(.read,cell .linuxRV b 152,8)]⟩,
   ⟨address b.entry 334,fetchWidth (address b.entry 334) 334,[(.read,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 336,fetchWidth (address b.entry 336) 336,[]⟩,
   ⟨address b.entry 338,fetchWidth (address b.entry 338) 338,[]⟩]

theorem extraAdvanceScope (e : Loaded l a) : Scoped .linuxRV a.b (extraAdvanceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 332)
    (by change 332 + _ ≤ 536;have := (fw 332).2;omega) (fw 332).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 152,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 152) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 334)
    (by change 334 + _ ≤ 536;have := (fw 334).2;omega) (fw 334).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 160,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 160) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 336)
    (by change 336 + _ ≤ 536;have := (fw 336).2;omega) (fw 336).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 338)
    (by change 338 + _ ≤ 536;have := (fw 338).2;omega) (fw 338).1 noAccess) ?_
  exact .empty

theorem extraAdvance (e : Loaded l a) {q : Input} {u0 : RAMMachine} {cur width : Address}
    (act : Active l a q u0 332)
    (at152 : wordAt (bytes a u0) (cell .linuxRV a.b 152) = width)
    (at160 : wordAt (bytes a u0) (cell .linuxRV a.b 160) = cur) :
    ∃ t, Path engine .linuxRV a.b (extraAdvanceLog a.b) u0 t ∧
      Active l a q t 342 ∧ bytes a t = bytes a u0 ∧
      HasWord t 10 (cur+width) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have g := e.geometry
  have p0 := act.atSite
  have sp0 : HasWord u0 2 (a.b.fp .linuxRV) := act.sp
  have rd0 : canRead a.b (cell .linuxRV a.b 152) 8 :=
    ⟨by decide,g.cellAlign (d := 152) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 152) (by decide) (by decide))))))⟩
  have val0 : mappedBytes (mapping a u0) (cell .linuxRV a.b 152) 8 = width :=
    (mappedWord (g.frameFit (d := 152) (by decide)) rfl).trans at152
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst332 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ sp0 152 rfl (cell .linuxRV a.b 152) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 332 u0 10 width
  change At (a := a) l u1 334 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 332,
    fetchWidth (address l.actualEntry 332) 332,[(.read,reg u0 .x2+152,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,reg2 sp0] at r0
  have h1 : HasWord u1 10 width := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp0.regKeep (by decide)
  have rd1 : canRead a.b (cell .linuxRV a.b 160) 8 :=
    ⟨by decide,g.cellAlign (d := 160) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 160) (by decide) (by decide))))))⟩
  have val1 : mappedBytes (mapping a u1) (cell .linuxRV a.b 160) 8 = cur :=
    (mappedWord (g.frameFit (d := 160) (by decide)) rfl).trans at160
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 12) (by decide +kernel)
    (inst334 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ sp1 160 rfl (cell .linuxRV a.b 160) rfl rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 334 u1 12 cur
  change At (a := a) l u2 336 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 334,
    fetchWidth (address l.actualEntry 334) 334,[(.read,reg u1 .x2+160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have h2 : HasWord u2 12 cur := word_set (validReg _ (by decide)) _
  have earlier : HasWord u2 10 width := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv,p3⟩ := one_add e p2 (lhs := 10) (rhs := 12) (dst := 10) (by decide +kernel)
    (inst336 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ earlier h2 rfl
  rw [BitVec.add_comm width cur] at mv p3
  let u3 := regStep l.actualEntry 336 u2 10 (cur+width)
  change At (a := a) l u3 338 at p3
  have r2 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 336,
    fetchWidth (address l.actualEntry 336) 336,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have sum : HasWord u3 10 (cur+width) := word_set (validReg _ (by decide)) _
  obtain ⟨jump,pc⟩ := one_jal e p3 (dest := 342) (by decide +kernel)
    (inst338 u3 (e.controls _ p3.frame).2.1) 4 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 338 u3 (address l.actualEntry 342)
  have r3 := jump.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 338,
    fetchWidth (address l.actualEntry 338) 338,[]⟩] u3 t at r3
  rw [← e.located.entry] at r3
  refine ⟨t,r0.append (r1.append (r2.append (r3))),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,sum.jump,?_,?_,?_,?_,?_⟩
  all_goals try intro v vh
  all_goals
    apply jump_keeps _ (by decide) (by decide)
    iterate 3 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  · exact vh
  · exact vh
  · exact vh
  · exact vh
  · exact vh

end Quic.FrameAck.RISCV64
