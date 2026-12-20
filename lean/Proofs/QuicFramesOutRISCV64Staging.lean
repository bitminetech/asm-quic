import Proofs.QuicFramesOutRISCV64CloseChoice
import Proofs.QuicFramesOutRISCV64PutSites
import Proofs.QuicFramesOutPutStage

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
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

variable {j : VarField} {m : Bytes} {n : Nat} {xs : List (Nat × Address)}
open Quic.Put24.Contract (Profile)

def stageErrorLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 286,fetchWidth (address b.entry 286) 286,[(.write,cell pr b 144,8)]⟩,
   ⟨address b.entry 288,fetchWidth (address b.entry 288) 288,[]⟩,
   ⟨address b.entry 290,fetchWidth (address b.entry 290) 290,[(.write,cell pr b 152,8)]⟩,
   ⟨address b.entry 292,fetchWidth (address b.entry 292) 292,[(.write,cell pr b 176,8)]⟩,
   ⟨address b.entry 294,fetchWidth (address b.entry 294) 294,[]⟩,
   ⟨address b.entry 296,fetchWidth (address b.entry 296) 296,[]⟩,
   ⟨address b.entry 298,fetchWidth (address b.entry 298) 298,[]⟩]

theorem stageErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (stageErrorLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 286)
    (by change 286 + _ ≤ 1012;have := (fw 286).2;omega) (fw 286).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) (g.cellWrite (i := 144) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 288)
    (by change 288 + _ ≤ 1012;have := (fw 288).2;omega) (fw 288).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 290)
    (by change 290 + _ ≤ 1012;have := (fw 290).2;omega) (fw 290).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 152,8)) (g.cellWrite (i := 152) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 292)
    (by change 292 + _ ≤ 1012;have := (fw 292).2;omega) (fw 292).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 176,8)) (g.cellWrite (i := 176) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 294)
    (by change 294 + _ ≤ 1012;have := (fw 294).2;omega) (fw 294).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 296)
    (by change 296 + _ ≤ 1012;have := (fw 296).2;omega) (fw 296).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 298)
    (by change 298 + _ ≤ 1012;have := (fw 298).2;omega) (fw 298).1 noAccess) ?_
  exact .empty

theorem stageError (e : Loaded l a) (h : Active l a s 286 n)
    (bank : Installed .linuxRV a.b m (bytes a s) xs) (room : putRoom .linuxRV xs)
    {dst : Address} (dest : HasWord s 10 dst)
    (num : HasWord s 11 (VarField.error.number a.b).toBitVec) :
    ∃ t, Path engine .linuxRV a.b (stageErrorLog .linuxRV a.b) s t ∧
      BeforePut l a m n (putSaved .linuxRV dst xs) .error t := by
  have g := e.geometry
  have p0 : At (a := a) l s 286 := h.atSite
  have h0 := h
  have slot0 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 11) (by decide +kernel)
    (inst286 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h0.sp num 144 rfl rfl slot0.1 slot0.1.2.1
  let u1 := storeStep l.actualEntry 286 s (a.physical (cell .linuxRV a.b 144)) 8 (((VarField.error.number a.b).toBitVec : Address).setWidth (8*8))
  have mem0 := slot_store (off := 286) (w := (VarField.error.number a.b).toBitVec) (s := s) e slot0
  change At (a := a) l u1 288 at p1
  have h1 : Active l a u1 288 n := h0.storeNext p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 286,fetchWidth (address l.actualEntry 286) 286,[(.write,reg s .x2+144,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h0.sp] at r0
  have dest1 : HasWord u1 10 dst := dest.storeKeep
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 12) (by decide +kernel)
    (inst288 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u2 := regStep l.actualEntry 288 u1 12 8
  have arg1 : HasWord u2 12 8 := word_set (validReg _ (by decide)) _
  change At (a := a) l u2 290 at p2
  have h2 : Active l a u2 290 n := h1.regNext p2 (by decide)
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 288,fetchWidth (address l.actualEntry 288) 288,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have dest2 : HasWord u2 10 dst := dest1.regKeep (by decide)
  have slot8 := wordSlot g (d := 152) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 12) (by decide +kernel)
    (inst290 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 152) h2.sp arg1 152 rfl rfl slot8.1 slot8.1.2.1
  let u3 := storeStep l.actualEntry 290 u2 (a.physical (cell .linuxRV a.b 152)) 8 ((8 : Address).setWidth (8*8))
  have mem8 := slot_store (off := 290) (w := 8) (s := u2) e slot8
  change At (a := a) l u3 292 at p3
  have h3 : Active l a u3 292 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 290,fetchWidth (address l.actualEntry 290) 290,[(.write,reg u2 .x2+152,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 h2.sp] at r2
  have dest3 : HasWord u3 10 dst := dest2.storeKeep
  have slot32 := wordSlot g (d := 176) (by decide) (by decide)
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 10) (by decide +kernel)
    (inst292 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 176) h3.sp dest3 176 rfl rfl slot32.1 slot32.1.2.1
  let u4 := storeStep l.actualEntry 292 u3 (a.physical (cell .linuxRV a.b 176)) 8 ((dst : Address).setWidth (8*8))
  have mem32 := slot_store (off := 292) (w := dst) (s := u3) e slot32
  change At (a := a) l u4 294 at p4
  have h4 : Active l a u4 294 n := h3.storeNext p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 292,fetchWidth (address l.actualEntry 292) 292,[(.write,reg u3 .x2+176,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 h3.sp] at r3
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 10) (by decide +kernel)
    (inst294 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 144 rfl
  let u5 := regStep l.actualEntry 294 u4 10 (cell .linuxRV a.b 144)
  have arg4 : HasWord u5 10 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  change At (a := a) l u5 296 at p5
  have h5 : Active l a u5 296 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 294,fetchWidth (address l.actualEntry 294) 294,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 11) (by decide +kernel)
    (inst296 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 152 rfl
  let u6 := regStep l.actualEntry 296 u5 11 (cell .linuxRV a.b 152)
  have arg5 : HasWord u6 11 (cell .linuxRV a.b 152) := word_set (validReg _ (by decide)) _
  change At (a := a) l u6 298 at p6
  have h6 : Active l a u6 298 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 296,fetchWidth (address l.actualEntry 296) 296,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 12) (by decide +kernel)
    (inst298 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 160 rfl
  let u7 := regStep l.actualEntry 298 u6 12 (cell .linuxRV a.b 160)
  have arg6 : HasWord u7 12 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  change At (a := a) l u7 300 at p7
  have h7 : Active l a u7 300 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 298,fetchWidth (address l.actualEntry 298) 298,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have bank' := bank.prepareValue (j := .error) (dst := dst) g room mem0 mem8 mem32
  have keep : HasWord u6 10 (cell .linuxRV a.b 144) := arg4.regKeep (by decide)
  exact ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    h7,bank',List.mem_cons_of_mem _ (.head _),room.fresh dst,
    keep.regKeep (by decide),arg5.regKeep (by decide),arg6⟩

def stageOffsetLog (pr : Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 560,fetchWidth (address b.entry 560) 560,[(.write,cell pr b 144,8)]⟩,
   ⟨address b.entry 562,fetchWidth (address b.entry 562) 562,[]⟩,
   ⟨address b.entry 564,fetchWidth (address b.entry 564) 564,[(.write,cell pr b 152,8)]⟩,
   ⟨address b.entry 566,fetchWidth (address b.entry 566) 566,[(.write,cell pr b 176,8)]⟩,
   ⟨address b.entry 568,fetchWidth (address b.entry 568) 568,[]⟩,
   ⟨address b.entry 570,fetchWidth (address b.entry 570) 570,[]⟩,
   ⟨address b.entry 572,fetchWidth (address b.entry 572) 572,[]⟩]

theorem stageOffsetScope (e : Loaded l a) : Scoped .linuxRV a.b (stageOffsetLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 560)
    (by change 560 + _ ≤ 1012;have := (fw 560).2;omega) (fw 560).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) (g.cellWrite (i := 144) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 562)
    (by change 562 + _ ≤ 1012;have := (fw 562).2;omega) (fw 562).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 564)
    (by change 564 + _ ≤ 1012;have := (fw 564).2;omega) (fw 564).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 152,8)) (g.cellWrite (i := 152) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 566)
    (by change 566 + _ ≤ 1012;have := (fw 566).2;omega) (fw 566).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 176,8)) (g.cellWrite (i := 176) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 568)
    (by change 568 + _ ≤ 1012;have := (fw 568).2;omega) (fw 568).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 570)
    (by change 570 + _ ≤ 1012;have := (fw 570).2;omega) (fw 570).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 572)
    (by change 572 + _ ≤ 1012;have := (fw 572).2;omega) (fw 572).1 noAccess) ?_
  exact .empty

theorem stageOffset (e : Loaded l a) (h : Active l a s 560 n)
    (bank : Installed .linuxRV a.b m (bytes a s) xs) (room : putRoom .linuxRV xs)
    {dst : Address} (dest : HasWord s 10 dst)
    (num : HasWord s 11 (VarField.offset.number a.b).toBitVec) :
    ∃ t, Path engine .linuxRV a.b (stageOffsetLog .linuxRV a.b) s t ∧
      BeforePut l a m n (putSaved .linuxRV dst xs) .offset t := by
  have g := e.geometry
  have p0 : At (a := a) l s 560 := h.atSite
  have h0 := h
  have slot0 := wordSlot g (d := 144) (by decide) (by decide)
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 11) (by decide +kernel)
    (inst560 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 144) h0.sp num 144 rfl rfl slot0.1 slot0.1.2.1
  let u1 := storeStep l.actualEntry 560 s (a.physical (cell .linuxRV a.b 144)) 8 (((VarField.offset.number a.b).toBitVec : Address).setWidth (8*8))
  have mem0 := slot_store (off := 560) (w := (VarField.offset.number a.b).toBitVec) (s := s) e slot0
  change At (a := a) l u1 562 at p1
  have h1 : Active l a u1 562 n := h0.storeNext p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 560,fetchWidth (address l.actualEntry 560) 560,[(.write,reg s .x2+144,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h0.sp] at r0
  have dest1 : HasWord u1 10 dst := dest.storeKeep
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 12) (by decide +kernel)
    (inst562 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u2 := regStep l.actualEntry 562 u1 12 8
  have arg1 : HasWord u2 12 8 := word_set (validReg _ (by decide)) _
  change At (a := a) l u2 564 at p2
  have h2 : Active l a u2 564 n := h1.regNext p2 (by decide)
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 562,fetchWidth (address l.actualEntry 562) 562,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have dest2 : HasWord u2 10 dst := dest1.regKeep (by decide)
  have slot8 := wordSlot g (d := 152) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 12) (by decide +kernel)
    (inst564 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 152) h2.sp arg1 152 rfl rfl slot8.1 slot8.1.2.1
  let u3 := storeStep l.actualEntry 564 u2 (a.physical (cell .linuxRV a.b 152)) 8 ((8 : Address).setWidth (8*8))
  have mem8 := slot_store (off := 564) (w := 8) (s := u2) e slot8
  change At (a := a) l u3 566 at p3
  have h3 : Active l a u3 566 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 564,fetchWidth (address l.actualEntry 564) 564,[(.write,reg u2 .x2+152,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 h2.sp] at r2
  have dest3 : HasWord u3 10 dst := dest2.storeKeep
  have slot32 := wordSlot g (d := 176) (by decide) (by decide)
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 10) (by decide +kernel)
    (inst566 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 176) h3.sp dest3 176 rfl rfl slot32.1 slot32.1.2.1
  let u4 := storeStep l.actualEntry 566 u3 (a.physical (cell .linuxRV a.b 176)) 8 ((dst : Address).setWidth (8*8))
  have mem32 := slot_store (off := 566) (w := dst) (s := u3) e slot32
  change At (a := a) l u4 568 at p4
  have h4 : Active l a u4 568 n := h3.storeNext p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 566,fetchWidth (address l.actualEntry 566) 566,[(.write,reg u3 .x2+176,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 h3.sp] at r3
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 10) (by decide +kernel)
    (inst568 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 144 rfl
  let u5 := regStep l.actualEntry 568 u4 10 (cell .linuxRV a.b 144)
  have arg4 : HasWord u5 10 (cell .linuxRV a.b 144) := word_set (validReg _ (by decide)) _
  change At (a := a) l u5 570 at p5
  have h5 : Active l a u5 570 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 568,fetchWidth (address l.actualEntry 568) 568,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 11) (by decide +kernel)
    (inst570 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 152 rfl
  let u6 := regStep l.actualEntry 570 u5 11 (cell .linuxRV a.b 152)
  have arg5 : HasWord u6 11 (cell .linuxRV a.b 152) := word_set (validReg _ (by decide)) _
  change At (a := a) l u6 572 at p6
  have h6 : Active l a u6 572 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 570,fetchWidth (address l.actualEntry 570) 570,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 12) (by decide +kernel)
    (inst572 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 160 rfl
  let u7 := regStep l.actualEntry 572 u6 12 (cell .linuxRV a.b 160)
  have arg6 : HasWord u7 12 (cell .linuxRV a.b 160) := word_set (validReg _ (by decide)) _
  change At (a := a) l u7 574 at p7
  have h7 : Active l a u7 574 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 572,fetchWidth (address l.actualEntry 572) 572,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have bank' := bank.prepareValue (j := .offset) (dst := dst) g room mem0 mem8 mem32
  have keep : HasWord u6 10 (cell .linuxRV a.b 144) := arg4.regKeep (by decide)
  exact ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6))))),
    h7,bank',List.mem_cons_of_mem _ (.head _),room.fresh dst,
    keep.regKeep (by decide),arg5.regKeep (by decide),arg6⟩

end Quic.FramesOut.RISCV64
