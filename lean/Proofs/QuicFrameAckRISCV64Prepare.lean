import Proofs.QuicFrameAckRISCV64Select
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

def firstPrepareSaveLog (b : Buffers) : List Event :=
  [⟨address b.entry 162,fetchWidth (address b.entry 162) 162,[(.write,cell .linuxRV b 144,8)]⟩]

theorem firstPrepareSaveScope (e : Loaded l a) : Scoped .linuxRV a.b (firstPrepareSaveLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 162)
    (by change 162 + _ ≤ 536;have := (fw 162).2;omega) (fw 162).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) (.inr (.inr (.inr (g.frameWord (off := 144) (by decide) (by decide))))))) ?_
  exact .empty

def firstPrepareTailLog (b : Buffers) : List Event :=
  [⟨address b.entry 176,fetchWidth (address b.entry 176) 176,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 178,fetchWidth (address b.entry 178) 178,[]⟩,
   ⟨address b.entry 180,fetchWidth (address b.entry 180) 180,[]⟩]

theorem firstPrepareTailScope (e : Loaded l a) : Scoped .linuxRV a.b (firstPrepareTailLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 176)
    (by change 176 + _ ≤ 536;have := (fw 176).2;omega) (fw 176).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) (.inr (.inr (.inr (g.frameWord (off := 120) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 178)
    (by change 178 + _ ≤ 536;have := (fw 178).2;omega) (fw 178).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 180)
    (by change 180 + _ ≤ 536;have := (fw 180).2;omega) (fw 180).1 noAccess) ?_
  exact .empty

def firstPrepareLog (b : Buffers) (wire : Wire) :=
  firstPrepareSaveLog b ++ (firstSelectLog b wire ++ firstPrepareTailLog b)

theorem firstPrepareScope (e : Loaded l a) (wire : Wire) :
    Scoped .linuxRV a.b (firstPrepareLog a.b wire) :=
  (firstPrepareSaveScope e).append ((firstSelectScope e wire).append (firstPrepareTailScope e))

theorem firstPrepare (e : Loaded l a) {q : Input} {u0 : RAMMachine} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active l a q u0 162)
    (bank : Working .linuxRV a.b m (bytes a u0) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 168 ≤ j ∨ j+8 ≤ 112)
    (cursor : HasWord u0 10 (cur)) (stop : HasWord u0 11 (last)) :
    ∃ t, Path engine .linuxRV a.b (firstPrepareLog a.b wire) u0 t ∧
      Active l a q t 182 ∧
      Working .linuxRV a.b m (bytes a t) ((120,clipped .first wire)::((144,cur)::xs)) ys ∧
      HasWord t 10 (cur) ∧
      HasWord t 14 (a.b.slot .linuxRV) ∧
      HasWord t 13 (clipped .first wire) ∧
      HasWord t 15 (0) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have g := e.geometry
  have p0 := act.atSite
  have ok0 := wordSlot (a := a) g (d := 144) (by decide) (by decide)
  let u1 := storeStep l.actualEntry 162 u0 (a.physical (cell .linuxRV a.b 144)) 8
    ((cur).setWidth (8*8))
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 10) (by decide +kernel)
    (inst162 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (cur) (cell .linuxRV a.b 144) act.sp cursor 144 rfl rfl ok0.1 ok0.1.2.1
  have mem0 := slot_store (off := 162) (w := cur) (s := u0) e ok0
  have bank1 := bank.stackWrite g (i := 144) (by decide) (by
    intro j hj
    have := away j hj;omega) mem0
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 162,
    fetchWidth (address l.actualEntry 162) 162,[(.write,reg u0 .x2+144,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,reg2 act.sp] at r0
  have act1 : Active l a q u1 164 :=
    ⟨p1,act.sp.storeKeep,act.arena.storeKeep,act.work.storeKeep,
      act.space.storeKeep,act.connection.storeKeep,act.ranges.storeKeep⟩
  obtain ⟨u2,r1,act2,same,src,len,k18,k19,k22,k23,k24⟩ :=
    firstSelect e seg act1 cursor.storeKeep stop.storeKeep
  have bank2 : Working .linuxRV a.b m (bytes a u2) ((144,cur)::xs) ys := by
    rw [same];exact bank1
  have p2 := act2.atSite
  have ok2 := wordSlot (a := a) g (d := 120) (by decide) (by decide)
  let u3 := storeStep l.actualEntry 176 u2 (a.physical (cell .linuxRV a.b 120)) 8
    ((clipped .first wire).setWidth (8*8))
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 13) (by decide +kernel)
    (inst176 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (clipped .first wire) (cell .linuxRV a.b 120) act2.sp len 120 rfl rfl ok2.1 ok2.1.2.1
  have mem2 := slot_store (off := 176) (w := clipped .first wire) (s := u2) e ok2
  have bank3 := bank2.stackWrite g (i := 120) (by decide) (by
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    · decide
    · have := away j hj;omega) mem2
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 176,
    fetchWidth (address l.actualEntry 176) 176,[(.write,reg u2 .x2+120,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 act2.sp] at r2
  have sp : HasWord u3 2 (a.b.fp .linuxRV) := act2.sp.storeKeep
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 14) (by decide +kernel)
    (inst178 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp 112 rfl
  let u4 := regStep l.actualEntry 178 u3 14 (a.b.slot .linuxRV)
  change At (a := a) l u4 180 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 178,
    fetchWidth (address l.actualEntry 178) 178,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 14 (a.b.slot .linuxRV) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 0) (dst := 15) (by decide +kernel)
    (inst180 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u5 := regStep l.actualEntry 180 u4 15 (0)
  change At (a := a) l u5 182 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 180,
    fetchWidth (address l.actualEntry 180) 180,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 15 (0) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),⟨p5,?_,?_,?_,?_,?_,?_⟩,
    bank3,?_,h4.regKeep (by decide),?_,h5,?_,?_,?_,?_,?_⟩
  all_goals try intro v vh
  all_goals
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
  · exact act2.sp
  · exact act2.arena
  · exact act2.work
  · exact act2.space
  · exact act2.connection
  · exact act2.ranges
  · exact src
  · exact len
  · exact k18 _ vh.storeKeep
  · exact k19 _ vh.storeKeep
  · exact k22 _ vh.storeKeep
  · exact k23 _ vh.storeKeep
  · exact k24 _ vh.storeKeep

def extraPrepareSaveLog (b : Buffers) : List Event :=
  [⟨address b.entry 274,fetchWidth (address b.entry 274) 274,[(.write,cell .linuxRV b 160,8)]⟩]

theorem extraPrepareSaveScope (e : Loaded l a) : Scoped .linuxRV a.b (extraPrepareSaveLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 274)
    (by change 274 + _ ≤ 536;have := (fw 274).2;omega) (fw 274).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) (.inr (.inr (.inr (g.frameWord (off := 160) (by decide) (by decide))))))) ?_
  exact .empty

def extraPrepareTailLog (b : Buffers) : List Event :=
  [⟨address b.entry 288,fetchWidth (address b.entry 288) 288,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 290,fetchWidth (address b.entry 290) 290,[]⟩,
   ⟨address b.entry 292,fetchWidth (address b.entry 292) 292,[]⟩]

theorem extraPrepareTailScope (e : Loaded l a) : Scoped .linuxRV a.b (extraPrepareTailLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 288)
    (by change 288 + _ ≤ 536;have := (fw 288).2;omega) (fw 288).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 128,8)) (.inr (.inr (.inr (g.frameWord (off := 128) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 290)
    (by change 290 + _ ≤ 536;have := (fw 290).2;omega) (fw 290).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 292)
    (by change 292 + _ ≤ 536;have := (fw 292).2;omega) (fw 292).1 noAccess) ?_
  exact .empty

def extraPrepareLog (b : Buffers) (wire : Wire) :=
  extraPrepareSaveLog b ++ (extraSelectLog b wire ++ extraPrepareTailLog b)

theorem extraPrepareScope (e : Loaded l a) (wire : Wire) :
    Scoped .linuxRV a.b (extraPrepareLog a.b wire) :=
  (extraPrepareSaveScope e).append ((extraSelectScope e wire).append (extraPrepareTailScope e))

theorem extraPrepare (e : Loaded l a) {q : Input} {u0 : RAMMachine} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active l a q u0 274)
    (bank : Working .linuxRV a.b m (bytes a u0) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 168 ≤ j ∨ j+8 ≤ 112)
    (cursor : HasWord u0 10 (cur)) (stop : HasWord u0 11 (last)) :
    ∃ t, Path engine .linuxRV a.b (extraPrepareLog a.b wire) u0 t ∧
      Active l a q t 294 ∧
      Working .linuxRV a.b m (bytes a t) ((128,clipped .extra wire)::((160,cur)::xs)) ys ∧
      HasWord t 10 (cur) ∧
      HasWord t 14 (a.b.slot .linuxRV) ∧
      HasWord t 13 (clipped .extra wire) ∧
      HasWord t 15 (0) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  have g := e.geometry
  have p0 := act.atSite
  have ok0 := wordSlot (a := a) g (d := 160) (by decide) (by decide)
  let u1 := storeStep l.actualEntry 274 u0 (a.physical (cell .linuxRV a.b 160)) 8
    ((cur).setWidth (8*8))
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 10) (by decide +kernel)
    (inst274 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (cur) (cell .linuxRV a.b 160) act.sp cursor 160 rfl rfl ok0.1 ok0.1.2.1
  have mem0 := slot_store (off := 274) (w := cur) (s := u0) e ok0
  have bank1 := bank.stackWrite g (i := 160) (by decide) (by
    intro j hj
    have := away j hj;omega) mem0
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 274,
    fetchWidth (address l.actualEntry 274) 274,[(.write,reg u0 .x2+160,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,reg2 act.sp] at r0
  have act1 : Active l a q u1 276 :=
    ⟨p1,act.sp.storeKeep,act.arena.storeKeep,act.work.storeKeep,
      act.space.storeKeep,act.connection.storeKeep,act.ranges.storeKeep⟩
  obtain ⟨u2,r1,act2,same,src,len,k18,k19,k22,k23,k24⟩ :=
    extraSelect e seg act1 cursor.storeKeep stop.storeKeep
  have bank2 : Working .linuxRV a.b m (bytes a u2) ((160,cur)::xs) ys := by
    rw [same];exact bank1
  have p2 := act2.atSite
  have ok2 := wordSlot (a := a) g (d := 128) (by decide) (by decide)
  let u3 := storeStep l.actualEntry 288 u2 (a.physical (cell .linuxRV a.b 128)) 8
    ((clipped .extra wire).setWidth (8*8))
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 13) (by decide +kernel)
    (inst288 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (clipped .extra wire) (cell .linuxRV a.b 128) act2.sp len 128 rfl rfl ok2.1 ok2.1.2.1
  have mem2 := slot_store (off := 288) (w := clipped .extra wire) (s := u2) e ok2
  have bank3 := bank2.stackWrite g (i := 128) (by decide) (by
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    · decide
    · have := away j hj;omega) mem2
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 288,
    fetchWidth (address l.actualEntry 288) 288,[(.write,reg u2 .x2+128,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 act2.sp] at r2
  have sp : HasWord u3 2 (a.b.fp .linuxRV) := act2.sp.storeKeep
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 2) (dst := 14) (by decide +kernel)
    (inst290 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp 112 rfl
  let u4 := regStep l.actualEntry 290 u3 14 (a.b.slot .linuxRV)
  change At (a := a) l u4 292 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 290,
    fetchWidth (address l.actualEntry 290) 290,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 14 (a.b.slot .linuxRV) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 0) (dst := 15) (by decide +kernel)
    (inst292 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u5 := regStep l.actualEntry 292 u4 15 (0)
  change At (a := a) l u5 294 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 292,
    fetchWidth (address l.actualEntry 292) 292,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 15 (0) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),⟨p5,?_,?_,?_,?_,?_,?_⟩,
    bank3,?_,h4.regKeep (by decide),?_,h5,?_,?_,?_,?_,?_⟩
  all_goals try intro v vh
  all_goals
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
  · exact act2.sp
  · exact act2.arena
  · exact act2.work
  · exact act2.space
  · exact act2.connection
  · exact act2.ranges
  · exact src
  · exact len
  · exact k18 _ vh.storeKeep
  · exact k19 _ vh.storeKeep
  · exact k22 _ vh.storeKeep
  · exact k23 _ vh.storeKeep
  · exact k24 _ vh.storeKeep

end Quic.FrameAck.RISCV64
