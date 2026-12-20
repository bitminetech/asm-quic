import Proofs.QuicAppFramesRecordArea
import Expected.QuicAppFramesVarint
import Proofs.QuicAppFramesRISCV64TagSites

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


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {n : Nat} {m : Bytes}

def tagDoneLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 108,fetchWidth (address b.entry 108) 108,[]⟩,
   ⟨address b.entry 110,fetchWidth (address b.entry 110) 110,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 114,fetchWidth (address b.entry 114) 114,[]⟩]

theorem tagDone (e : Loaded l a) (h : Active l a s 108 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (tagDoneLog a.b n) s t ∧ Active l a t 116 (n+1) ∧
      ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 30 ∧
      (HasWord s 22 a.b.q.sequence.toBitVec → HasWord t 22 a.b.q.sequence.toBitVec) ∧
      Scoped .linuxRV a.b (tagDoneLog a.b n) := by
  have g := e.geometry
  have write : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have p0 : At (a := a) l s 108 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst108 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 30 rfl
  let u := regStep l.actualEntry 108 s 5 30
  change At (a := a) l u 110 at p1
  have dest : HasWord u 19 (a.b.atByte n) := h.cursor.regKeep (by decide)
  have val : HasWord u 5 30 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst110 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ dest val 0 rfl (BitVec.add_zero _) write write.2.1
  let y := storeStep l.actualEntry 110 u (a.physical (a.b.atByte n)) 1 ((30 : Address).setWidth 8)
  change At (a := a) l y 114 at p2
  have ptr : HasWord y 19 (a.b.atByte n) := dest.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 19) (dst := 19) (by decide +kernel)
    (inst114 y (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ ptr 1 rfl
  let t := regStep l.actualEntry 114 y 19 (a.b.atByte n+1)
  change At (a := a) l t 116 at p3
  have wrote : ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 30 :=
    byteWrite e (stage l.actualEntry 110 u) write 30
  have path := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 110,fetchWidth (address l.actualEntry 110) 110,
    [(.write,reg u .x19,1)]⟩] u y at path
  have addr : reg u .x19 = a.b.atByte n := by
    have q : u.regs.get? .x19 = some (a.b.atByte n) := dest
    simp [reg,q]
  rw [addr] at path
  have keep {i : Nat} {v : Address} (prev : HasWord s i v) (ok : xreg i ≠ xreg 19)
      (not5 : xreg i ≠ xreg 5) : HasWord t i v := by
    have k1 : HasWord u i v := prev.regKeep not5
    have k2 : HasWord y i v := k1.storeKeep
    exact k2.regKeep ok
  refine ⟨t,?_,⟨p3,keep h.sp (by decide) (by decide),
      keep h.arena (by decide) (by decide),
      keep h.packet (by decide) (by decide),
      keep h.connection (by decide) (by decide),
      ?_,
      keep h.limit (by decide) (by decide),
      keep h.report (by decide) (by decide),
      keep h.space (by decide) (by decide),
      keep h.start (by decide) (by decide)⟩,wrote,fun hseq => keep hseq (by decide) (by decide),?_⟩
  · rw [tagDoneLog,e.located.entry];exact r0.path.append (path.append r2.path)
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 108)
    (by change 108 + _ ≤ 774;have := (fw 108).2;omega) (fw 108).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 110)
    (by change 110 + _ ≤ 774;have := (fw 110).2;omega) (fw 110).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 114)
    (by change 114 + _ ≤ 774;have := (fw 114).2;omega) (fw 114).1 noAccess) ?_
  exact .empty

def tagRetireLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 304,fetchWidth (address b.entry 304) 304,[]⟩,
   ⟨address b.entry 306,fetchWidth (address b.entry 306) 306,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 310,fetchWidth (address b.entry 310) 310,[]⟩]

theorem tagRetire (e : Loaded l a) (h : Active l a s 304 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (tagRetireLog a.b n) s t ∧ Active l a t 312 (n+1) ∧
      ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 25 ∧
      (HasWord s 22 a.b.q.sequence.toBitVec → HasWord t 22 a.b.q.sequence.toBitVec) ∧
      Scoped .linuxRV a.b (tagRetireLog a.b n) := by
  have g := e.geometry
  have write : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have p0 : At (a := a) l s 304 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst304 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 25 rfl
  let u := regStep l.actualEntry 304 s 5 25
  change At (a := a) l u 306 at p1
  have dest : HasWord u 19 (a.b.atByte n) := h.cursor.regKeep (by decide)
  have val : HasWord u 5 25 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst306 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ dest val 0 rfl (BitVec.add_zero _) write write.2.1
  let y := storeStep l.actualEntry 306 u (a.physical (a.b.atByte n)) 1 ((25 : Address).setWidth 8)
  change At (a := a) l y 310 at p2
  have ptr : HasWord y 19 (a.b.atByte n) := dest.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 19) (dst := 19) (by decide +kernel)
    (inst310 y (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ ptr 1 rfl
  let t := regStep l.actualEntry 310 y 19 (a.b.atByte n+1)
  change At (a := a) l t 312 at p3
  have wrote : ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 25 :=
    byteWrite e (stage l.actualEntry 306 u) write 25
  have path := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 306,fetchWidth (address l.actualEntry 306) 306,
    [(.write,reg u .x19,1)]⟩] u y at path
  have addr : reg u .x19 = a.b.atByte n := by
    have q : u.regs.get? .x19 = some (a.b.atByte n) := dest
    simp [reg,q]
  rw [addr] at path
  have keep {i : Nat} {v : Address} (prev : HasWord s i v) (ok : xreg i ≠ xreg 19)
      (not5 : xreg i ≠ xreg 5) : HasWord t i v := by
    have k1 : HasWord u i v := prev.regKeep not5
    have k2 : HasWord y i v := k1.storeKeep
    exact k2.regKeep ok
  refine ⟨t,?_,⟨p3,keep h.sp (by decide) (by decide),
      keep h.arena (by decide) (by decide),
      keep h.packet (by decide) (by decide),
      keep h.connection (by decide) (by decide),
      ?_,
      keep h.limit (by decide) (by decide),
      keep h.report (by decide) (by decide),
      keep h.space (by decide) (by decide),
      keep h.start (by decide) (by decide)⟩,wrote,fun hseq => keep hseq (by decide) (by decide),?_⟩
  · rw [tagRetireLog,e.located.entry];exact r0.path.append (path.append r2.path)
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 304)
    (by change 304 + _ ≤ 774;have := (fw 304).2;omega) (fw 304).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 306)
    (by change 306 + _ ≤ 774;have := (fw 306).2;omega) (fw 306).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 310)
    (by change 310 + _ ≤ 774;have := (fw 310).2;omega) (fw 310).1 noAccess) ?_
  exact .empty

def tagDataLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 422,fetchWidth (address b.entry 422) 422,[]⟩,
   ⟨address b.entry 424,fetchWidth (address b.entry 424) 424,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 428,fetchWidth (address b.entry 428) 428,[]⟩]

theorem tagData (e : Loaded l a) (h : Active l a s 422 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (tagDataLog a.b n) s t ∧ Active l a t 430 (n+1) ∧
      ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 16 ∧
      (HasWord s 22 a.b.q.sequence.toBitVec → HasWord t 22 a.b.q.sequence.toBitVec) ∧
      Scoped .linuxRV a.b (tagDataLog a.b n) := by
  have g := e.geometry
  have write : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have p0 : At (a := a) l s 422 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst422 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 16 rfl
  let u := regStep l.actualEntry 422 s 5 16
  change At (a := a) l u 424 at p1
  have dest : HasWord u 19 (a.b.atByte n) := h.cursor.regKeep (by decide)
  have val : HasWord u 5 16 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst424 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ dest val 0 rfl (BitVec.add_zero _) write write.2.1
  let y := storeStep l.actualEntry 424 u (a.physical (a.b.atByte n)) 1 ((16 : Address).setWidth 8)
  change At (a := a) l y 428 at p2
  have ptr : HasWord y 19 (a.b.atByte n) := dest.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 19) (dst := 19) (by decide +kernel)
    (inst428 y (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ ptr 1 rfl
  let t := regStep l.actualEntry 428 y 19 (a.b.atByte n+1)
  change At (a := a) l t 430 at p3
  have wrote : ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 16 :=
    byteWrite e (stage l.actualEntry 424 u) write 16
  have path := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 424,fetchWidth (address l.actualEntry 424) 424,
    [(.write,reg u .x19,1)]⟩] u y at path
  have addr : reg u .x19 = a.b.atByte n := by
    have q : u.regs.get? .x19 = some (a.b.atByte n) := dest
    simp [reg,q]
  rw [addr] at path
  have keep {i : Nat} {v : Address} (prev : HasWord s i v) (ok : xreg i ≠ xreg 19)
      (not5 : xreg i ≠ xreg 5) : HasWord t i v := by
    have k1 : HasWord u i v := prev.regKeep not5
    have k2 : HasWord y i v := k1.storeKeep
    exact k2.regKeep ok
  refine ⟨t,?_,⟨p3,keep h.sp (by decide) (by decide),
      keep h.arena (by decide) (by decide),
      keep h.packet (by decide) (by decide),
      keep h.connection (by decide) (by decide),
      ?_,
      keep h.limit (by decide) (by decide),
      keep h.report (by decide) (by decide),
      keep h.space (by decide) (by decide),
      keep h.start (by decide) (by decide)⟩,wrote,fun hseq => keep hseq (by decide) (by decide),?_⟩
  · rw [tagDataLog,e.located.entry];exact r0.path.append (path.append r2.path)
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 422)
    (by change 422 + _ ≤ 774;have := (fw 422).2;omega) (fw 422).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by change 424 + _ ≤ 774;have := (fw 424).2;omega) (fw 424).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 428)
    (by change 428 + _ ≤ 774;have := (fw 428).2;omega) (fw 428).1 noAccess) ?_
  exact .empty

def tagStreamsLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 550,fetchWidth (address b.entry 550) 550,[]⟩,
   ⟨address b.entry 552,fetchWidth (address b.entry 552) 552,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 556,fetchWidth (address b.entry 556) 556,[]⟩]

theorem tagStreams (e : Loaded l a) (h : Active l a s 550 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (tagStreamsLog a.b n) s t ∧ Active l a t 558 (n+1) ∧
      ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 18 ∧
      (HasWord s 22 a.b.q.sequence.toBitVec → HasWord t 22 a.b.q.sequence.toBitVec) ∧
      Scoped .linuxRV a.b (tagStreamsLog a.b n) := by
  have g := e.geometry
  have write : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have p0 : At (a := a) l s 550 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst550 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 18 rfl
  let u := regStep l.actualEntry 550 s 5 18
  change At (a := a) l u 552 at p1
  have dest : HasWord u 19 (a.b.atByte n) := h.cursor.regKeep (by decide)
  have val : HasWord u 5 18 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst552 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ dest val 0 rfl (BitVec.add_zero _) write write.2.1
  let y := storeStep l.actualEntry 552 u (a.physical (a.b.atByte n)) 1 ((18 : Address).setWidth 8)
  change At (a := a) l y 556 at p2
  have ptr : HasWord y 19 (a.b.atByte n) := dest.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 19) (dst := 19) (by decide +kernel)
    (inst556 y (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ ptr 1 rfl
  let t := regStep l.actualEntry 556 y 19 (a.b.atByte n+1)
  change At (a := a) l t 558 at p3
  have wrote : ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 18 :=
    byteWrite e (stage l.actualEntry 552 u) write 18
  have path := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 552,fetchWidth (address l.actualEntry 552) 552,
    [(.write,reg u .x19,1)]⟩] u y at path
  have addr : reg u .x19 = a.b.atByte n := by
    have q : u.regs.get? .x19 = some (a.b.atByte n) := dest
    simp [reg,q]
  rw [addr] at path
  have keep {i : Nat} {v : Address} (prev : HasWord s i v) (ok : xreg i ≠ xreg 19)
      (not5 : xreg i ≠ xreg 5) : HasWord t i v := by
    have k1 : HasWord u i v := prev.regKeep not5
    have k2 : HasWord y i v := k1.storeKeep
    exact k2.regKeep ok
  refine ⟨t,?_,⟨p3,keep h.sp (by decide) (by decide),
      keep h.arena (by decide) (by decide),
      keep h.packet (by decide) (by decide),
      keep h.connection (by decide) (by decide),
      ?_,
      keep h.limit (by decide) (by decide),
      keep h.report (by decide) (by decide),
      keep h.space (by decide) (by decide),
      keep h.start (by decide) (by decide)⟩,wrote,fun hseq => keep hseq (by decide) (by decide),?_⟩
  · rw [tagStreamsLog,e.located.entry];exact r0.path.append (path.append r2.path)
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 550)
    (by change 550 + _ ≤ 774;have := (fw 550).2;omega) (fw 550).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 552)
    (by change 552 + _ ≤ 774;have := (fw 552).2;omega) (fw 552).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 556)
    (by change 556 + _ ≤ 774;have := (fw 556).2;omega) (fw 556).1 noAccess) ?_
  exact .empty

def tagLog (b : Buffers) (n : Nat) : Recorded → List Event
  | .done => tagDoneLog b n
  | .retire => tagRetireLog b n
  | .data => tagDataLog b n
  | .streams => tagStreamsLog b n

theorem writeTag (e : Loaded l a) (c : Recorded) (h : Active l a s (emitAt c.control) n)
    (bank : Prepared a m s c.control) (fit : n < a.b.q.room) :
    ∃ t m', Path engine .linuxRV a.b (tagLog a.b n c) s t ∧
      Active l a t (emitAt c.control + 8) (n+1) ∧ Placed m m' (a.b.atByte n) [tag c.control] ∧
      Prepared a m' t c.control ∧
      Scoped .linuxRV a.b (tagLog a.b n c) := by
  cases c
  · obtain ⟨t,path,next,wrote,keep,scope⟩ := tagDone e h fit
    obtain ⟨m',put,kept⟩ := bank.1.placed e.geometry (n := n) (xs := [30]) fit wrote.single
    exact ⟨t,m',path,next,put,⟨kept,fun eq => keep (bank.2 eq)⟩,scope⟩
  · obtain ⟨t,path,next,wrote,keep,scope⟩ := tagRetire e h fit
    obtain ⟨m',put,kept⟩ := bank.1.placed e.geometry (n := n) (xs := [25]) fit wrote.single
    exact ⟨t,m',path,next,put,⟨kept,fun eq => keep (bank.2 eq)⟩,scope⟩
  · obtain ⟨t,path,next,wrote,keep,scope⟩ := tagData e h fit
    obtain ⟨m',put,kept⟩ := bank.1.placed e.geometry (n := n) (xs := [16]) fit wrote.single
    exact ⟨t,m',path,next,put,⟨kept,fun eq => keep (bank.2 eq)⟩,scope⟩
  · obtain ⟨t,path,next,wrote,keep,scope⟩ := tagStreams e h fit
    obtain ⟨m',put,kept⟩ := bank.1.placed e.geometry (n := n) (xs := [18]) fit wrote.single
    exact ⟨t,m',path,next,put,⟨kept,fun eq => keep (bank.2 eq)⟩,scope⟩

end Quic.AppFrames.RISCV64
