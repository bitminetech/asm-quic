import Expected.QuicStreamOutVarint
import Proofs.QuicStreamOutRISCV64TagSites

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


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {n : Nat} {m : Bytes}

def tagResetLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 134,fetchWidth (address b.entry 134) 134,[]⟩,
   ⟨address b.entry 136,fetchWidth (address b.entry 136) 136,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 140,fetchWidth (address b.entry 140) 140,[]⟩]

theorem tagReset (e : Loaded l a) (h : Active l a s 134 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (tagResetLog a.b n) s t ∧ Active l a t 142 (n+1) ∧
      ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 4 ∧
      Scoped .linuxRV a.b (tagResetLog a.b n) := by
  have g := e.geometry
  have write : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have p0 : At (a := a) l s 134 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst134 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 4 rfl
  let u := regStep l.actualEntry 134 s 5 4
  change At (a := a) l u 136 at p1
  have dest : HasWord u 19 (a.b.atByte n) := h.cursor.regKeep (by decide)
  have val : HasWord u 5 4 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst136 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ dest val 0 rfl (BitVec.add_zero _) write write.2.1
  let y := storeStep l.actualEntry 136 u (a.physical (a.b.atByte n)) 1 ((4 : Address).setWidth 8)
  change At (a := a) l y 140 at p2
  have ptr : HasWord y 19 (a.b.atByte n) := dest.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 19) (dst := 19) (by decide +kernel)
    (inst140 y (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ ptr 1 rfl
  let t := regStep l.actualEntry 140 y 19 (a.b.atByte n+1)
  change At (a := a) l t 142 at p3
  have wrote : ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 4 :=
    byteWrite e (stage l.actualEntry 136 u) write 4
  have path := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 136,fetchWidth (address l.actualEntry 136) 136,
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
      keep h.stream (by decide) (by decide),
      keep h.connection (by decide) (by decide),
      ?_,
      keep h.limit (by decide) (by decide),
      keep h.slot (by decide) (by decide),
      keep h.report (by decide) (by decide),
      keep h.space (by decide) (by decide),
      keep h.start (by decide) (by decide)⟩,wrote,?_⟩
  · rw [tagResetLog,e.located.entry];exact r0.path.append (path.append r2.path)
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 134)
    (by change 134 + _ ≤ 1040;have := (fw 134).2;omega) (fw 134).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 136)
    (by change 136 + _ ≤ 1040;have := (fw 136).2;omega) (fw 136).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 140)
    (by change 140 + _ ≤ 1040;have := (fw 140).2;omega) (fw 140).1 noAccess) ?_
  exact .empty

def tagStopLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 336,fetchWidth (address b.entry 336) 336,[]⟩,
   ⟨address b.entry 338,fetchWidth (address b.entry 338) 338,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 342,fetchWidth (address b.entry 342) 342,[]⟩]

theorem tagStop (e : Loaded l a) (h : Active l a s 336 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (tagStopLog a.b n) s t ∧ Active l a t 344 (n+1) ∧
      ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 5 ∧
      Scoped .linuxRV a.b (tagStopLog a.b n) := by
  have g := e.geometry
  have write : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have p0 : At (a := a) l s 336 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst336 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 5 rfl
  let u := regStep l.actualEntry 336 s 5 5
  change At (a := a) l u 338 at p1
  have dest : HasWord u 19 (a.b.atByte n) := h.cursor.regKeep (by decide)
  have val : HasWord u 5 5 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst338 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ dest val 0 rfl (BitVec.add_zero _) write write.2.1
  let y := storeStep l.actualEntry 338 u (a.physical (a.b.atByte n)) 1 ((5 : Address).setWidth 8)
  change At (a := a) l y 342 at p2
  have ptr : HasWord y 19 (a.b.atByte n) := dest.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 19) (dst := 19) (by decide +kernel)
    (inst342 y (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ ptr 1 rfl
  let t := regStep l.actualEntry 342 y 19 (a.b.atByte n+1)
  change At (a := a) l t 344 at p3
  have wrote : ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 5 :=
    byteWrite e (stage l.actualEntry 338 u) write 5
  have path := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 338,fetchWidth (address l.actualEntry 338) 338,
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
      keep h.stream (by decide) (by decide),
      keep h.connection (by decide) (by decide),
      ?_,
      keep h.limit (by decide) (by decide),
      keep h.slot (by decide) (by decide),
      keep h.report (by decide) (by decide),
      keep h.space (by decide) (by decide),
      keep h.start (by decide) (by decide)⟩,wrote,?_⟩
  · rw [tagStopLog,e.located.entry];exact r0.path.append (path.append r2.path)
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 336)
    (by change 336 + _ ≤ 1040;have := (fw 336).2;omega) (fw 336).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 338)
    (by change 338 + _ ≤ 1040;have := (fw 338).2;omega) (fw 338).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 342)
    (by change 342 + _ ≤ 1040;have := (fw 342).2;omega) (fw 342).1 noAccess) ?_
  exact .empty

def tagCreditLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 514,fetchWidth (address b.entry 514) 514,[]⟩,
   ⟨address b.entry 516,fetchWidth (address b.entry 516) 516,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 520,fetchWidth (address b.entry 520) 520,[]⟩]

theorem tagCredit (e : Loaded l a) (h : Active l a s 514 n) (fit : n < a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (tagCreditLog a.b n) s t ∧ Active l a t 522 (n+1) ∧
      ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 17 ∧
      Scoped .linuxRV a.b (tagCreditLog a.b n) := by
  have g := e.geometry
  have write : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have p0 : At (a := a) l s 514 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst514 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 17 rfl
  let u := regStep l.actualEntry 514 s 5 17
  change At (a := a) l u 516 at p1
  have dest : HasWord u 19 (a.b.atByte n) := h.cursor.regKeep (by decide)
  have val : HasWord u 5 17 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst516 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ dest val 0 rfl (BitVec.add_zero _) write write.2.1
  let y := storeStep l.actualEntry 516 u (a.physical (a.b.atByte n)) 1 ((17 : Address).setWidth 8)
  change At (a := a) l y 520 at p2
  have ptr : HasWord y 19 (a.b.atByte n) := dest.storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 19) (dst := 19) (by decide +kernel)
    (inst520 y (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ ptr 1 rfl
  let t := regStep l.actualEntry 520 y 19 (a.b.atByte n+1)
  change At (a := a) l t 522 at p3
  have wrote : ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 17 :=
    byteWrite e (stage l.actualEntry 516 u) write 17
  have path := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 516,fetchWidth (address l.actualEntry 516) 516,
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
      keep h.stream (by decide) (by decide),
      keep h.connection (by decide) (by decide),
      ?_,
      keep h.limit (by decide) (by decide),
      keep h.slot (by decide) (by decide),
      keep h.report (by decide) (by decide),
      keep h.space (by decide) (by decide),
      keep h.start (by decide) (by decide)⟩,wrote,?_⟩
  · rw [tagCreditLog,e.located.entry];exact r0.path.append (path.append r2.path)
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 514)
    (by change 514 + _ ≤ 1040;have := (fw 514).2;omega) (fw 514).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 516)
    (by change 516 + _ ≤ 1040;have := (fw 516).2;omega) (fw 516).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 520)
    (by change 520 + _ ≤ 1040;have := (fw 520).2;omega) (fw 520).1 noAccess) ?_
  exact .empty

def tagLog (b : Buffers) (n : Nat) : Control → List Event
  | .reset => tagResetLog b n
  | .stop => tagStopLog b n
  | .credit => tagCreditLog b n

theorem writeTag (e : Loaded l a) (c : Control) (h : Active l a s (emitAt c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) (fit : n < a.b.q.room) :
    ∃ t m', Path engine .linuxRV a.b (tagLog a.b n c) s t ∧
      Active l a t (emitAt c + 8) (n+1) ∧ Placed m m' (a.b.atByte n) [tag c] ∧
      Installed .linuxRV a.b m' (bytes a t) (controlSlots a) ∧
      Scoped .linuxRV a.b (tagLog a.b n c) := by
  cases c
  · obtain ⟨t,path,next,wrote,scope⟩ := tagReset e h fit
    obtain ⟨m',put,kept⟩ := bank.placed e.geometry (n := n) (xs := [4]) fit wrote.single
    exact ⟨t,m',path,next,put,kept,scope⟩
  · obtain ⟨t,path,next,wrote,scope⟩ := tagStop e h fit
    obtain ⟨m',put,kept⟩ := bank.placed e.geometry (n := n) (xs := [5]) fit wrote.single
    exact ⟨t,m',path,next,put,kept,scope⟩
  · obtain ⟨t,path,next,wrote,scope⟩ := tagCredit e h fit
    obtain ⟨m',put,kept⟩ := bank.placed e.geometry (n := n) (xs := [17]) fit wrote.single
    exact ⟨t,m',path,next,put,kept,scope⟩

end Quic.StreamOut.RISCV64
