import Proofs.QuicFramesOutRISCV64SuffixTest
import Proofs.QuicFramesOutWord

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

open Quic.StreamFrame.Registered (ByteWrite Placed)

def firstZeroLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 358,fetchWidth (address b.entry 358) 358,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 362,fetchWidth (address b.entry 362) 362,[]⟩]

theorem firstZeroScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped .linuxRV a.b (firstZeroLog a.b n) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 358)
    (by change 358 + _ ≤ 1012;have := (fw 358).2;omega) (fw 358).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 362)
    (by change 362 + _ ≤ 1012;have := (fw 362).2;omega) (fw 362).1 noAccess) ?_
  exact .empty

theorem firstZero (e : Loaded l a) (h : Active l a s 358 0)
    (dst : HasWord s 10 (a.b.atByte n))
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine .linuxRV a.b (firstZeroLog a.b n) s t ∧
      Active l a t 366 (n+1) ∧ ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 0 := by
  have g := e.geometry
  have ok : canWrite a.b (a.b.atByte n) 1 := ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have addr : reg s .x10 = a.b.atByte n := by
    have q : s.regs.get? .x10 = some (a.b.atByte n) := dst
    simp [reg,q]
  obtain ⟨mv,p1⟩ := one_store1 e h.atSite (base := 10) (src := 0) (by decide +kernel)
    (inst358 s (e.controls _ h.atSite.frame).2.2) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (a.b.atByte n) dst rfl 0 rfl (BitVec.add_zero _) ok ok.2.1
  let u := storeStep l.actualEntry 358 s (a.physical (a.b.atByte n)) 1 ((0 : Address).setWidth 8)
  change At (a := a) l u 362 at p1
  have hu : Active l a u 362 0 := h.storeNext p1
  have val : HasWord u 10 (a.b.atByte n) := dst.storeKeep
  have r0 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 358,fetchWidth (address l.actualEntry 358) 358,
    [(.write,reg s .x10,1)]⟩] s u at r0
  rw [addr] at r0
  obtain ⟨step,p2⟩ := one_addi e p1 (src := 10) (dst := 19) (by decide +kernel)
    (inst362 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ val 1 rfl
  let t := regStep l.actualEntry 362 u 19 (a.b.atByte n+1)
  change At (a := a) l t 366 at p2
  refine ⟨t,?_,⟨p2,hu.sp.regKeep (by decide),hu.arena.regKeep (by decide),hu.packet.regKeep (by decide),
    hu.connection.regKeep (by decide),?_,hu.limit.regKeep (by decide),hu.report.regKeep (by decide),
    hu.sprec.regKeep (by decide),hu.space.regKeep (by decide),hu.start.regKeep (by decide)⟩,
    byteWrite e (stage l.actualEntry 358 s) ok 0⟩
  · rw [firstZeroLog,e.located.entry];exact r0.append step.path
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _

def extraZeroLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 378,fetchWidth (address b.entry 378) 378,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 382,fetchWidth (address b.entry 382) 382,[]⟩]

theorem extraZeroScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped .linuxRV a.b (extraZeroLog a.b n) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 378)
    (by change 378 + _ ≤ 1012;have := (fw 378).2;omega) (fw 378).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 382)
    (by change 382 + _ ≤ 1012;have := (fw 382).2;omega) (fw 382).1 noAccess) ?_
  exact .empty

theorem extraZero (e : Loaded l a) (h : Active l a s 378 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine .linuxRV a.b (extraZeroLog a.b n) s t ∧
      Active l a t 384 (n+1) ∧ ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 0 := by
  have g := e.geometry
  have ok : canWrite a.b (a.b.atByte n) 1 := ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have addr : reg s .x19 = a.b.atByte n := by
    have q : s.regs.get? .x19 = some (a.b.atByte n) := h.cursor
    simp [reg,q]
  obtain ⟨mv,p1⟩ := one_store1 e h.atSite (base := 19) (src := 0) (by decide +kernel)
    (inst378 s (e.controls _ h.atSite.frame).2.2) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (a.b.atByte n) h.cursor rfl 0 rfl (BitVec.add_zero _) ok ok.2.1
  let u := storeStep l.actualEntry 378 s (a.physical (a.b.atByte n)) 1 ((0 : Address).setWidth 8)
  change At (a := a) l u 382 at p1
  have hu : Active l a u 382 n := h.storeNext p1
  have val : HasWord u 19 (a.b.atByte n) := h.cursor.storeKeep
  have r0 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 378,fetchWidth (address l.actualEntry 378) 378,
    [(.write,reg s .x19,1)]⟩] s u at r0
  rw [addr] at r0
  obtain ⟨step,p2⟩ := one_addi e p1 (src := 19) (dst := 19) (by decide +kernel)
    (inst382 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ val 1 rfl
  let t := regStep l.actualEntry 382 u 19 (a.b.atByte n+1)
  change At (a := a) l t 384 at p2
  refine ⟨t,?_,⟨p2,hu.sp.regKeep (by decide),hu.arena.regKeep (by decide),hu.packet.regKeep (by decide),
    hu.connection.regKeep (by decide),?_,hu.limit.regKeep (by decide),hu.report.regKeep (by decide),
    hu.sprec.regKeep (by decide),hu.space.regKeep (by decide),hu.start.regKeep (by decide)⟩,
    byteWrite e (stage l.actualEntry 378 s) ok 0⟩
  · rw [extraZeroLog,e.located.entry];exact r0.append step.path
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _

end Quic.FramesOut.RISCV64
