import Proofs.QuicFramesOutApplicationError
import Proofs.QuicFramesOutRISCV64Select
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

open Quic.StreamFrame.Registered (ByteWrite Placed)

def fallbackLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 250,fetchWidth (address b.entry 250) 250,[]⟩,
   ⟨address b.entry 252,fetchWidth (address b.entry 252) 252,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 256,fetchWidth (address b.entry 256) 256,[]⟩,
   ⟨address b.entry 258,fetchWidth (address b.entry 258) 258,[(.write,b.atByte (n+1),1)]⟩,
   ⟨address b.entry 262,fetchWidth (address b.entry 262) 262,[(.write,b.atByte (n+2),1)]⟩,
   ⟨address b.entry 266,fetchWidth (address b.entry 266) 266,[(.write,b.atByte (n+3),1)]⟩,
   ⟨address b.entry 270,fetchWidth (address b.entry 270) 270,[]⟩,
   ⟨address b.entry 272,fetchWidth (address b.entry 272) 272,[]⟩]

theorem fallbackScope (e : Loaded l a) (fit : a.b.start+n+4 ≤ 1184) :
    Scoped .linuxRV a.b (fallbackLog a.b n) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 250)
    (by change 250 + _ ≤ 1012;have := (fw 250).2;omega) (fw 250).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 252)
    (by change 252 + _ ≤ 1012;have := (fw 252).2;omega) (fw 252).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite (n := n) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 256)
    (by change 256 + _ ≤ 1012;have := (fw 256).2;omega) (fw 256).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 258)
    (by change 258 + _ ≤ 1012;have := (fw 258).2;omega) (fw 258).1 (singleAccess
      (x := (.write,a.b.atByte (n+1),1)) (g.atByteWrite (n := n+1) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 262)
    (by change 262 + _ ≤ 1012;have := (fw 262).2;omega) (fw 262).1 (singleAccess
      (x := (.write,a.b.atByte (n+2),1)) (g.atByteWrite (n := n+2) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 266)
    (by change 266 + _ ≤ 1012;have := (fw 266).2;omega) (fw 266).1 (singleAccess
      (x := (.write,a.b.atByte (n+3),1)) (g.atByteWrite (n := n+3) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 270)
    (by change 270 + _ ≤ 1012;have := (fw 270).2;omega) (fw 270).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 272)
    (by change 272 + _ ≤ 1012;have := (fw 272).2;omega) (fw 272).1 noAccess) ?_
  exact .empty

theorem emitFallback (e : Loaded l a) (h : Active l a s 250 n)
    (fit : a.b.start+n+4 ≤ 1184) :
    ∃ t, Path engine .linuxRV a.b (fallbackLog a.b n) s t ∧
      Active l a t 384 (n+4) ∧ Placed (bytes a s) (bytes a t) (a.b.atByte n) fallback := by
  have g := e.geometry
  let u0 := s
  have h0 := h
  have p0 := h.atSite
  obtain ⟨run0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst250 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 28 rfl
  let u1 := regStep l.actualEntry 250 u0 5 28
  change At (a := a) l u1 252 at p1
  have h1 : Active l a u1 252 n := h0.regNext p1 (by decide)
  have value1 : HasWord u1 5 28 := word_set (validReg _ (by decide)) _
  have r0 := run0.path
  have write0 : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  have addr0 : reg u1 .x19 = a.b.atByte n := by
    have q : u1.regs.get? .x19 = some (a.b.atByte n) := h1.cursor
    simp [reg,q]
  obtain ⟨run1,p2⟩ := one_store1 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst252 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ 28 (a.b.atByte n) h1.cursor value1 0 rfl (BitVec.add_zero _) write0 write0.2.1
  let u2 := storeStep l.actualEntry 252 u1 (a.physical (a.b.atByte n)) 1 ((28 : Address).setWidth 8)
  change At (a := a) l u2 256 at p2
  have h2 : Active l a u2 256 n := h1.storeNext p2
  have b0 : ByteWrite (bytes a u1) (bytes a u2) (a.b.atByte n) 28 :=
    byteWrite e (stage l.actualEntry 252 u1) write0 28
  have r1 := run1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 252,fetchWidth (address l.actualEntry 252) 252,
    [(.write,reg u1 .x19,1)]⟩] u1 u2 at r1
  rw [addr0] at r1
  obtain ⟨run2,p3⟩ := one_addi e p2 (src := 0) (dst := 5) (by decide +kernel)
    (inst256 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 12 rfl
  let u3 := regStep l.actualEntry 256 u2 5 12
  change At (a := a) l u3 258 at p3
  have h3 : Active l a u3 258 n := h2.regNext p3 (by decide)
  have value3 : HasWord u3 5 12 := word_set (validReg _ (by decide)) _
  have r2 := run2.path
  have write1 : canWrite a.b (a.b.atByte (n+1)) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  have addr1 : reg u3 .x19 = a.b.atByte n := by
    have q : u3.regs.get? .x19 = some (a.b.atByte n) := h3.cursor
    simp [reg,q]
  have loc1 : a.b.atByte n+1 = a.b.atByte (n+1) := atByte_add _ _ _
  obtain ⟨run3,p4⟩ := one_store1 e p3 (base := 19) (src := 5) (by decide +kernel)
    (inst258 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ 12 (a.b.atByte (n+1)) h3.cursor value3 1 rfl loc1 write1 write1.2.1
  let u4 := storeStep l.actualEntry 258 u3 (a.physical (a.b.atByte (n+1))) 1 ((12 : Address).setWidth 8)
  change At (a := a) l u4 262 at p4
  have h4 : Active l a u4 262 n := h3.storeNext p4
  have b1 : ByteWrite (bytes a u3) (bytes a u4) (a.b.atByte (n+1)) 12 :=
    byteWrite e (stage l.actualEntry 258 u3) write1 12
  have r3 := run3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 258,fetchWidth (address l.actualEntry 258) 258,
    [(.write,reg u3 .x19+1,1)]⟩] u3 u4 at r3
  rw [addr1,loc1] at r3
  have write2 : canWrite a.b (a.b.atByte (n+2)) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  have addr2 : reg u4 .x19 = a.b.atByte n := by
    have q : u4.regs.get? .x19 = some (a.b.atByte n) := h4.cursor
    simp [reg,q]
  have loc2 : a.b.atByte n+2 = a.b.atByte (n+2) := atByte_add _ _ _
  obtain ⟨run4,p5⟩ := one_store1 e p4 (base := 19) (src := 0) (by decide +kernel)
    (inst262 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (a.b.atByte (n+2)) h4.cursor rfl 2 rfl loc2 write2 write2.2.1
  let u5 := storeStep l.actualEntry 262 u4 (a.physical (a.b.atByte (n+2))) 1 ((0 : Address).setWidth 8)
  change At (a := a) l u5 266 at p5
  have h5 : Active l a u5 266 n := h4.storeNext p5
  have b2 : ByteWrite (bytes a u4) (bytes a u5) (a.b.atByte (n+2)) 0 :=
    byteWrite e (stage l.actualEntry 262 u4) write2 0
  have r4 := run4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 262,fetchWidth (address l.actualEntry 262) 262,
    [(.write,reg u4 .x19+2,1)]⟩] u4 u5 at r4
  rw [addr2,loc2] at r4
  have write3 : canWrite a.b (a.b.atByte (n+3)) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  have addr3 : reg u5 .x19 = a.b.atByte n := by
    have q : u5.regs.get? .x19 = some (a.b.atByte n) := h5.cursor
    simp [reg,q]
  have loc3 : a.b.atByte n+3 = a.b.atByte (n+3) := atByte_add _ _ _
  obtain ⟨run5,p6⟩ := one_store1 e p5 (base := 19) (src := 0) (by decide +kernel)
    (inst266 u5 (e.controls _ p5.frame).2.2) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (a.b.atByte (n+3)) h5.cursor rfl 3 rfl loc3 write3 write3.2.1
  let u6 := storeStep l.actualEntry 266 u5 (a.physical (a.b.atByte (n+3))) 1 ((0 : Address).setWidth 8)
  change At (a := a) l u6 270 at p6
  have h6 : Active l a u6 270 n := h5.storeNext p6
  have b3 : ByteWrite (bytes a u5) (bytes a u6) (a.b.atByte (n+3)) 0 :=
    byteWrite e (stage l.actualEntry 266 u5) write3 0
  have r5 := run5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 266,fetchWidth (address l.actualEntry 266) 266,
    [(.write,reg u5 .x19+3,1)]⟩] u5 u6 at r5
  rw [addr3,loc3] at r5
  obtain ⟨step,p7⟩ := one_addi e p6 (src := 19) (dst := 19) (by decide +kernel)
    (inst270 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h6.cursor 4 rfl
  let u7 := regStep l.actualEntry 270 u6 19 (a.b.atByte n+4)
  change At (a := a) l u7 272 at p7
  have h7 : Active l a u7 272 (n+4) := by
    refine ⟨p7,h6.sp.regKeep (by decide),h6.arena.regKeep (by decide),h6.packet.regKeep (by decide),
      h6.connection.regKeep (by decide),?_,h6.limit.regKeep (by decide),h6.report.regKeep (by decide),
      h6.sprec.regKeep (by decide),h6.space.regKeep (by decide),h6.start.regKeep (by decide)⟩
    rw [← atByte_add]
    exact word_set (validReg _ (by decide)) _
  obtain ⟨jump,p8⟩ := one_jal e p7 (dest := 384) (by decide +kernel)
    (inst272 u7 (e.controls _ p7.frame).2.1) 112 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have r6 := step.path
  have r7 := jump.path
  refine ⟨_,?_,h7.jumpNext p8,?_⟩
  · rw [fallbackLog,e.located.entry]
    exact r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7)))))))
  · exact placedFallback g fit b0 b1 b2 b3

end Quic.FramesOut.RISCV64
