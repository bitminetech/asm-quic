import Proofs.QuicFramesOutRISCV64AckMove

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

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def ackResetLog (b : Buffers) : List Event :=
  [⟨address b.entry 182,fetchWidth (address b.entry 182) 182,[(.write,b.sprec+40,8)]⟩,
   ⟨address b.entry 186,fetchWidth (address b.entry 186) 186,[]⟩,
   ⟨address b.entry 188,fetchWidth (address b.entry 188) 188,[(.write,b.sprec+48,8)]⟩]

theorem ackResetScope (e : Loaded l a) : Scoped .linuxRV a.b (ackResetLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 182)
    (by change 182 + _ ≤ 1012;have := (fw 182).2;omega) (fw 182).1 (singleAccess
      (x := (.write,a.b.sprec+40,8)) (Field.write a.b .linuxRV .count))) ?_
  refine Scoped.cons (g.observed (d := 186)
    (by change 186 + _ ≤ 1012;have := (fw 186).2;omega) (fw 186).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by change 188 + _ ≤ 1012;have := (fw 188).2;omega) (fw 188).1 (singleAccess
      (x := (.write,a.b.sprec+48,8)) (Field.write a.b .linuxRV .deadline))) ?_
  exact .empty

def resetTime (m : Bytes) (b : Buffers) :=
  written (written m (b.sprec+40) 0) (b.sprec+48) 18446744073709551615

theorem ackReset (e : Loaded l a) (h : Active l a s 182 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (ackResetLog a.b) s t ∧ Active l a t 192 n ∧
      Installed .linuxRV a.b (resetTime m a.b) (bytes a t) (dataSlots a) := by
  have g := e.geometry
  have p0 := h.atSite
  have wr0 : writes .linuxRV a.b (a.b.sprec+40) 8 := Field.write a.b .linuxRV .count
  have grant0 : canWrite a.b (a.b.sprec+40) 8 := ⟨by decide,Field.aligned g .count,wr0⟩
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 24) (src := 0) (by decide +kernel)
    (inst182 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (a.b.sprec+40) h.sprec rfl 40 rfl rfl grant0 grant0.2.1
  let u1 := storeStep l.actualEntry 182 s (a.physical (a.b.sprec+40)) 8 ((0 : Address).setWidth (8*8))
  have mem0 : bytes a u1 = written (bytes a s) (a.b.sprec+40) 0 :=
    store_bytes e (s := stage l.actualEntry 182 s) (g.writeValid wr0) grant0 0
  change At (a := a) l u1 186 at p1
  have h1 : Active l a u1 186 n := h.storeNext p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 182,fetchWidth (address l.actualEntry 182) 182,
    [(.write,reg s .x24+40,8)]⟩] s u1 at r0
  have sp0 : reg s .x24 = a.b.sprec := by
    have eq : s.regs.get? .x24 = some a.b.sprec := h.sprec
    simp [reg,eq]
  rw [sp0] at r0
  have bank0 := bank.writeState g (Field.valid g .count) mem0
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
    (inst186 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 4095 rfl
  let u2 := regStep l.actualEntry 186 u1 5 18446744073709551615
  have minus : HasWord u2 5 18446744073709551615 := word_set (validReg _ (by decide)) _
  change At (a := a) l u2 188 at p2
  have h2 : Active l a u2 188 n := h1.regNext p2 (by decide)
  have r1 := mv1.path
  have wr2 : writes .linuxRV a.b (a.b.sprec+48) 8 := Field.write a.b .linuxRV .deadline
  have grant2 : canWrite a.b (a.b.sprec+48) 8 := ⟨by decide,Field.aligned g .deadline,wr2⟩
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 24) (src := 5) (by decide +kernel)
    (inst188 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ 18446744073709551615 (a.b.sprec+48) h2.sprec minus 48 rfl rfl grant2 grant2.2.1
  let u3 := storeStep l.actualEntry 188 u2 (a.physical (a.b.sprec+48)) 8 ((18446744073709551615 : Address).setWidth (8*8))
  have mem2 : bytes a u3 = written (bytes a u2) (a.b.sprec+48) 18446744073709551615 :=
    store_bytes e (s := stage l.actualEntry 188 u2) (g.writeValid wr2) grant2 18446744073709551615
  change At (a := a) l u3 192 at p3
  have h3 : Active l a u3 192 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 188,fetchWidth (address l.actualEntry 188) 188,
    [(.write,reg u2 .x24+48,8)]⟩] u2 u3 at r2
  have sp2 : reg u2 .x24 = a.b.sprec := by
    have eq : u2.regs.get? .x24 = some a.b.sprec := h2.sprec
    simp [reg,eq]
  rw [sp2] at r2
  have bank2 := bank0.writeState g (Field.valid g .deadline) mem2
  rw [ackResetLog,e.located.entry]
  exact ⟨u3,r0.append (r1.append r2),h3,bank2⟩

end Quic.FramesOut.RISCV64
