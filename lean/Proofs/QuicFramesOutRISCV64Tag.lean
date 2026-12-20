import Proofs.QuicFramesOutApplicationError
import Proofs.QuicFramesOutRISCV64CloseChoice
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

def transportTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 274,fetchWidth (address b.entry 274) 274,[]⟩,
   ⟨address b.entry 276,fetchWidth (address b.entry 276) 276,[(.write,b.atByte n,1)]⟩]

theorem transportTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped .linuxRV a.b (transportTagLog a.b n) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 274)
    (by change 274 + _ ≤ 1012;have := (fw 274).2;omega) (fw 274).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 276)
    (by change 276 + _ ≤ 1012;have := (fw 276).2;omega) (fw 276).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

theorem transportTag (e : Loaded l a) (h : Active l a s 274 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine .linuxRV a.b (transportTagLog a.b n) s t ∧
      Active l a t 280 n ∧ ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 28 := by
  have g := e.geometry
  have p0 := h.atSite
  obtain ⟨run0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst274 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 28 rfl
  let u1 := regStep l.actualEntry 274 s 5 28
  change At (a := a) l u1 276 at p1
  have h1 : Active l a u1 276 n := h.regNext p1 (by decide)
  have value1 : HasWord u1 5 28 := word_set (validReg _ (by decide)) _
  let u2 := u1
  have h2 := h1
  have value2 := value1
  have write0 : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have addr0 : reg u2 .x19 = a.b.atByte n := by
    have q : u2.regs.get? .x19 = some (a.b.atByte n) := h2.cursor
    simp [reg,q]
  obtain ⟨run2,p3⟩ := one_store1 e h2.atSite (base := 19) (src := 5) (by decide +kernel)
    (inst276 u2 (e.controls _ h2.atSite.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ 28 (a.b.atByte n) h2.cursor value2 0 rfl (BitVec.add_zero _) write0 write0.2.1
  let u3 := storeStep l.actualEntry 276 u2 (a.physical (a.b.atByte n)) 1 ((28 : Address).setWidth 8)
  change At (a := a) l u3 280 at p3
  have h3 : Active l a u3 280 n := h2.storeNext p3
  have r2 := run2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 276,fetchWidth (address l.actualEntry 276) 276,
    [(.write,reg u2 .x19,1)]⟩] u2 u3 at r2
  rw [addr0] at r2
  refine ⟨u3,?_,h3,byteWrite e (stage l.actualEntry 276 u2) write0 28⟩
  rw [transportTagLog,e.located.entry]
  exact run0.path.append r2

def applicationTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 246,fetchWidth (address b.entry 246) 246,[]⟩,
   ⟨address b.entry 248,fetchWidth (address b.entry 248) 248,[]⟩,
   ⟨address b.entry 276,fetchWidth (address b.entry 276) 276,[(.write,b.atByte n,1)]⟩]

theorem applicationTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped .linuxRV a.b (applicationTagLog a.b n) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 246)
    (by change 246 + _ ≤ 1012;have := (fw 246).2;omega) (fw 246).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by change 248 + _ ≤ 1012;have := (fw 248).2;omega) (fw 248).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 276)
    (by change 276 + _ ≤ 1012;have := (fw 276).2;omega) (fw 276).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  exact .empty

theorem applicationTag (e : Loaded l a) (h : Active l a s 246 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine .linuxRV a.b (applicationTagLog a.b n) s t ∧
      Active l a t 280 n ∧ ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 29 := by
  have g := e.geometry
  have p0 := h.atSite
  obtain ⟨run0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst246 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 29 rfl
  let u1 := regStep l.actualEntry 246 s 5 29
  change At (a := a) l u1 248 at p1
  have h1 : Active l a u1 248 n := h.regNext p1 (by decide)
  have value1 : HasWord u1 5 29 := word_set (validReg _ (by decide)) _
  obtain ⟨jump,p2⟩ := one_jal e p1 (dest := 276) (by decide +kernel)
    (inst248 u1 (e.controls _ p1.frame).2.1) 28 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let u2 := jumpStep l.actualEntry 248 u1 (address l.actualEntry 276)
  have h2 : Active l a u2 276 n := h1.jumpNext p2
  have value2 : HasWord u2 5 29 := value1.jump
  have write0 : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have addr0 : reg u2 .x19 = a.b.atByte n := by
    have q : u2.regs.get? .x19 = some (a.b.atByte n) := h2.cursor
    simp [reg,q]
  obtain ⟨run2,p3⟩ := one_store1 e h2.atSite (base := 19) (src := 5) (by decide +kernel)
    (inst276 u2 (e.controls _ h2.atSite.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ 29 (a.b.atByte n) h2.cursor value2 0 rfl (BitVec.add_zero _) write0 write0.2.1
  let u3 := storeStep l.actualEntry 276 u2 (a.physical (a.b.atByte n)) 1 ((29 : Address).setWidth 8)
  change At (a := a) l u3 280 at p3
  have h3 : Active l a u3 280 n := h2.storeNext p3
  have r2 := run2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 276,fetchWidth (address l.actualEntry 276) 276,
    [(.write,reg u2 .x19,1)]⟩] u2 u3 at r2
  rw [addr0] at r2
  refine ⟨u3,?_,h3,byteWrite e (stage l.actualEntry 276 u2) write0 29⟩
  rw [applicationTagLog,e.located.entry]
  exact run0.path.append (jump.path.append r2)

end Quic.FramesOut.RISCV64
