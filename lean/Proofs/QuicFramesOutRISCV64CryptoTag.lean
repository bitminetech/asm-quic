import Proofs.QuicFramesOutRISCV64CryptoTagSites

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

variable {q : Quic.FramesOut.State}

def cryptoTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 544,fetchWidth (address b.entry 544) 544,[]⟩,
   ⟨address b.entry 546,fetchWidth (address b.entry 546) 546,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 550,fetchWidth (address b.entry 550) 550,[]⟩]

theorem cryptoTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped .linuxRV a.b (cryptoTagLog a.b n) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 544)
    (by change 544 + _ ≤ 1012;have := (fw 544).2;omega) (fw 544).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 546)
    (by change 546 + _ ≤ 1012;have := (fw 546).2;omega) (fw 546).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 550)
    (by change 550 + _ ≤ 1012;have := (fw 550).2;omega) (fw 550).1 noAccess) ?_
  exact .empty

theorem cryptoTag (e : Loaded l a) (h : Active l a s 544 n)
    (fit : a.b.start+n < 1184) (picked : Chosen a.b s q) :
    ∃ t, Path engine .linuxRV a.b (cryptoTagLog a.b n) s t ∧
      Active l a t 552 (n+1) ∧ ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 6 ∧ Chosen a.b t q := by
  have g := e.geometry
  have p0 := h.atSite
  obtain ⟨run0,p1⟩ := one_addi e p0 (src := 0) (dst := 29) (by decide +kernel)
    (inst544 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 6 rfl
  let u1 := regStep l.actualEntry 544 s 29 6
  change At (a := a) l u1 546 at p1
  have h1 : Active l a u1 546 n := h.regNext p1 (by decide)
  have value1 : HasWord u1 29 6 := word_set (validReg _ (by decide)) _
  let u2 := u1
  have h2 := h1
  have value2 := value1
  have write0 : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have addr0 : reg u2 .x19 = a.b.atByte n := by
    have q : u2.regs.get? .x19 = some (a.b.atByte n) := h2.cursor
    simp [reg,q]
  obtain ⟨run2,p3⟩ := one_store1 e h2.atSite (base := 19) (src := 29) (by decide +kernel)
    (inst546 u2 (e.controls _ h2.atSite.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ 6 (a.b.atByte n) h2.cursor value2 0 rfl (BitVec.add_zero _) write0 write0.2.1
  let u3 := storeStep l.actualEntry 546 u2 (a.physical (a.b.atByte n)) 1 ((6 : Address).setWidth 8)
  change At (a := a) l u3 550 at p3
  have h3 : Active l a u3 550 n := h2.storeNext p3
  have r2 := run2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 546,fetchWidth (address l.actualEntry 546) 546,
    [(.write,reg u2 .x19,1)]⟩] u2 u3 at r2
  rw [addr0] at r2
  obtain ⟨step,p4⟩ := one_addi e p3 (src := 19) (dst := 19) (by decide +kernel)
    (inst550 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h3.cursor 1 rfl
  let t := regStep l.actualEntry 550 u3 19 (a.b.atByte n+1)
  change At (a := a) l t 552 at p4
  refine ⟨t,?_,⟨p4,h3.sp.regKeep (by decide),h3.arena.regKeep (by decide),h3.packet.regKeep (by decide),
    h3.connection.regKeep (by decide),?_,h3.limit.regKeep (by decide),h3.report.regKeep (by decide),
    h3.sprec.regKeep (by decide),h3.space.regKeep (by decide),h3.start.regKeep (by decide)⟩,
    byteWrite e (stage l.actualEntry 546 u2) write0 6,?_⟩
  · rw [cryptoTagLog,e.located.entry];exact run0.path.append (r2.append step.path)
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _
  · exact ⟨((picked.1.regKeep (by decide)).storeKeep).regKeep (by decide),
      ((picked.2.regKeep (by decide)).storeKeep).regKeep (by decide)⟩

def pingTagLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 926,fetchWidth (address b.entry 926) 926,[]⟩,
   ⟨address b.entry 928,fetchWidth (address b.entry 928) 928,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 932,fetchWidth (address b.entry 932) 932,[]⟩]

theorem pingTagScope (e : Loaded l a) (fit : a.b.start + n < 1184) : Scoped .linuxRV a.b (pingTagLog a.b n) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 926)
    (by change 926 + _ ≤ 1012;have := (fw 926).2;omega) (fw 926).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 928)
    (by change 928 + _ ≤ 1012;have := (fw 928).2;omega) (fw 928).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 932)
    (by change 932 + _ ≤ 1012;have := (fw 932).2;omega) (fw 932).1 noAccess) ?_
  exact .empty

theorem pingTag (e : Loaded l a) (h : Active l a s 926 n)
    (fit : a.b.start+n < 1184) :
    ∃ t, Path engine .linuxRV a.b (pingTagLog a.b n) s t ∧
      Active l a t 934 (n+1) ∧ ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 1 := by
  have g := e.geometry
  have p0 := h.atSite
  obtain ⟨run0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst926 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 926 s 5 1
  change At (a := a) l u1 928 at p1
  have h1 : Active l a u1 928 n := h.regNext p1 (by decide)
  have value1 : HasWord u1 5 1 := word_set (validReg _ (by decide)) _
  let u2 := u1
  have h2 := h1
  have value2 := value1
  have write0 : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have addr0 : reg u2 .x19 = a.b.atByte n := by
    have q : u2.regs.get? .x19 = some (a.b.atByte n) := h2.cursor
    simp [reg,q]
  obtain ⟨run2,p3⟩ := one_store1 e h2.atSite (base := 19) (src := 5) (by decide +kernel)
    (inst928 u2 (e.controls _ h2.atSite.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ 1 (a.b.atByte n) h2.cursor value2 0 rfl (BitVec.add_zero _) write0 write0.2.1
  let u3 := storeStep l.actualEntry 928 u2 (a.physical (a.b.atByte n)) 1 ((1 : Address).setWidth 8)
  change At (a := a) l u3 932 at p3
  have h3 : Active l a u3 932 n := h2.storeNext p3
  have r2 := run2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 928,fetchWidth (address l.actualEntry 928) 928,
    [(.write,reg u2 .x19,1)]⟩] u2 u3 at r2
  rw [addr0] at r2
  obtain ⟨step,p4⟩ := one_addi e p3 (src := 19) (dst := 19) (by decide +kernel)
    (inst932 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h3.cursor 1 rfl
  let t := regStep l.actualEntry 932 u3 19 (a.b.atByte n+1)
  change At (a := a) l t 934 at p4
  refine ⟨t,?_,⟨p4,h3.sp.regKeep (by decide),h3.arena.regKeep (by decide),h3.packet.regKeep (by decide),
    h3.connection.regKeep (by decide),?_,h3.limit.regKeep (by decide),h3.report.regKeep (by decide),
    h3.sprec.regKeep (by decide),h3.space.regKeep (by decide),h3.start.regKeep (by decide)⟩,
    byteWrite e (stage l.actualEntry 928 u2) write0 1⟩
  · rw [pingTagLog,e.located.entry];exact run0.path.append (r2.append step.path)
  · rw [← atByte_next];exact word_set (validReg _ (by decide)) _

end Quic.FramesOut.RISCV64
