import Proofs.QuicStreamTellRISCV64Shorten
import Proofs.QuicStreamTellTrim

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

def slideLog (b : Buffers) (x : Segment) : List Event :=
  [⟨address b.entry 380,fetchWidth (address b.entry 380) 380,[(.read,blockPtr b x+8,8)]⟩,
   ⟨address b.entry 384,fetchWidth (address b.entry 384) 384,[]⟩,
   ⟨address b.entry 386,fetchWidth (address b.entry 386) 386,[(.write,blockPtr b x+8,8)]⟩]

theorem slideScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped .linuxRV a.b (slideLog a.b x) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 380)
    (by change 380 + _ ≤ 900;have := (fw 380).2;omega) (fw 380).1 (singleAccess
      (x := (.read,blockPtr a.b x+8,8)) (show reads .linuxRV a.b (blockPtr a.b x+8) 8 from .inl (span.field g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by change 384 + _ ≤ 900;have := (fw 384).2;omega) (fw 384).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 386)
    (by change 386 + _ ≤ 900;have := (fw 386).2;omega) (fw 386).1 (singleAccess
      (x := (.write,blockPtr a.b x+8,8)) (show writes .linuxRV a.b (blockPtr a.b x+8) 8 from .inl (span.field g (d := 8) (by decide))))) ?_
  exact .empty

theorem slide (e : Loaded l a) (act : Active l a s 380)
    (bank : Installed .linuxRV a.b (shortened a.b m x n) (bytes a s) slots)
    (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n) (len : Remaining s x n)
    (span : BlockSpan a.b x)
    (offset : wordAt m (blockPtr a.b x+8) = BitVec.ofNat 64 x.offset) :
    ∃ t, Path engine .linuxRV a.b (slideLog a.b x) s t ∧
      Active l a t 390 ∧
      Installed .linuxRV a.b (trimmed a.b m x n) (bytes a t) slots ∧
      BlockReg t (blockPtr a.b x) ∧ Amount t n ∧ Remaining t x n := by
  have g := e.geometry
  let u0 := s
  have rd := span.field g (d := 8) (by decide)
  have p0 : At (a := a) l s 380 := act.atSite
  have ptr : HasWord s 20 (blockPtr a.b x) := base
  have size : HasWord s 22 (BitVec.ofNat 64 n) := amount
  have length : HasWord s 6 (BitVec.ofNat 64 (x.data.length-n)) := len
  have addr : s.regs.get? .x20 = some (blockPtr a.b x) := ptr
  have place : reg s .x20 = blockPtr a.b x := by simp [reg,addr]
  have fit : (blockPtr a.b x+8).toNat+8 ≤ 2^64 := subvalid g.state rd
  have val := (mappedWord (a := a) (s := s) fit rfl).trans (bank.afterShorten g span offset)
  have grant : canRead a.b (blockPtr a.b x+8) 8 :=
    ⟨by decide,span.fieldAlign g (d := 8) (by decide) (by decide),.inl rd⟩
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 20) (dst := 5) (by decide +kernel)
    (inst380 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 8 rfl
    (blockPtr a.b x+8) rfl grant (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 380 s 5 (BitVec.ofNat 64 x.offset)
  change At (a := a) l u1 384 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 380,
    fetchWidth (address l.actualEntry 380) 380,[(.read,reg s .x20+8,8)]⟩] s u1 at r0
  rw [← e.located.entry,place] at r0
  have h1 : HasWord u1 5 (BitVec.ofNat 64 x.offset) := word_set (validReg _ (by decide)) _
  have n1 : HasWord u1 22 (BitVec.ofNat 64 n) := size.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 5) (rhs := 22) (dst := 5) (by decide +kernel)
    (inst384 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 n1 rfl
  let u2 := regStep l.actualEntry 384 u1 5 (BitVec.ofNat 64 x.offset+BitVec.ofNat 64 n)
  change At (a := a) l u2 386 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 384,
    fetchWidth (address l.actualEntry 384) 384,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (BitVec.ofNat 64 x.offset+BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have ptr' : HasWord u2 20 (blockPtr a.b x) := (ptr.regKeep (by decide)).regKeep (by decide)
  have addr' : u2.regs.get? .x20 = some (blockPtr a.b x) := ptr'
  have place' : reg u2 .x20 = blockPtr a.b x := by simp [reg,addr']
  have wr : canWrite a.b (blockPtr a.b x+8) 8 :=
    ⟨by decide,span.fieldAlign g (d := 8) (by decide) (by decide),.inl rd⟩
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 20) (src := 5) (by decide +kernel)
    (inst386 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (blockPtr a.b x+8) ptr' h2 8 rfl rfl wr wr.2.1
  let u3 := storeStep l.actualEntry 386 u2 (a.physical (blockPtr a.b x+8)) 8 ((BitVec.ofNat 64 x.offset+BitVec.ofNat 64 n).setWidth (8*8))
  change At (a := a) l u3 390 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 386,
    fetchWidth (address l.actualEntry 386) 386,[(.write,reg u2 .x20+8,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,place'] at r2
  have store : bytes a u3 = written (bytes a s) (blockPtr a.b x+8) (BitVec.ofNat 64 x.offset+BitVec.ofNat 64 n) :=
    slot_store (off := 386) (s := u2) e ⟨wr,subvalid g.state rd⟩
  have after := bank.writeState g rd store
  have keep (i : Nat) (v : Address) (h : HasWord s i v) (ok : xreg i ≠ xreg 5) :
      HasWord u3 i v := ((h.regKeep ok).regKeep ok).storeKeep
  exact ⟨u3,r0.append (r1.append r2),
    ⟨p3,keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,
    after,keep _ _ ptr (by decide),keep _ _ size (by decide),keep _ _ length (by decide)⟩

end Quic.StreamTell.RISCV64
