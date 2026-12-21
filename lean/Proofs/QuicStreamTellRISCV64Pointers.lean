import Proofs.QuicStreamTellRISCV64Slide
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

def pointersLog (b : Buffers) (x : Segment) : List Event :=
  [⟨address b.entry 390,fetchWidth (address b.entry 390) 390,[]⟩,
   ⟨address b.entry 394,fetchWidth (address b.entry 394) 394,[]⟩,
   ⟨address b.entry 398,fetchWidth (address b.entry 398) 398,[]⟩]

theorem pointersScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped .linuxRV a.b (pointersLog a.b x) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 390)
    (by change 390 + _ ≤ 900;have := (fw 390).2;omega) (fw 390).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 394)
    (by change 394 + _ ≤ 900;have := (fw 394).2;omega) (fw 394).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 398)
    (by change 398 + _ ≤ 900;have := (fw 398).2;omega) (fw 398).1 noAccess) ?_
  exact .empty

theorem pointers (e : Loaded l a) (act : Active l a s 390)
    (bank : Installed .linuxRV a.b (trimmed a.b m x n) (bytes a s) slots)
    (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n) (len : Remaining s x n)
    (span : BlockSpan a.b x) :
    ∃ t, Path engine .linuxRV a.b (pointersLog a.b x) s t ∧
      Active l a t 400 ∧
      Installed .linuxRV a.b (trimmed a.b m x n) (bytes a t) slots ∧
      HasWord t 11 (compact a.b x n).src ∧ HasWord t 10 (compact a.b x n).dst ∧
      HasWord t 12 (BitVec.ofNat 64 (x.data.length-n)) := by
  have g := e.geometry
  let u0 := s
  have p0 : At (a := a) l s 390 := act.atSite
  have ptr : HasWord s 20 (blockPtr a.b x) := base
  have size : HasWord s 22 (BitVec.ofNat 64 n) := amount
  have length : HasWord s 6 (BitVec.ofNat 64 (x.data.length-n)) := len
  obtain ⟨mv0,p1⟩ := one_addi e (off := 390) p0 (src := 20) (dst := 10) (by decide +kernel)
    (inst390 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ptr 24 rfl
  let u1 := regStep l.actualEntry 390 u0 10 (blockPtr a.b x+24)
  change At (a := a) l u1 394 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 390,
    fetchWidth (address l.actualEntry 390) 390,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (blockPtr a.b x+24) := word_set (validReg _ (by decide)) _
  have n1 : HasWord u1 22 (BitVec.ofNat 64 n) := size.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 22) (dst := 11) (by decide +kernel)
    (inst394 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 n1 rfl
  let u2 := regStep l.actualEntry 394 u1 11 (blockPtr a.b x+24+BitVec.ofNat 64 n)
  change At (a := a) l u2 398 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 394,
    fetchWidth (address l.actualEntry 394) 394,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (blockPtr a.b x+24+BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have len2 : HasWord u2 6 (BitVec.ofNat 64 (x.data.length-n)) :=
    (length.regKeep (by decide)).regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 6) (dst := 12) (by decide +kernel)
    (inst398 u2 (e.controls _ p2.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl len2 rfl
  rw [show (0 : Address) + BitVec.ofNat 64 (x.data.length-n) = BitVec.ofNat 64 (x.data.length-n) by simp] at mv2 p3
  let u3 := regStep l.actualEntry 398 u2 12 (BitVec.ofNat 64 (x.data.length-n))
  change At (a := a) l u3 400 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 398,
    fetchWidth (address l.actualEntry 398) 398,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 12 (BitVec.ofNat 64 (x.data.length-n)) := word_set (validReg _ (by decide)) _
  have keep (i : Nat) (w : Address) (h : HasWord s i w) (a : xreg i ≠ xreg 10)
      (b : xreg i ≠ xreg 11) (c : xreg i ≠ xreg 12) :
      HasWord u3 i w := ((h.regKeep a).regKeep b).regKeep c
  exact ⟨u3,r0.append (r1.append r2),
    ⟨p3,keep _ _ act.sp (by decide) (by decide) (by decide),
      keep _ _ act.arena (by decide) (by decide) (by decide),
      keep _ _ act.actions (by decide) (by decide) (by decide),
      keep _ _ act.stream (by decide) (by decide) (by decide),
      keep _ _ act.connection (by decide) (by decide) (by decide),
      keep _ _ act.freed (by decide) (by decide) (by decide)⟩,
    bank,h2.regKeep (by decide),(h1.regKeep (by decide)).regKeep (by decide),h3⟩

end Quic.StreamTell.RISCV64
