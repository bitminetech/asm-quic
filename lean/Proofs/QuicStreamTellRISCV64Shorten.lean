import Proofs.QuicStreamTellRISCV64JumpZero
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

def shortenLog (b : Buffers) (x : Segment) : List Event :=
  [⟨address b.entry 372,fetchWidth (address b.entry 372) 372,[]⟩,
   ⟨address b.entry 376,fetchWidth (address b.entry 376) 376,[(.write,blockPtr b x+16,8)]⟩]

theorem shortenScope (e : Loaded l a) (span : BlockSpan a.b x) : Scoped .linuxRV a.b (shortenLog a.b x) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 372)
    (by change 372 + _ ≤ 900;have := (fw 372).2;omega) (fw 372).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 376)
    (by change 376 + _ ≤ 900;have := (fw 376).2;omega) (fw 376).1 (singleAccess
      (x := (.write,blockPtr a.b x+16,8)) (show writes .linuxRV a.b (blockPtr a.b x+16) 8 from .inl (span.field g (d := 16) (by decide))))) ?_
  exact .empty

def Remaining (t : RAMMachine) (x : Segment) (n : Nat) :=
  HasWord t 6 (BitVec.ofNat 64 (x.data.length-n))

theorem shorten (e : Loaded l a) (act : Active l a s partialPC)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (base : BlockReg s (blockPtr a.b x)) (amount : Amount s n) (len : LengthReg s x)
    (span : BlockSpan a.b x) (lt : n < x.data.length) :
    ∃ t, Path engine .linuxRV a.b (shortenLog a.b x) s t ∧
      Active l a t 380 ∧
      Installed .linuxRV a.b (shortened a.b m x n) (bytes a t) slots ∧
      BlockReg t (blockPtr a.b x) ∧ Amount t n ∧ Remaining t x n := by
  have g := e.geometry
  let u0 := s
  have rd := span.field g (d := 16) (by decide)
  have p0 : At (a := a) l s 372 := act.atSite
  have ptr : HasWord s 20 (blockPtr a.b x) := base
  have size : HasWord s 22 (BitVec.ofNat 64 n) := amount
  have length : HasWord s 6 (BitVec.ofNat 64 (x.data.length)) := len
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 6) (rhs := 22) (dst := 6) (by decide +kernel)
    (inst372 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ length size rfl
  rw [shrink (Nat.le_of_lt lt)] at mv0 p1
  let u1 := regStep l.actualEntry 372 u0 6 (BitVec.ofNat 64 (x.data.length-n))
  change At (a := a) l u1 376 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 372,
    fetchWidth (address l.actualEntry 372) 372,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 6 (BitVec.ofNat 64 (x.data.length-n)) := word_set (validReg _ (by decide)) _
  have ptr' : HasWord u1 20 (blockPtr a.b x) := ptr.regKeep (by decide)
  have addr' : u1.regs.get? .x20 = some (blockPtr a.b x) := ptr'
  have place' : reg u1 .x20 = blockPtr a.b x := by simp [reg,addr']
  have wr : canWrite a.b (blockPtr a.b x+16) 8 :=
    ⟨by decide,span.fieldAlign g (d := 16) (by decide) (by decide),.inl rd⟩
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 20) (src := 6) (by decide +kernel)
    (inst376 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (blockPtr a.b x+16) ptr' h1 16 rfl rfl wr wr.2.1
  let u2 := storeStep l.actualEntry 376 u1 (a.physical (blockPtr a.b x+16)) 8 ((BitVec.ofNat 64 (x.data.length-n)).setWidth (8*8))
  change At (a := a) l u2 380 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 376,
    fetchWidth (address l.actualEntry 376) 376,[(.write,reg u1 .x20+16,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,place'] at r1
  have store : bytes a u2 = written (bytes a s) (blockPtr a.b x+16) (BitVec.ofNat 64 (x.data.length-n)) :=
    slot_store (off := 376) (s := u1) e ⟨wr,subvalid g.state rd⟩
  have after := bank.writeState g rd store
  have keep (i : Nat) (v : Address) (h : HasWord s i v) (ok : xreg i ≠ xreg 6) :
      HasWord u2 i v := (h.regKeep ok).storeKeep
  exact ⟨u2,r0.append r1,
    ⟨p2,keep _ _ act.sp (by decide),
      keep _ _ act.arena (by decide),
      keep _ _ act.actions (by decide),
      keep _ _ act.stream (by decide),
      keep _ _ act.connection (by decide),
      keep _ _ act.freed (by decide)⟩,
    after,keep _ _ ptr (by decide),keep _ _ size (by decide),h1.storeKeep⟩

end Quic.StreamTell.RISCV64
