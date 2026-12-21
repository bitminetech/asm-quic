import Proofs.QuicStreamTellRISCV64Budget

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def selectAllLog (b : Buffers) : List Event :=
  [⟨address b.entry 244,fetchWidth (address b.entry 244) 244,[]⟩]

theorem selectAllScope (e : Loaded l a) : Scoped .linuxRV a.b (selectAllLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 244)
    (by change 244 + _ ≤ 900;have := (fw 244).2;omega) (fw 244).1 noAccess) ?_
  exact .empty

def selectCapLog (b : Buffers) : List Event :=
  [⟨address b.entry 244,fetchWidth (address b.entry 244) 244,[]⟩,
   ⟨address b.entry 248,fetchWidth (address b.entry 248) 248,[]⟩]

theorem selectCapScope (e : Loaded l a) : Scoped .linuxRV a.b (selectCapLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 244)
    (by change 244 + _ ≤ 900;have := (fw 244).2;omega) (fw 244).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by change 248 + _ ≤ 900;have := (fw 248).2;omega) (fw 248).1 noAccess) ?_
  exact .empty

def sizePC : Nat := 250
def selectLog (b : Buffers) (room len : Nat) :=
  if len ≤ budget room then selectAllLog b else selectCapLog b

theorem selectScope (e : Loaded l a) (room len : Nat) :
    Scoped .linuxRV a.b (selectLog a.b room len) := by
  unfold selectLog
  split
  · exact selectAllScope e
  · exact selectCapScope e

theorem selectLength (e : Loaded l a) {u0 : RAMMachine} {room len : Nat} {off ptr : Address}
    (act : Active l a u0 selectPC)
    (small : room < 2^64) (sizeBound : len < 2^64)
    (head : HeadReg u0 off) (base : BlockReg u0 ptr)
    (high : HasWord u0 21 (BitVec.ofNat 64 (budget room))) (n : HasWord u0 22 (BitVec.ofNat 64 len)) :
    ∃ t, Path engine .linuxRV a.b (selectLog a.b room len) u0 t ∧
      (bytes a t) = (bytes a u0) ∧ Active l a t sizePC ∧
      HeadReg t off ∧ BlockReg t ptr ∧ HasWord t 22 (BitVec.ofNat 64 (portion room len)) := by
  have compare : (BitVec.ofNat 64 len).toNat ≤ (BitVec.ofNat 64 (budget room)).toNat ↔
      len ≤ budget room := choosePortion small sizeBound
  obtain ⟨p0,sp,arena,actions,stream,conn,freed⟩ := act
  unfold HeadReg at head
  unfold BlockReg at base
  have br := one_branch e (off := 244) p0 (lhs := 21) (rhs := 22) (target := 250) (by decide +kernel)
    (inst244 u0 (e.controls _ p0.frame).2.2) .ge 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) high n rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,compare] at br
  by_cases h : len ≤ budget room
  · rw [selectLog,if_pos h,portion,Nat.min_eq_left h]
    simp only [if_pos h] at br
    let u1 := jumpStep l.actualEntry 244 u0 (address l.actualEntry 250)
    have r0 := br.1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 244,
      fetchWidth (address l.actualEntry 244) 244,[]⟩] u0 u1 at r0
    rw [← e.located.entry] at r0
    refine ⟨u1,r0,rfl,⟨br.2,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      assumption
  · rw [selectLog,if_neg h,portion,Nat.min_eq_right (by omega)]
    simp only [if_neg h] at br
    let u1 := skipStep l.actualEntry 244 u0
    have r0 := br.1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 244,
      fetchWidth (address l.actualEntry 244) 244,[]⟩] u0 u1 at r0
    rw [← e.located.entry] at r0
    have p1 : At (a := a) l u1 248 := br.2
    have h1 : HasWord u1 21 (BitVec.ofNat 64 (budget room)) := skip_keeps high (by decide) (by decide)
    obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 21) (dst := 22) (by decide +kernel)
      (inst248 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h1 rfl
    rw [show (0 : Address) + BitVec.ofNat 64 (budget room) = BitVec.ofNat 64 (budget room) by simp] at mv1 p2
    let u2 := regStep l.actualEntry 248 u1 22 (BitVec.ofNat 64 (budget room))
    change At (a := a) l u2 250 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 248,
      fetchWidth (address l.actualEntry 248) 248,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    refine ⟨u2,r0.append r1,rfl,⟨p2,?_,?_,?_,?_,?_,?_⟩,?_,?_,word_set (validReg _ (by decide)) _⟩
    all_goals
      apply HasWord.regKeep _ (by decide)
      apply skip_keeps _ (by decide) (by decide)
      assumption

end Quic.StreamTell.RISCV64
