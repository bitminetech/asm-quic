import Proofs.QuicOnAckRISCV64FilterSent
import Proofs.QuicOnAckRISCV64ReceiptFlags

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def anyAckLog (b : Buffers) : List Event :=
  [⟨address b.entry 368,fetchWidth (address b.entry 368) 368,[]⟩]

theorem anyAckScope (e : Loaded l a) : Scoped .linuxRV a.b (anyAckLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 368)
    (by change 368 + _ ≤ 752;have := (fw 368).2;omega) (fw 368).1 noAccess) ?_
  exact .empty

theorem anyAck (e : Loaded l a) (h : Pending l a q k m u z v n row s 368) :
    ∃ t, Path engine .linuxRV a.b (anyAckLog a.b) s t ∧
      Pending l a q k m u (z.add 1) v n row t 372 := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_ori e (off := 368) p0 (src := 23) (dst := 23) (by decide +kernel)
    (inst368 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.1.cursor.sweep.batch 1 rfl
  let u1 := regStep l.actualEntry 368 u0 23 ((z.add 1).flags)
  change At (a := a) l u1 372 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 368,
    fetchWidth (address l.actualEntry 368) 368,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 23 ((z.add 1).flags) := word_set (validReg _ (by decide)) _
  refine ⟨u1,r0,⟨⟨⟨⟨p1,?_,?_,?_,?_,?_,?_,?_⟩,h.1.cursor.sweep.bank,h1,?_⟩,?_⟩,?_,?_⟩,?_⟩
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.1.cursor.sweep.selected
  · exact h.1.cursor.index
  · exact h.1.ptr
  · exact h.1.info
  · exact h.2

def elicitingAckLog (b : Buffers) : List Event :=
  [⟨address b.entry 384,fetchWidth (address b.entry 384) 384,[]⟩]

theorem elicitingAckScope (e : Loaded l a) : Scoped .linuxRV a.b (elicitingAckLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 384)
    (by change 384 + _ ≤ 752;have := (fw 384).2;omega) (fw 384).1 noAccess) ?_
  exact .empty

theorem elicitingAck (e : Loaded l a) (h : Pending l a q k m u z v n row s 384) :
    ∃ t, Path engine .linuxRV a.b (elicitingAckLog a.b) s t ∧
      Pending l a q k m u (z.add 2) v n row t 388 := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_ori e (off := 384) p0 (src := 23) (dst := 23) (by decide +kernel)
    (inst384 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.1.cursor.sweep.batch 2 rfl
  let u1 := regStep l.actualEntry 384 u0 23 ((z.add 2).flags)
  change At (a := a) l u1 388 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 384,
    fetchWidth (address l.actualEntry 384) 384,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 23 ((z.add 2).flags) := word_set (validReg _ (by decide)) _
  refine ⟨u1,r0,⟨⟨⟨⟨p1,?_,?_,?_,?_,?_,?_,?_⟩,h.1.cursor.sweep.bank,h1,?_⟩,?_⟩,?_,?_⟩,?_⟩
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.1.cursor.sweep.selected
  · exact h.1.cursor.index
  · exact h.1.ptr
  · exact h.1.info
  · exact h.2

def topAckLog (b : Buffers) : List Event :=
  [⟨address b.entry 396,fetchWidth (address b.entry 396) 396,[]⟩]

theorem topAckScope (e : Loaded l a) : Scoped .linuxRV a.b (topAckLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 396)
    (by change 396 + _ ≤ 752;have := (fw 396).2;omega) (fw 396).1 noAccess) ?_
  exact .empty

theorem topAck (e : Loaded l a) (h : Pending l a q k m u z v n row s 396) :
    ∃ t, Path engine .linuxRV a.b (topAckLog a.b) s t ∧
      Pending l a q k m u (z.add 4) v n row t 400 := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_ori e (off := 396) p0 (src := 23) (dst := 23) (by decide +kernel)
    (inst396 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.1.cursor.sweep.batch 4 rfl
  let u1 := regStep l.actualEntry 396 u0 23 ((z.add 4).flags)
  change At (a := a) l u1 400 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 396,
    fetchWidth (address l.actualEntry 396) 396,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 23 ((z.add 4).flags) := word_set (validReg _ (by decide)) _
  refine ⟨u1,r0,⟨⟨⟨⟨p1,?_,?_,?_,?_,?_,?_,?_⟩,h.1.cursor.sweep.bank,h1,?_⟩,?_⟩,?_,?_⟩,?_⟩
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.1.cursor.sweep.selected
  · exact h.1.cursor.index
  · exact h.1.ptr
  · exact h.1.info
  · exact h.2

end Quic.OnAck.RISCV64
