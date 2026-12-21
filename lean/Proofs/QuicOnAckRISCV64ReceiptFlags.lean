import Proofs.QuicOnAckRISCV64Stamp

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

def foundBitLog (b : Buffers) : List Event :=
  [⟨address b.entry 236,fetchWidth (address b.entry 236) 236,[]⟩]

theorem foundBitScope (e : Loaded l a) : Scoped .linuxRV a.b (foundBitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 236)
    (by change 236 + _ ≤ 752;have := (fw 236).2;omega) (fw 236).1 noAccess) ?_
  exact .empty

theorem foundBit (e : Loaded l a) (h : Covered l a q k m u z v n row s 236) :
    ∃ t, Path engine .linuxRV a.b (foundBitLog a.b) s t ∧
      Covered l a q k m u (z.add 1) v n row t 240 := by
  have act := h.walk.sweep.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_ori e (off := 236) p0 (src := 23) (dst := 23) (by decide +kernel)
    (inst236 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.walk.sweep.batch 1 rfl
  let u1 := regStep l.actualEntry 236 u0 23 ((z.add 1).flags)
  change At (a := a) l u1 240 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 236,
    fetchWidth (address l.actualEntry 236) 236,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 23 ((z.add 1).flags) := word_set (validReg _ (by decide)) _
  refine ⟨u1,r0,⟨⟨⟨p1,?_,?_,?_,?_,?_,?_,?_⟩,h.walk.sweep.bank,h1,?_⟩,?_,?_⟩,?_,?_⟩
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.walk.sweep.selected
  · exact h.walk.ptr
  · exact h.walk.left
  · exact h.number
  · exact h.info

def stampBitLog (b : Buffers) : List Event :=
  [⟨address b.entry 248,fetchWidth (address b.entry 248) 248,[]⟩]

theorem stampBitScope (e : Loaded l a) : Scoped .linuxRV a.b (stampBitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 248)
    (by change 248 + _ ≤ 752;have := (fw 248).2;omega) (fw 248).1 noAccess) ?_
  exact .empty

theorem stampBit (e : Loaded l a) (h : Covered l a q k m u z v n row s 248) :
    ∃ t, Path engine .linuxRV a.b (stampBitLog a.b) s t ∧
      Covered l a q k m u (z.add 4) v n row t 252 := by
  have act := h.walk.sweep.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_ori e (off := 248) p0 (src := 23) (dst := 23) (by decide +kernel)
    (inst248 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.walk.sweep.batch 4 rfl
  let u1 := regStep l.actualEntry 248 u0 23 ((z.add 4).flags)
  change At (a := a) l u1 252 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 248,
    fetchWidth (address l.actualEntry 248) 248,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 23 ((z.add 4).flags) := word_set (validReg _ (by decide)) _
  refine ⟨u1,r0,⟨⟨⟨p1,?_,?_,?_,?_,?_,?_,?_⟩,h.walk.sweep.bank,h1,?_⟩,?_,?_⟩,?_,?_⟩
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.walk.sweep.selected
  · exact h.walk.ptr
  · exact h.walk.left
  · exact h.number
  · exact h.info

end Quic.OnAck.RISCV64
