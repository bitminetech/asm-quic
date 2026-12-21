import Proofs.QuicOnAckRISCV64MarkRow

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

def nextRowLog (b : Buffers) : List Event :=
  [⟨address b.entry 266,fetchWidth (address b.entry 266) 266,[]⟩,
   ⟨address b.entry 268,fetchWidth (address b.entry 268) 268,[]⟩,
   ⟨address b.entry 270,fetchWidth (address b.entry 270) 270,[]⟩]

theorem nextRowScope (e : Loaded l a) : Scoped .linuxRV a.b (nextRowLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 266)
    (by change 266 + _ ≤ 752;have := (fw 266).2;omega) (fw 266).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 268)
    (by change 268 + _ ≤ 752;have := (fw 268).2;omega) (fw 268).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 270)
    (by change 270 + _ ≤ 752;have := (fw 270).2;omega) (fw 270).1 noAccess) ?_
  exact .empty

theorem nextRow (e : Loaded l a) (h : Walking l a q k m u z v n s 266) :
    ∃ t, Path engine .linuxRV a.b (nextRowLog a.b) s t ∧
      Walking l a q k m u z (v+24) (n-1) t 176 := by
  have act := h.sweep.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 266) p0 (src := 5) (dst := 5) (by decide +kernel)
    (inst266 u0 (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.ptr 24 rfl
  let u1 := regStep l.actualEntry 266 u0 5 (v+24)
  change At (a := a) l u1 268 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 266,
    fetchWidth (address l.actualEntry 266) 266,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 5 (v+24) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 268) p1 (src := 6) (dst := 6) (by decide +kernel)
    (inst268 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (h.left.regKeep (by decide)) (-1) rfl
  let u2 := regStep l.actualEntry 268 u1 6 (n+(-1))
  change At (a := a) l u2 270 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 268,
    fetchWidth (address l.actualEntry 268) 268,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (n+(-1)) := word_set (validReg _ (by decide)) _
  obtain ⟨mv,pc⟩ := one_jal e p2 (dest := 176) (by decide +kernel)
    (inst270 u2 (e.controls _ p2.frame).2.1) (-94) rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 270 u2 (address l.actualEntry 176)
  have r2 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 270,
    fetchWidth (address l.actualEntry 270) 270,[]⟩] u2 t at r2
  rw [← e.located.entry] at r2
  rw [← BitVec.sub_eq_add_neg] at h2
  refine ⟨t,r0.append (r1.append r2),⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,
    jump_keeps (h1.regKeep (by decide)) (by decide) (by decide),jump_keeps h2 (by decide) (by decide)⟩
  all_goals apply jump_keeps _ (by decide) (by decide)
  all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.sweep.batch
  · exact h.sweep.selected

end Quic.OnAck.RISCV64
