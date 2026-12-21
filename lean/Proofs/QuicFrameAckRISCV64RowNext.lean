import Proofs.QuicFrameAckRISCV64RowStore
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def rowNextLog (b : Buffers) : List Event :=
  [⟨address b.entry 392,fetchWidth (address b.entry 392) 392,[]⟩,
   ⟨address b.entry 394,fetchWidth (address b.entry 394) 394,[]⟩,
   ⟨address b.entry 396,fetchWidth (address b.entry 396) 396,[]⟩]

theorem rowNextScope (e : Loaded l a) : Scoped .linuxRV a.b (rowNextLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 392)
    (by change 392 + _ ≤ 536;have := (fw 392).2;omega) (fw 392).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 394)
    (by change 394 + _ ≤ 536;have := (fw 394).2;omega) (fw 394).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by change 396 + _ ≤ 536;have := (fw 396).2;omega) (fw 396).1 noAccess) ?_
  exact .empty

theorem rowNext (e : Loaded l a) {q : Input} {u0 : RAMMachine} {m : Bytes} {ys : Slots}
    {count index lo : Nat} {cur last : Address}
    (act : Active l a q u0 392)
    (bank : Working .linuxRV a.b m (bytes a u0) (held a) ys)
    (cursor : HasWord u0 18 (cur)) (stop : HasWord u0 19 (last))
    (num : HasWord u0 22 (BitVec.ofNat 64 (count+1))) (low : HasWord u0 23 (BitVec.ofNat 64 lo))
    (idx : HasWord u0 24 (BitVec.ofNat 64 index)) :
    ∃ t, Path engine .linuxRV a.b (rowNextLog a.b) u0 t ∧
      Active l a q t 262 ∧
      Working .linuxRV a.b m (bytes a t) (loopSlots a count lo (index+1)) ys ∧
      HasWord t 18 (cur) ∧ HasWord t 19 (last) ∧
      HasWord t 22 (BitVec.ofNat 64 count) ∧ HasWord t 23 (BitVec.ofNat 64 lo) ∧
      HasWord t 24 (BitVec.ofNat 64 (index+1)) := by
  have inc : BitVec.ofNat 64 index + 1 = BitVec.ofNat 64 (index+1) := by rw [BitVec.ofNat_add];rfl
  have dec : BitVec.ofNat 64 (count+1) - 1 = BitVec.ofNat 64 count := by
    rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 24) (dst := 24) (by decide +kernel)
    (inst392 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ idx 1 rfl
  have plus : BitVec.ofNat 64 index + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (index+1) := inc
  rw [plus] at mv0 p1
  let u1 := regStep l.actualEntry 392 u0 24 (BitVec.ofNat 64 (index+1))
  change At (a := a) l u1 394 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 392,
    fetchWidth (address l.actualEntry 392) 392,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 24 (BitVec.ofNat 64 (index+1)) := word_set (validReg _ (by decide)) _
  have num1 : HasWord u1 22 (BitVec.ofNat 64 (count+1)) := num.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 22) (dst := 22) (by decide +kernel)
    (inst394 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ num1 (-1) rfl
  have minus : BitVec.ofNat 64 (count+1) + sign_extend (m := 64) (-1 : BitVec 12) = BitVec.ofNat 64 count := by
    rw [show sign_extend (m := 64) (-1 : BitVec 12) = (-1 : Address) by decide,← BitVec.sub_eq_add_neg,dec]
  rw [minus] at mv1 p2
  let u2 := regStep l.actualEntry 394 u1 22 (BitVec.ofNat 64 count)
  change At (a := a) l u2 396 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 394,
    fetchWidth (address l.actualEntry 394) 394,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 22 (BitVec.ofNat 64 count) := word_set (validReg _ (by decide)) _
  obtain ⟨jump,pc⟩ := one_jal e p2 (dest := 262) (by decide +kernel)
    (inst396 u2 (e.controls _ p2.frame).2.1) (-134) rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 396 u2 (address l.actualEntry 262)
  have r2 := jump.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 396,
    fetchWidth (address l.actualEntry 396) 396,[]⟩] u2 t at r2
  rw [← e.located.entry] at r2
  have index2 : HasWord u2 24 (BitVec.ofNat 64 (index+1)) := h1.regKeep (by decide)
  refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,bank,?_,?_,h2.jump,?_,index2.jump⟩
  all_goals
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  · exact cursor
  · exact stop
  · exact low

end Quic.FrameAck.RISCV64
