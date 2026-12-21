import Proofs.QuicFrameAckRISCV64EcnCheck
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64EcnSites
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

def ecnBackLog (b : Buffers) : List Event :=
  [⟨address b.entry 432,fetchWidth (address b.entry 432) 432,[(.read,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 434,fetchWidth (address b.entry 434) 434,[(.read,cell .linuxRV b 152,8)]⟩,
   ⟨address b.entry 436,fetchWidth (address b.entry 436) 436,[]⟩]

theorem ecnBackScope (e : Loaded l a) : Scoped .linuxRV a.b (ecnBackLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 432)
    (by change 432 + _ ≤ 536;have := (fw 432).2;omega) (fw 432).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 232,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 232) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 434)
    (by change 434 + _ ≤ 536;have := (fw 434).2;omega) (fw 434).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 152,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 152) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by change 436 + _ ≤ 536;have := (fw 436).2;omega) (fw 436).1 noAccess) ?_
  exact .empty

theorem ecnBack (e : Loaded l a) {q : Input} {u0 : RAMMachine} {next : Address}
    (act : Active l a q u0 432)
    (pkt : wordAt (bytes a u0) (cell .linuxRV a.b 232) = a.b.packet)
    (pos : wordAt (bytes a u0) (cell .linuxRV a.b 152) = next)
    {index : Address} (count : HasWord u0 24 (index)) :
    ∃ t, Path engine .linuxRV a.b (ecnBackLog a.b) u0 t ∧
      Active l a q t 438 ∧
      bytes a t = bytes a u0 ∧
      HasWord t 18 (a.b.packet + next) ∧ HasWord t 24 (index) := by
  have g := e.geometry
  have p0 := act.atSite
  have rd0 : canRead a.b (cell .linuxRV a.b 232) 8 :=
    ⟨by decide,g.cellAlign (d := 232) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 232) (by decide) (by decide))))))⟩
  have val0 : mappedBytes (mapping a u0) (cell .linuxRV a.b 232) 8 = a.b.packet :=
    (mappedWord (g.frameFit (d := 232) (by decide)) rfl).trans pkt
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 18) (by decide +kernel)
    (inst432 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ act.sp 232 rfl (cell .linuxRV a.b 232) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 432 u0 18 a.b.packet
  change At (a := a) l u1 434 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 432,
    fetchWidth (address l.actualEntry 432) 432,[(.read,reg u0 .x2+232,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,reg2 act.sp] at r0
  have h1 : HasWord u1 18 a.b.packet := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have rd1 : canRead a.b (cell .linuxRV a.b 152) 8 :=
    ⟨by decide,g.cellAlign (d := 152) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 152) (by decide) (by decide))))))⟩
  have val1 : mappedBytes (mapping a u1) (cell .linuxRV a.b 152) 8 = next :=
    (mappedWord (g.frameFit (d := 152) (by decide)) rfl).trans pos
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 2) (dst := 5) (by decide +kernel)
    (inst434 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ sp1 152 rfl (cell .linuxRV a.b 152) rfl rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 434 u1 5 next
  change At (a := a) l u2 436 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 434,
    fetchWidth (address l.actualEntry 434) 434,[(.read,reg u1 .x2+152,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have h2 : HasWord u2 5 next := word_set (validReg _ (by decide)) _
  have base : HasWord u2 18 a.b.packet := h1.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 18) (rhs := 5) (dst := 18) (by decide +kernel)
    (inst436 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ base h2 rfl
  let u3 := regStep l.actualEntry 436 u2 18 (a.b.packet+next)
  change At (a := a) l u3 438 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 436,
    fetchWidth (address l.actualEntry 436) 436,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  refine ⟨_,r0.append (r1.append (r2)),⟨p3,?_,?_,?_,?_,?_,?_⟩,rfl,word_set (validReg _ (by decide)) _,?_⟩
  all_goals iterate 3 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  · exact count

end Quic.FrameAck.RISCV64
