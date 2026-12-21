import Proofs.QuicStreamTellRISCV64OpenCost
import Proofs.QuicStreamTellOpenBytes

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

def guardLog (b : Buffers) : List Event :=
  [⟨address b.entry 178,fetchWidth (address b.entry 178) 178,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 182,fetchWidth (address b.entry 182) 182,[]⟩,
   ⟨address b.entry 186,fetchWidth (address b.entry 186) 186,[]⟩]

theorem guardScope (e : Loaded l a) : Scoped .linuxRV a.b (guardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 178)
    (by change 178 + _ ≤ 900;have := (fw 178).2;omega) (fw 178).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 182)
    (by change 182 + _ ≤ 900;have := (fw 182).2;omega) (fw 182).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 186)
    (by change 186 + _ ≤ 900;have := (fw 186).2;omega) (fw 186).1 noAccess) ?_
  exact .empty

theorem guardPath (e : Loaded l a) {u0 : RAMMachine} {fl : Address}
    (active : Active l a u0 178)
    (word : Quic.StreamFree.Registered.wordAt (bytes a u0) (a.b.stream+48) = fl)
    (pending : fl &&& 2 = 0) :
    ∃ t, Path engine .linuxRV a.b (guardLog a.b) u0 t ∧
      (bytes a t) = (bytes a u0) ∧ Active l a t 190 := by
  obtain ⟨p0,sp,arena,actions,stream,conn,freed⟩ := active
  have g := e.geometry
  have ptr0 : HasWord u0 18 a.b.stream := stream
  have place0 : reg u0 .x18 = a.b.stream := by
    change u0.regs.get? .x18 = some a.b.stream at ptr0
    simp [reg,ptr0]
  have hit0 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have rd0 : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,g.streamAligned (d := 48) (by decide) (by decide),.inl hit0⟩
  have val0 : mappedBytes (mapping a u0) (a.b.stream+48) 8 = fl :=
    (mappedWord (subvalid g.state hit0) rfl).trans (word)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst178 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr0 48 rfl (a.b.stream+48) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 178 u0 5 fl
  change At (a := a) l u1 182 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 178,
    fetchWidth (address l.actualEntry 178) 178,[(.read,reg u0 .x18+48,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 fl := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst182 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 2 rfl
  let u2 := regStep l.actualEntry 182 u1 5 (fl &&& 2)
  change At (a := a) l u2 186 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 182,
    fetchWidth (address l.actualEntry 182) 182,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (fl &&& 2) := word_set (validReg _ (by decide)) _
  have branch2 := one_branch e p2 (lhs := 5) (rhs := 0) (target := 862) (by decide +kernel)
    (inst186 u2 (e.controls _ p2.frame).2.2)
    .ne 676 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg (show ¬(fl &&& 2 ≠ 0) from fun h => h pending)] at branch2
  obtain ⟨mv2,p3⟩ := branch2
  let u3 := skipStep l.actualEntry 186 u2
  change At (a := a) l u3 190 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 186,
    fetchWidth (address l.actualEntry 186) 186,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have gate : Path engine .linuxRV a.b (guardLog a.b) u0 u3 :=
    r0.append (r1.append r2)
  refine ⟨u3,gate,rfl,p3,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    assumption

end Quic.StreamTell.RISCV64
