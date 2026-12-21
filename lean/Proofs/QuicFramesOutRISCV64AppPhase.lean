import Proofs.QuicFramesOutRISCV64AppBack
import Proofs.QuicFramesOutRISCV64PingSites
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutWord

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}

def applicationPhaseLog (b : Buffers) : List Event :=
  [⟨address b.entry 800,fetchWidth (address b.entry 800) 800,[(.read,b.connection+8,8)]⟩,
   ⟨address b.entry 804,fetchWidth (address b.entry 804) 804,[]⟩,
   ⟨address b.entry 806,fetchWidth (address b.entry 806) 806,[]⟩]

theorem applicationPhaseScope (e : Loaded l a) : Scoped .linuxRV a.b (applicationPhaseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 800)
    (by change 800 + _ ≤ 1012;have := (fw 800).2;omega) (fw 800).1 (singleAccess
      (x := (.read,a.b.connection+8,8)) (show reads .linuxRV a.b (a.b.connection+8) 8 from
        .inl (g.connectionRead (i := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 804)
    (by change 804 + _ ≤ 1012;have := (fw 804).2;omega) (fw 804).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 806)
    (by change 806 + _ ≤ 1012;have := (fw 806).2;omega) (fw 806).1 noAccess) ?_
  exact .empty

theorem applicationPhase (e : Loaded l a) (h : Active l a s 800 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (dv : DataView .linuxRV a.b (bytes a a.initial) m q) :
    ∃ t, Path engine .linuxRV a.b (applicationPhaseLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.phase ≠ 2 then 854 else 810) n := by
  have g := e.geometry
  have hit := g.connectionRead (i := 8) (by decide)
  have valid : (a.b.connection+8).toNat+8 ≤ 2^64 := subvalid g.state hit
  have access : canRead a.b (a.b.connection+8) 8 :=
    ⟨by decide,g.connAligned (i := 8) (by decide) (by decide),.inl hit⟩
  have loc : reg s .x9 = a.b.connection := by
    have ptr := h.connection
    change s.regs.get? .x9 = some a.b.connection at ptr
    simp [reg,ptr]
  have data : mappedBytes (mapping a s) (a.b.connection+8) 8 = a.b.phase.toBitVec :=
    (dv.appField g bank (i := 8) (by decide)
      (by intro y;have := g.space;cases y <;> simp only [Field.index] <;> omega)
      (word := fun v => mappedBytes (mapping a a.initial) v 8) (fun _ ok => mappedWord ok rfl) (fun _ ok => mappedWord ok rfl)).trans e.fields.phase
  obtain ⟨read,p1⟩ := one_load8 e h.atSite (src := 9) (dst := 5) (by decide +kernel)
    (inst800 s (e.controls _ h.atSite.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.connection 8 rfl (a.b.connection+8) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read p1
  let u := regStep l.actualEntry 800 s 5 (a.b.phase.toBitVec)
  change At (a := a) l u 804 at p1
  have hu : Active l a u 804 n := h.regNext p1 (by decide)
  have value : HasWord u 5 (a.b.phase.toBitVec) := word_set (validReg _ (by decide)) _
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 800,fetchWidth (address l.actualEntry 800) 800,
    [(.read,reg s .x9+8,8)]⟩] s u at first
  rw [loc] at first
  obtain ⟨lit,p2⟩ := one_addi e p1 (src := 0) (dst := 6) (by decide +kernel)
    (inst804 u (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let v := regStep l.actualEntry 804 u 6 2
  change At (a := a) l v 806 at p2
  have hv : Active l a v 806 n := hu.regNext p2 (by decide)
  have testVal : HasWord v 6 2 := word_set (validReg _ (by decide)) _
  have prior : HasWord v 5 a.b.phase.toBitVec := value.regKeep (by decide)
  have branch := one_branch e p2 (lhs := 5) (rhs := 6) (target := 854) (by decide +kernel)
    (inst806 v (e.controls _ p2.frame).2.2) .ne 48 _ 2 (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) prior testVal rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have eq : a.b.phase.toBitVec = 2 ↔ a.b.phase = 2 := by
    change a.b.phase.toBitVec = (2 : UInt64).toBitVec ↔ _
    exact ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,eq] at branch
  rw [applicationPhaseLog,e.located.entry]
  by_cases take : a.b.phase ≠ 2
  · simp [take] at branch ⊢
    exact ⟨_,first.append (lit.path.append branch.1.path),rfl,hv.jumpNext branch.2⟩
  · simp [take] at branch ⊢
    exact ⟨_,first.append (lit.path.append branch.1.path),rfl,hv.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
