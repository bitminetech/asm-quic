import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64CheckEnd

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

theorem Active.tagNext {base value : Address} {off i j n : Nat} (h : Active l a s i n)
    (next : At (a := a) l (regStep base off s 22 value) j) :
    Active l a (regStep base off s 22 value) j n :=
  ⟨next,h.sp.regKeep (by decide),
   h.arena.regKeep (by decide),
   h.packet.regKeep (by decide),
   h.stream.regKeep (by decide),
   h.connection.regKeep (by decide),
   h.cursor.regKeep (by decide),
   h.limit.regKeep (by decide),
   h.slot.regKeep (by decide),
   h.report.regKeep (by decide),
   h.space.regKeep (by decide),
   h.start.regKeep (by decide)⟩

def selectRetryLog (b : Buffers) : List Event :=
  [⟨address b.entry 750,fetchWidth (address b.entry 750) 750,[]⟩,
   ⟨address b.entry 752,fetchWidth (address b.entry 752) 752,[]⟩,
   ⟨address b.entry 754,fetchWidth (address b.entry 754) 754,[]⟩,
   ⟨address b.entry 756,fetchWidth (address b.entry 756) 756,[]⟩,
   ⟨address b.entry 758,fetchWidth (address b.entry 758) 758,[]⟩]

theorem selectRetryScope (e : Loaded l a) : Scoped .linuxRV a.b (selectRetryLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 750)
    (by change 750 + _ ≤ 1040;have := (fw 750).2;omega) (fw 750).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 752)
    (by change 752 + _ ≤ 1040;have := (fw 752).2;omega) (fw 752).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 754)
    (by change 754 + _ ≤ 1040;have := (fw 754).2;omega) (fw 754).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 756)
    (by change 756 + _ ≤ 1040;have := (fw 756).2;omega) (fw 756).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 758)
    (by change 758 + _ ≤ 1040;have := (fw 758).2;omega) (fw 758).1 noAccess) ?_
  exact .empty


theorem selectRetry (e : Loaded l a) (src : DataAt l a s 750 q)
    (last : HasWord s 7 (BitVec.ofNat 64 a.b.q.queue.written)) :
    ∃ t m, Path engine .linuxRV a.b (selectRetryLog a.b) s t ∧
      Selected l a m q (retryFin a.b) .finish t ∧
      DataView .linuxRV a.b (bytes a a.initial) m q := by
  obtain ⟨h,m,bank,data⟩ := src
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 7) (dst := 10) (by decide +kernel)
    (inst750 s (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl last rfl
  rw [show (0 : Address) + BitVec.ofNat 64 a.b.q.queue.written = BitVec.ofNat 64 a.b.q.queue.written by simp] at r0 p1
  let u1 := regStep l.actualEntry 750 s 10 (BitVec.ofNat 64 a.b.q.queue.written)
  change At (a := a) l u1 752 at p1
  have h1 := h.regNext p1 (by decide)
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 11) (by decide +kernel)
    (inst752 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u2 := regStep l.actualEntry 752 u1 11 1
  change At (a := a) l u2 754 at p2
  have h2 := h1.regNext p2 (by decide)
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 0) (dst := 12) (by decide +kernel)
    (inst754 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u3 := regStep l.actualEntry 754 u2 12 0
  change At (a := a) l u3 756 at p3
  have h3 := h2.regNext p3 (by decide)
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 0) (dst := 22) (by decide +kernel)
    (inst756 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u4 := regStep l.actualEntry 756 u3 22 1
  change At (a := a) l u4 758 at p4
  have h4 := h3.tagNext p4
  obtain ⟨r4,p5⟩ := one_jal e p4 (dest := 878) (by decide +kernel)
    (inst758 u4 (e.controls _ p4.frame).2.1) 120 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 758 u4 (address l.actualEntry 878)
  have path : Path engine .linuxRV a.b (selectRetryLog a.b) s t := by
    rw [selectRetryLog,e.located.entry]
    exact r0.path.append (r1.path.append (r2.path.append (r3.path.append r4.path)))
  refine ⟨t,m,path,⟨h4.jumpNext p5,bank,?_,?_,?_,?_⟩,data⟩
  · apply jump_keeps _ (by decide) (by decide)
    iterate 3 apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  · apply jump_keeps _ (by decide) (by decide)
    iterate 2 apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  · apply jump_keeps _ (by decide) (by decide)
    iterate 1 apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  · apply jump_keeps _ (by decide) (by decide)
    exact word_set (validReg _ (by decide)) _

end Quic.StreamOut.RISCV64
