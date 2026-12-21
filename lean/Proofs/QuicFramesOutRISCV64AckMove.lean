import Proofs.QuicFramesOutRISCV64ClearAck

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

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def ackMoveLog (b : Buffers) : List Event :=
  [⟨address b.entry 176,fetchWidth (address b.entry 176) 176,[]⟩,
   ⟨address b.entry 180,fetchWidth (address b.entry 180) 180,[]⟩]

theorem ackMoveScope (e : Loaded l a) : Scoped .linuxRV a.b (ackMoveLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 176)
    (by change 176 + _ ≤ 1012;have := (fw 176).2;omega) (fw 176).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 180)
    (by change 180 + _ ≤ 1012;have := (fw 180).2;omega) (fw 180).1 noAccess) ?_
  exact .empty

theorem ackMove (e : Loaded l a) (h : Active l a s 176 0)
    (value : HasWord s 5 (ackValue a.b)) (nonzero : ackValue a.b ≠ 0) :
    ∃ t, Path engine .linuxRV a.b (ackMoveLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t 182 (ackPayload a.b).length := by
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 20) (dst := 19) (by decide +kernel)
    (inst176 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.limit 2912 rfl
  rw [show a.b.limit + sign_extend (m := 64) (2912 : BitVec 12) = a.b.output by
    rw [← ackOutput a.b,BitVec.sub_eq_add_neg];rfl] at r0 p1
  let u := regStep l.actualEntry 176 s 19 a.b.output
  change At (a := a) l u 180 at p1
  have base : HasWord u 19 a.b.output := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 19) (rhs := 5) (dst := 19) (by decide +kernel)
    (inst180 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ base
    (value.regKeep (by decide)) rfl
  rw [ackCursor nonzero] at r1 p2
  rw [ackMoveLog,e.located.entry]
  exact ⟨_,r0.path.append r1.path,rfl,p2,
    (h.sp.regKeep (by decide)).regKeep (by decide),
    (h.arena.regKeep (by decide)).regKeep (by decide),
    (h.packet.regKeep (by decide)).regKeep (by decide),
    (h.connection.regKeep (by decide)).regKeep (by decide),
    word_set (validReg _ (by decide)) _,
    (h.limit.regKeep (by decide)).regKeep (by decide),
    (h.report.regKeep (by decide)).regKeep (by decide),
    (h.sprec.regKeep (by decide)).regKeep (by decide),
    (h.space.regKeep (by decide)).regKeep (by decide),
    (h.start.regKeep (by decide)).regKeep (by decide)⟩

end Quic.FramesOut.RISCV64
