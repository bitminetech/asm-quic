import Proofs.QuicFramesOutRISCV64CommitSites
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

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


open Quic.StreamFree.Registered (written)
variable {t : RAMMachine}

def commitCursorLog (b : Buffers) : List Event :=
  [⟨address b.entry 750,fetchWidth (address b.entry 750) 750,[]⟩]

theorem commitCursorScope (e : Loaded l a) : Scoped .linuxRV a.b (commitCursorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 750)
    (by change 750 + _ ≤ 1012;have := (fw 750).2;omega) (fw 750).1 noAccess) ?_
  exact .empty

theorem commitCursor (e : Loaded l a) (before : PayloadDone l a s q) :
    ∃ t, Path engine .linuxRV a.b (commitCursorLog a.b) s t ∧
      Active l a t 752 (payloadEnd a.b q) ∧ (bytes a t) = (bytes a s) := by
  have h := before.active
  have p := h.atSite
  obtain ⟨mv,p1⟩ := one_add e p (lhs := 0) (rhs := 10) (dst := 19) (by decide +kernel)
    (inst750 s (e.controls _ p.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl before.dst rfl
  rw [show (0:Address)+a.b.atByte (payloadEnd a.b q) = a.b.atByte (payloadEnd a.b q) by simp] at mv p1
  rw [commitCursorLog,e.located.entry]
  exact ⟨_,mv.path,⟨p1,h.sp.regKeep (by decide),h.arena.regKeep (by decide),h.packet.regKeep (by decide),
    h.connection.regKeep (by decide),word_set (validReg _ (by decide)) _,h.limit.regKeep (by decide),
    h.report.regKeep (by decide),h.sprec.regKeep (by decide),h.space.regKeep (by decide),
    h.start.regKeep (by decide)⟩,rfl⟩

end Quic.FramesOut.RISCV64
