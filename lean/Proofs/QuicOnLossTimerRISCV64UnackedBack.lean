import Proofs.QuicOnLossTimerRISCV64UnackedEvidence
import Proofs.QuicOnLossTimerRISCV64PostRoute
import Proofs.QuicOnLossTimerPost
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {r : SentRing}

structure UnackedSaved (a : Invocation) (q : Space) (s : RAMMachine) : Prop where
  bank : Saved a (bytes a s)
  state : HasWord s 22 (a.b.state)
  conn : HasWord s 9 (a.b.connection)

  index : HasWord s 20 (q.id)
  saved : HasWord s 21 (spaceBase a.b.connection q)


structure UnackedBack (a : Invocation) (q : Space) (r : SentRing) (t : RAMMachine) : Prop where
  pending : Pending a q 326 (posted a.b (original a) q) t
  result : wordAt (bytes a t) (a.b.pnInput .linuxRV) = (probeFields a.b (original a) q r).sent.toBitVec

theorem UnackedEvidence.back (ev : UnackedEvidence a q r s t) (e : Loaded load a)
    (h : UnackedStart a q s) (c : UnackedSaved a q s) : UnackedBack a q r t := by
  have g := e.geometry
  let w := (probeFields a.b (original a) q r).sent.toBitVec

  have wr : canWrite a.b (a.b.pnInput .linuxRV) 8 :=
    ⟨by decide,g.pnInput.aligned,.inr g.pnInput.write⟩
  have patching := patch_frame e s _ 8 w wr
  have fixed := h.framed.1
  have f' : CallFrame a t := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      exact (fixed.regs i hi).trans (ev.keep i fun hit => hi (.inl (.inl hit)))
    · intro i hi
      rw [ev.mem]
      exact (fixed.ram i hi).trans (patching.2 i hi)
    · intro i hi
      rw [ev.mem]
      exact patching.retains i (fixed.retains i hi)
    · apply fixed.present.transport
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> exact ev.keep _ (by simp [ScratchRegister])
  have eq : bytes a t = written (bytes a s) (a.b.pnInput .linuxRV) w :=
    (bytes_mem_congr (a := a) ev.mem).trans
      (store_bytes (s := s) e g.pnInput.fit wr w)
  have f := h.framed.word f' wr eq
  have bank := c.bank.store e (localInput e) w
  have view := h.view.stack g g.pnInput.read w
  rw [← eq] at bank view
  refine ⟨⟨⟨⟨⟨?_,f.1⟩,?_,bank,f⟩,view,?_,?_⟩,?_,?_⟩,?_⟩
  · rw [e.caller,← e.entry];exact ev.pc
  · exact (ev.keep .x2 (by simp [ScratchRegister])).symm.trans h.sp
  · exact (ev.keep .x22 (by simp [ScratchRegister])).symm.trans c.state
  · exact (ev.keep .x9 (by simp [ScratchRegister])).symm.trans c.conn
  · exact (ev.keep .x20 (by simp [ScratchRegister])).symm.trans c.index
  · exact (ev.keep .x21 (by simp [ScratchRegister])).symm.trans c.saved
  · rw [eq];exact wordWritten _ _ _

end Quic.OnLossTimer.RISCV64
