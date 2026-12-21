import Proofs.QuicFramesOutRISCV64CopyRead

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {r : Quic.FramesOut.State} {d : Nat}
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Copy.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

structure CopyState (a : Invocation) (q : LoopInput) (mode : Bool) : Prop where
  frame : CallFrame a q.state
  entry : q.entry = (a.b.child .copy)
  physical : q.physical = a.physical q.dst
  pc : q.state.regs.get? .PC = some (q.entry + if mode then 12 else 28)
  link : q.state.regs.get? .x1 = some (continuation (a.calls (copySite .linuxRV)))
  count : q.state.regs.get? .x12 = some q.remaining
  src : q.state.regs.get? .x11 = some q.src
  dst : q.state.regs.get? .x10 = some q.dst
  wide : mode = true → q.state.regs.get? .x14 = some 8 ∧
    q.src.toNat % 8 = 0 ∧ q.dst.toNat % 8 = 0
  input : inside a.b.payload q.src q.remaining.toNat ∨ q.remaining = 0
  arena : inside a.b.wire q.dst q.remaining.toNat ∨ q.remaining = 0

theorem CopyState.read (g : Geometry .linuxRV a.b) (h : CopyState a q mode) (need : needsTransfer q mode) :
    let n := if mode then 8 else 1
    canRead a.b q.src n ∧ inside a.b.payload q.src n := by
  have hit : inside a.b.payload q.src (if mode then 8 else 1) := by
    rcases h.input with span | zero
    · unfold inside at *
      cases mode <;> simp [needsTransfer] at need ⊢ <;> bv_omega
    · cases mode <;> simp [needsTransfer,zero] at need
  exact ⟨⟨by cases mode <;> simp,by cases mode <;> first | exact (h.wide rfl).2.1 | simp <;> omega,.inl (payloadInside g hit (by cases mode <;> decide))⟩, hit⟩

theorem CopyState.write (h : CopyState a q mode) (need : needsTransfer q mode) :
    canWrite a.b q.dst (if mode then 8 else 1) := by
  refine ⟨by cases mode <;> simp,by cases mode <;> first | exact (h.wide rfl).2.2 | simp <;> omega,.inr (.inr (.inl ?_))⟩
  rcases h.arena with span | zero
  · unfold inside at *
    cases mode <;> simp [needsTransfer] at need ⊢ <;> bv_omega
  · cases mode <;> simp [needsTransfer,zero] at need

theorem CopyState.enter (h : CopyState a q true) : CopyState a (enterTail q) false := by
  refine ⟨h.frame.set _,h.entry,h.physical,read_put _ _ _,?_,?_,?_,?_,by simp,h.input,h.arena⟩
  all_goals simp (disch := decide) only [enterTail,setPCs,read_put_other,h.link,h.count,h.src,h.dst]

theorem advance_inside {r : Region} (valid : r.Valid) (v n : Address)
    (span : inside r v n.toNat ∨ n = 0) (w : Address) (need : 0 < w.toNat ∧ w.toNat ≤ n.toNat) :
    inside r (v+w) (n-w).toNat ∨ n-w = 0 := by
  rcases span with hit|rfl
  · unfold inside Region.Valid at *
    rw [BitVec.toNat_sub_of_le (by exact need.2)]
    by_cases lt : w.toNat < n.toNat
    · left
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
      omega
    · right
      have eq : n = w := BitVec.eq_of_toNat_eq (by omega)
      rw [eq,BitVec.sub_self];rfl
  · simp at need;omega

end Quic.FramesOut.RISCV64
