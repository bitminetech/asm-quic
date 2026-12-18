import Proofs.QuicSegmentAddRISCV64Launch
import Proofs.QuicSegmentAddAfter


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


variable {m : Bytes} {g : Gap}

def allocatedArena (m : Bytes) (g : Gap) := (HeapAlloc.result m g.requested).after m

structure Resumed (a : Invocation) (s : RAMMachine) (off : Nat) (m : Bytes) (g : Gap) : Prop where
  iter : Iteration a s off (allocatedArena m g) g.start g.link
  locals : Locals a s g

theorem Allocated.bank (e : Loaded load a) (k : InCall a s m g) (h : Allocated m g a s t) :
    Bank a (bytes a t) := by
  have mem : AfterAllocation .linuxRV a.b (bytes a s) (bytes a t) := h.memory
  intro j hj
  have cell := save_cell e j hj
  have pos := e.geometry.output.2.1
  have sz : Geometry.outputAt .linuxRV = 120 := by rfl
  have len : Registered.frame .linuxRV = 128 := by rfl
  change j < 13 at hj
  have addr := (e.geometry.slot (n := 8) (d := 0+8*j) (save_position a j)
    (by rw [len];omega) (by decide) (by omega)).2.1
  unfold buffers at addr cell
  exact (mem.stack e.geometry cell.read (by omega)).trans (k.bank j hj)

theorem Allocated.frameResult (e : Loaded load a) (k : InCall a s m g) (h : Allocated m g a s t) :
    Framed a t := by
  have mem : AfterAllocation .linuxRV a.b (bytes a s) (bytes a t) := h.memory
  exact ⟨k.ready.frame.1.trans h.frame,fun v away =>
    (mem.outside e.geometry away).trans (k.ready.frame.2 v away)⟩

theorem Allocated.resume (e : Loaded load a) (k : InCall a s m g) (h : Allocated m g a s t) :
    Resumed a t 136 m g ∧
    wordAt (bytes a t) (a.b.output .linuxRV) = BitVec.ofNat 64 (g.freshNode m) := by
  have post := k.stage.allocated e.geometry
  rw [← h.memory] at post
  have frame := h.frameResult e k
  have bank := h.bank e k
  have pc : t.regs.get? .PC = some (address (buffers a).entry 136) := by
    obtain ⟨d,_,_,_,_,_,pc⟩ := h.witness
    have ret := return_sites e.link e.located e.incoming.1
    rw [← ret] at pc
    exact pc
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,post.2⟩,?_⟩,post.1⟩
  · refine ⟨pc,frame,?_,bank,?_⟩
    · change t.regs.get? .x2 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact k.ready.sp
    · change t.regs.get? .x9 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact k.out
  · change t.regs.get? .x25 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.state
  · change t.regs.get? .x21 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.limit
  · change t.regs.get? .x19 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.position
  · change t.regs.get? .x20 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.source
  · change t.regs.get? .x22 = _
    rw [← h.frame.regs _ (by simp [ScratchRegister])]
    exact k.link
  · constructor
    · change t.regs.get? .x23 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact k.locals.successor
    · change t.regs.get? .x24 = _
      rw [← h.frame.regs _ (by simp [ScratchRegister])]
      exact k.locals.stop

end Quic.SegmentAdd.RISCV64
