import Proofs.QuicStreamAckedRISCV64MoveProof
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

def SavedAux (s : RAMMachine) :=
  ∀ r ∈ [.x8,.x9,.x19,.x20,.x18,.x21,.x22,.x23,.x24], (s.regs.get? r).isSome

theorem Moving.aux (h : Moving a b s r) : SavedAux s := by
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show s.regs.get? .x8 = some (streamPtr a) from h.ptr];rfl
  · rw [show s.regs.get? .x9 = some (buffers a).state from h.state];rfl
  · rw [show s.regs.get? .x19 = some r.start from h.start];rfl
  · rw [show s.regs.get? .x20 = some r.stop from h.stop];rfl
  all_goals apply h.scratch; simp

theorem SavedAux.frame (h : SavedAux s) {F : Nat → Prop} (f : ResidentFrame F s t) : SavedAux t := by
  intro r hr
  rw [← f.1 r]
  · exact h r hr
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ScratchRegister]

def Aux (s : RAMMachine) :=
  ∀ r ∈ [.x8,.x9,.x19,.x20,.x18,.x21,.x22,.x23,.x24,.x12,.x13,.x14,.x15,.x16,.x17],
    (s.regs.get? r).isSome

theorem Aux.combine (h : SavedAux s) (v : StreamAdvance.RISCV64.Scratch s) : Aux s := by
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact h _ (by decide) | exact v _ (by decide)

theorem Aux.temps (h : Aux s) : StreamAdvance.RISCV64.Scratch s := by
  intro q member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h _ (by decide)

structure Moved (a : Invocation) (b : Bool) (s : RAMMachine) (r : Interval) : Prop
    extends Working a s r where
  pc : Located a s (resumeOffset (moveSite b))
  aux : Aux s

theorem Moving.back (h : Moving a b s r) (e : Loaded l a) {es : List Event}
    {i : StreamAdvance.Registered.Input (bytes a s) (moveArgs a eng b s)}
    (done : StreamAdvance.RISCV64.Completed (d.load (moveSite b)) (mover a eng b s i) es t)
    (w : MemoryFrame (borrowed .linuxRV (buffers a)) (bytes a s) (bytes a t)) :
    Moved a b t r := by
  have link := continuation_eq (bound_calls e d) (moveSite b)
  have saved := h.saved.borrow e.geometry w
  have writes := h.writes.trans (w.weaken (borrowed_in _ _))
  have f : ResidentFrame a.footprint s t := done.abi.2
  have same (i : Nat) (v : Address) (keep : ¬ ScratchRegister (xreg i)) (old : HasWord s i v) :
      HasWord t i v := by
    unfold HasWord
    rw [← f.1 _ keep]
    exact old
  exact ⟨⟨⟨same 2 _ (by simp [xreg,ScratchRegister]) h.sp,CallFrame.trans h.fixed f,saved,writes⟩,
    same 9 _ (by simp [xreg,ScratchRegister]) h.state,
    same 8 _ (by simp [xreg,ScratchRegister]) h.ptr,
    same 19 _ (by simp [xreg,ScratchRegister]) h.start,
    same 20 _ (by simp [xreg,ScratchRegister]) h.stop⟩,
    done.abi.1.trans (congrArg some link),Aux.combine (h.aux.frame f) done.scratch⟩

end Quic.StreamAcked.RISCV64
