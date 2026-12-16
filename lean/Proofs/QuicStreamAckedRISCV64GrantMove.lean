import Proofs.QuicStreamAckedRISCV64LoadedImages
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

theorem Moving.frame (h : Moving a b s r)
    (i : StreamAdvance.Registered.Input (bytes a s) (moveArgs a eng b s))
    (f : StreamAdvance.RISCV64.CallFrame (mover a eng b s i) t) : CallFrame a t :=
  ((h.fixed.regWrite 1 (by decide) (reg t .x1)).regWrite 2 (by decide) (reg t .x2)).trans f

theorem Moving.readable (h : Moving a b s r) (e : Loaded l a)
    (i : StreamAdvance.Registered.Input (bytes a s) (moveArgs a eng b s))
    {v : Address} {n : Nat}
    (ok : StreamAdvance.RISCV64.canRead (StreamAdvance.RISCV64.buffers (mover a eng b s i)) v n) :
    canRead (buffers a) v n := by
  change StreamAdvance.RISCV64.canRead (moveArgs a eng b s) v n at ok
  rw [h.layout e] at ok
  refine ⟨ok.1,ok.2.1,?_⟩
  rcases ok.2.2 with state|off|stk
  · exact Or.inl state
  · exact Or.inr (Or.inr (e.geometry.stack_read (e.geometry.move_offset (b := b) off)))
  · exact Or.inr (Or.inr (e.geometry.stack_read (e.geometry.move_read (b := b) stk)))

theorem Moving.writable (h : Moving a b s r) (e : Loaded l a)
    (i : StreamAdvance.Registered.Input (bytes a s) (moveArgs a eng b s))
    {v : Address} {n : Nat}
    (ok : StreamAdvance.RISCV64.canWrite (StreamAdvance.RISCV64.buffers (mover a eng b s i)) v n) :
    canWrite (buffers a) v n := by
  change StreamAdvance.RISCV64.canWrite (moveArgs a eng b s) v n at ok
  rw [h.layout e] at ok
  refine ⟨Or.inr ok.1,ok.2.1,?_⟩
  rcases ok.2.2 with state|stk
  · exact Or.inl state
  · exact Or.inr (e.geometry.move_write (b := b) stk)

theorem Moving.list (h : Moving a b s r) (e : Loaded l a)
    {i : StreamAdvance.Registered.Input (bytes a s) (moveArgs a eng b s)}
    (ci : ChildInput a.input i) :
    StreamAdvance.RISCV64.listAddress (mover a eng b s i) = listPtr a := by
  change (moveArgs a eng b s).state + BitVec.ofNat 64 (StreamAdvance.ranges
    (StreamAdvance.Registered.offsetWord (bytes a s) (moveArgs a eng b s))) = _
  rw [ci.offset,h.layout e]
  change (buffers a).state + BitVec.ofNat 64 ((input a).stream + 200) =
    (buffers a).state + BitVec.ofNat 64 (input a).stream + 200
  rw [BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem Moving.services (h : Moving a b s r) (e : Loaded l a)
    (ins : InsertEnv a d) (env : MoveEnv a eng)
    {i : StreamAdvance.Registered.Input (bytes a s) (moveArgs a eng b s)}
    (ci : ChildInput a.input i) :
    StreamAdvance.RISCV64.Services (mover a eng b s i) eng.remove := by
  have list := h.list e ci
  refine ⟨eng.removal b,?_,?_,?_,?_,h.removeCode e env,?_,?_,?_,?_,?_⟩
  · intro j mem
    apply h.scratch
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · exact (h.fixed.1 .misa (by simp [volatileReg])).symm.trans env.misa
  · exact (h.fixed.1 .senvcfg (by simp [volatileReg])).symm.trans env.supervisor
  · exact (h.fixed.1 .menvcfg (by simp [volatileReg])).symm.trans env.machine
  · intro v hit
    change ((moveArgs a eng b s).removal .linuxRV).Contains v at hit
    rw [h.layout e] at hit
    exact env.protectedText b v (Or.inr (Or.inr hit))
  · exact fun t f => env.removeFetch t (h.frame i f)
  · rw [list];exact ins.listValid
  · rw [list];exact ins.listLinear
  · rw [list];exact fun t f => ins.listCount t (h.frame i f)

end Quic.StreamAcked.RISCV64
