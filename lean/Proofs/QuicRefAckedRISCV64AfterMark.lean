import Proofs.QuicRefAckedRISCV64MarkEvidence
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




theorem Spills.stateWrite {m t : Bytes} (h : Spills p s m) (g : Geometry .linuxRV p)
    (w : MemoryFrame p.ram.Contains m t) : Spills p s t := by
  exact ⟨(w.stack g (d := 0) (by decide)).trans h.saved1,
    (w.stack g (d := 8) (by decide)).trans h.saved8,
    (w.stack g (d := 16) (by decide)).trans h.saved9,
    (w.stack g (d := 24) (by decide)).trans h.saved18,
    (w.stack g (d := 32) (by decide)).trans h.saved19,
    (w.stack g (d := 40) (by decide)).trans h.saved20,
    (w.stack g (d := 48) (by decide)).trans h.saved21,
    (w.stack g (d := 56) (by decide)).trans h.saved22,
    (w.stack g (d := 64) (by decide)).trans h.saved23,
    (w.stack g (d := 72) (by decide)).trans h.saved24⟩

theorem MarkEvidence.fixed (ev : MarkEvidence a s t) (e : Loaded l a) (h : MarkStart a s)
    (f : FlagSlot (buffers a) (answer a)) : CallFrame a t := by
  constructor
  · intro r outside
    refine (h.fixed.1 r outside).trans (ev.keeps r ?_ ?_ ?_ ?_).symm
    all_goals intro eq;subst r;apply outside;unfold volatileReg;decide
  · intro i hi
    rw [ev.physical]
    have scope := (h.scope f).2
    rw [h.ptr] at scope
    exact (h.fixed.2 _ hi).trans ((patch_frame e s _ 8 (newFlags a) scope).2 _ hi)
  · intro i hi
    rw [ev.physical]
    have scope := (h.scope f).2
    rw [h.ptr] at scope
    exact (patch_frame e s _ 8 (newFlags a) scope).retains i (h.fixed.retains i hi)

theorem MarkEvidence.after (ev : MarkEvidence a s t) (e : Loaded l a) (h : MarkStart a s)
    (f : FlagSlot (buffers a) (answer a)) :
    Control a t ∧ AtSite a t (resumeOffset .reset) ∧
    View (buffers a) (arena a t) (resetSlot (arena a a.initial) (answer a).toNat) := by
  have g := e.geometry
  have w : MemoryFrame (buffers a).ram.Contains (bytes a s) (bytes a t) := by
    rw [ev.mem]
    exact MemoryFrame.store _ _ _ f.area
  have wr := h.writes.trans (w.weaken fun _ => Or.inl)
  refine ⟨⟨?_,ev.fixed e h f,h.saved.stateWrite g w,wr⟩,
    ev.pc,h.effect e f ev.mem⟩
  exact (ev.keeps .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp

end Quic.RefAcked.RISCV64
