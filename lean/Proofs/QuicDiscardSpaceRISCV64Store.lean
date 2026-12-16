import Proofs.QuicDiscardSpaceRISCV64Prior
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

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
    (w.stack g (d := 72) (by decide)).trans h.saved24,
    (w.stack g (d := 80) (by decide)).trans h.saved25,
    (w.stack g (d := 88) (by decide)).trans h.saved26,
    (w.stack g (d := 96) (by decide)).trans h.saved27⟩

theorem Control.store {orig : Bytes} (h : Control a s) (e : Loaded l a)
    (prior : View (buffers a) (arena a s) orig)
    {v : Address} {d : Nat} (f : Field (buffers a) v d) (w : Address)
    (mem : bytes a t = written (bytes a s) v w)
    (sp : HasWord t 2 (frame (buffers a))) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) (StreamLost.writeWord orig d w) := by
  have writes : MemoryFrame (buffers a).ram.Contains (bytes a s) (bytes a t) := by
    rw [mem]
    exact MemoryFrame.store _ _ _ (f.area e.geometry)
  exact ⟨⟨sp,fixed,h.saved.stateWrite e.geometry writes,
    h.writes.trans (writes.weaken fun _ => Or.inl)⟩,word_effect prior e f w mem⟩

end Quic.DiscardSpace.Machine.RISCV64
