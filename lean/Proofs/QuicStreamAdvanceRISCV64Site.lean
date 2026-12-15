import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Erase
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}


abbrev arena (a : Invocation) (s : RAMMachine) := stateBytes (bytes a s) (buffers a)
def Located (a : Invocation) (s : RAMMachine) (i : Nat) :=
  s.regs.get? .PC = some (address (buffers a).entry i)

theorem siteBound (g : Geometry .linuxRV p) (i : Nat) {ops : List (Access × Address × Nat)}
    (bound : i + 4 ≤ 174)
    (ok : ∀ op ∈ ops, DataAllowed .linuxRV p op) :
    localEvent .linuxRV p (event p i ops) := by
  have hw := width_bound (address p.entry i) i
  exact localBound g (i := i) (by change i + fetchWidth (address p.entry i) i ≤ 174; omega) hw.1 ok

theorem stackRoom (g : Geometry .linuxRV p)
    (off w : Nat) (fit : off + w ≤ 48) (pos : 0 < w) :
    inside (p.stackWrite .linuxRV) (frame p + BitVec.ofNat 64 off) w := by
  have valid : (p.stackWrite .linuxRV).Valid := by
    have r := g.stackValid
    exact r
  exact inside_offset valid fit pos

theorem prologueSafe (g : Geometry .linuxRV p) :
    ∀ ev ∈ startTrace p, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [startTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 0 (by decide)
    simp
  · apply siteBound g 2 (by decide)
    simp only [List.forall_mem_singleton]
    apply Or.inr
    have fit := stackRoom g 40 8 (by decide) (by decide)
    exact fit
  · apply siteBound g 4 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)
  · apply siteBound g 8 (by decide)
    simp
  · apply siteBound g 10 (by decide)
    simp only [List.forall_mem_singleton]
    apply Or.inr
    have fit := stackRoom g 0 8 (by decide) (by decide)
    exact fit
  · apply siteBound g 12 (by decide)
    simp only [List.forall_mem_singleton]
    apply Or.inr
    have fit := stackRoom g 8 8 (by decide) (by decide)
    exact fit

theorem beginCall (e : Loaded l a) (srv : Services a d) :
    ∃ t, Segment a d (startTrace (buffers a)) a.initial t ∧
      Located a t 14 ∧ Control a t ∧ Scratch t ∧ View (buffers a) (arena a t) (arena a a.initial) := by
  obtain ⟨t,path,atPC,ctl,regs,view⟩ := prologue e srv.registers
  have base := buffer_entry e
  have pc := atPC.pc
  rw [← base] at path pc
  exact ⟨t,Segment.straight path (prologueSafe e.geometry),pc,ctl,regs,view⟩

end Quic.StreamAdvance.RISCV64
