import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Covered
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

def writeFlagsTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 160 [(.write,streamAddress p k + 48,8)]]

theorem writeFlagsTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ writeFlagsTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [writeFlagsTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 160 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 48 8 (by decide) (by decide))

theorem writeFlags (e : Loaded l a) (ctl : Control a s) (pc : Located a s 160)
    (view : View (buffers a) (arena a s) m)
    (base : HasWord s 5 (streamPtr a))
    {v : Address} (word : HasWord s 6 v) :
    ∃ t, Segment a d (writeFlagsTrace (buffers a) (streamKey a)) s t ∧
      Located a t 164 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 48) 8 v.toNat).apply m) ∧
      HasWord t 5 (streamPtr a) := by
  let p := buffers a
  have fit := fieldRoom a (o := 48) (by decide)
  have safe := writeFlagsTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 48 = p.state + BitVec.ofNat 64 (streamKey a + 48) := field _ _ 48
  have scope := (canField e (o := 48) (by decide) (by decide)).2
  have step := one_store8 (base := 5) (src := 6) e (locate e ctl pc) (by decide)
    (by decide) (by decide) _ _ (streamPtr a + 48) base word 48 (by rfl) (by rfl)
    scope scope.2.1
  have obs : observe (address l.actualEntry 160) 160 s =
      event p 160 [(.write,streamPtr a + 48,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    have b : s.regs.get? .x5 = some (streamPtr a) := base
    simp only [observe,reg,b,Option.getD_some]
  obtain ⟨run,atEnd⟩ := step
  rw [obs] at run
  have bound : (streamPtr a + 48).toNat + 8 ≤ 2^64 := by
    rw [loc]; exact (stateFit e.geometry fit).2.2
  have mem := storeBytes (s := s) e bound scope 160 v rfl
  have changed : MemoryFrame p.stateRegion.Contains (bytes a s) (written (bytes a s) (streamPtr a + 48) v) := by
    rw [loc];exact MemoryFrame.store _ _ _ (stateFit e.geometry fit).1
  refine ⟨_,Segment.straight (rawPath e run) safe,locateAt e atEnd,
    ⟨atEnd.frame,store_keeps ctl.sp (by decide) (by decide),?_,?_⟩,?_,
    store_keeps base (by decide) (by decide)⟩
  · rw [mem]; exact ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  · rw [mem]; exact ctl.saved.stateWrite e.geometry changed
  · unfold arena
    rw [mem,loc]
    have eq := arenaStore e.geometry (bytes a s) fit v.isLt
    rw [BitVec.ofNat_toNat] at eq
    rw [show stateBytes (written (bytes a s) (p.state + BitVec.ofNat 64 (streamKey a + 48)) v) p = _ from eq]
    exact view.write _

end Quic.StreamAdvance.RISCV64
