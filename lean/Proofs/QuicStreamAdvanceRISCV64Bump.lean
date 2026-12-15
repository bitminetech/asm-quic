import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Select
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

def bumpTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 46 [(.write,streamAddress p k + 112,8)]]

theorem bumpTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ bumpTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [bumpTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 46 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))

theorem writeEnd (e : Loaded l a) (ctl : Control a s) (pc : Located a s 46)
    (scratch : Scratch s) (view : View (buffers a) (arena a s) m)
    (base : HasWord s 5 (streamPtr a))
    {v : Address} (word : HasWord s 13 v) :
    ∃ t, Segment a d (bumpTrace (buffers a) (streamKey a)) s t ∧
      Located a t 50 ∧ Control a t ∧ Scratch t ∧
      View (buffers a) (arena a t) ((bump (streamKey a) v).apply m) ∧
      HasWord t 5 (streamPtr a) := by
  let p := buffers a
  have fit := fieldRoom a (o := 112) (by decide)
  have safe := bumpTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 112 = p.state + BitVec.ofNat 64 (streamKey a + 112) := field _ _ 112
  have scope := (canField e (o := 112) (by decide) (by decide)).2
  have step := one_store8 (base := 5) (src := 13) e (locate e ctl pc) (by decide)
    (by decide) (by decide) _ _ (streamPtr a + 112) base word 112 (by rfl) (by rfl)
    scope scope.2.1
  have obs : observe (address l.actualEntry 46) 46 s =
      event p 46 [(.write,streamPtr a + 112,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from buffer_entry e]
    have b : s.regs.get? .x5 = some (streamPtr a) := base
    simp only [observe,reg,b,Option.getD_some]
  obtain ⟨run,atEnd⟩ := step
  rw [obs] at run
  have bound : (streamPtr a + 112).toNat + 8 ≤ 2^64 := by
    rw [loc]; exact (stateFit e.geometry fit).2.2
  have mem := storeBytes (s := s) e bound scope 46 v rfl
  have changed : MemoryFrame p.stateRegion.Contains (bytes a s) (written (bytes a s) (streamPtr a + 112) v) := by
    rw [loc];exact MemoryFrame.store _ _ _ (stateFit e.geometry fit).1
  refine ⟨_,Segment.straight (rawPath e run) safe,locateAt e atEnd,
    ⟨atEnd.frame,store_keeps ctl.sp (by decide) (by decide),?_,?_⟩,scratch.storeStep,?_,
    store_keeps base (by decide) (by decide)⟩
  · rw [mem]; exact ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  · rw [mem]; exact ctl.saved.stateWrite e.geometry changed
  · unfold arena
    rw [mem,loc]
    have eq := arenaStore e.geometry (bytes a s) fit v.isLt
    rw [BitVec.ofNat_toNat] at eq
    rw [show stateBytes (written (bytes a s) (p.state + BitVec.ofNat 64 (streamKey a + 112)) v) p = _ from eq]
    exact view.write _

end Quic.StreamAdvance.RISCV64
