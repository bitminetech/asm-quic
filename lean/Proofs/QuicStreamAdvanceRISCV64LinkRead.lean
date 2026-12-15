import Proofs.QuicStreamAdvanceChunkNext
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Mark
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

def linkTrace (p : Buffers) (off : Nat) : List Event :=
  [event p 106 [(.read,chunkPtr p off,8)]]

theorem linkTraceSafe (g : Geometry .linuxRV p) {off : Nat} (fit : off + 8 ≤ p.extent) :
    ∀ ev ∈ linkTrace p off, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [linkTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 106 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (inside_offset g.stateValid fit (by decide))

theorem readLink (e : Loaded l a) (ctl : Control a s) (pc : Located a s 106)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off)
    (ptr : HasWord s 7 (chunkPtr (buffers a) off)) (align : off % 8 = 0)
    (fit : off + 8 ≤ (buffers a).extent) {v : Nat} (link : readLE m off 8 = v) :
    ∃ t, Segment a d (linkTrace (buffers a) off) s t ∧ Located a t 110 ∧ Control a t ∧
      bytes a t = bytes a s ∧ Held a t off ∧
      HasWord t 7 (BitVec.ofNat 64 v) := by
  let p := buffers a
  have safe := linkTraceSafe e.geometry fit
  have next := (view.le fit).trans link
  have step := one_load8 (src := 7) (dst := 7) e (locate e ctl pc) (by decide)
    (by decide) (by decide) _ ptr 0 (by rfl) (chunkPtr p off) (BitVec.add_zero _)
    (stateScope e.geometry fit align).1
  have obs : observe (address l.actualEntry 106) 106 s = event p 106 [(.read,chunkPtr p off,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have b : s.regs.get? .x7 = some (chunkPtr p off) := ptr
    simp only [observe,reg,b,Option.getD_some]
  have word : mappedBytes (mapping a s) (chunkPtr p off) 8 = BitVec.ofNat 64 v := by
    rw [mappedWord (show (chunkPtr p off).toNat+8 ≤ 2^64 from (stateFit e.geometry fit).2.2)
      (rfl : bytes a s = bytes a s)]
    exact (stateWord e.geometry _ fit).trans (congrArg (BitVec.ofNat 64) next)
  obtain ⟨run,endAt⟩ := step
  rw [obs,word] at run
  rw [word] at endAt
  let t := regStep l.actualEntry 106 s 7 (BitVec.ofNat 64 v)
  have same : bytes a t = bytes a s := bytes_mem_congr (s := t) (t := s) rfl
  exact ⟨t,Segment.straight (rawPath e run) safe,locateAt e endAt,ctl.same endAt.frame
    (regStep_keeps ctl.sp (by decide) (by decide) (by decide)) same,same,
    ⟨regStep_keeps held.base (by decide) (by decide) (by decide),
      regStep_keeps held.offset (by decide) (by decide) (by decide),
      regStep_keeps held.state (by decide) (by decide) (by decide)⟩,word_set (by decide) _⟩

end Quic.StreamAdvance.RISCV64
