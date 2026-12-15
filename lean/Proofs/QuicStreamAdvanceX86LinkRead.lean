import Proofs.QuicStreamAdvanceChunkNext
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Mark
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

def linkTrace (p : Buffers) (off : Nat) : List Event :=
  [⟨addr p.entry 136,4,[(.read,chunkPtr p off,8)]⟩]

theorem linkTraceSafe (g : Geometry os.profile p) {off : Nat} (fit : off + 8 ≤ p.extent) :
    ∀ ev ∈ linkTrace p off, localEvent os.profile p ev := by
  intro ev mem
  simp only [linkTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 136 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (inside_offset g.stateValid fit (by decide))

theorem readLink (e : Loaded l a) (ctl : Control a s) (pc : Located a s 136)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off)

    (fit : off + 8 ≤ (buffers a).extent) {v : Nat} (link : readLE m off 8 = v) :
    ∃ t, Segment a d (linkTrace (buffers a) off) s t ∧ Located a t 140 ∧ Control a t ∧
      bytes t.mem = bytes s.mem ∧ Held a t off ∧
      t.regs.rax = BitVec.ofNat 64 v := by
  let p := buffers a
  have safe := linkTraceSafe e.geometry fit
  have next := (view.le fit).trans link
  let t := scalar p.entry s 136
  have ptr : s.regs.rdi + s.regs.rdx = chunkPtr p off := by rw [held.state,held.offset];rfl
  have path : Steps p.entry p.heapEntry (linkTrace p off) s t := by
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide) (.stop t)
    simpa only [observe,linkTrace,ptr] using exec
  refine ⟨t,Segment.straight path safe,rfl,?_,rfl,
    ⟨held.base,held.offset,held.state⟩,?_⟩
  · refine ctl.keep rfl rfl ?_ rfl rfl
    intro j h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · change s.mem.readSize .q (s.regs.rdi + s.regs.rdx) = _
    rw [ptr]
    have eq := (read_arena s.mem e.geometry.stateValid fit).trans next
    exact BitVec.eq_of_toNat_eq (eq.trans (by rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show v < 2^64 from link ▸ StreamDrop.readLE_bound _ _ _)]))

end Quic.StreamAdvance.X86_64
