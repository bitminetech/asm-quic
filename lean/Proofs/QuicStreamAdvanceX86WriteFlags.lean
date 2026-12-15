import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Covered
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

def writeFlagsTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 190,5,[(.read,streamAddress p k + 48,8), (.write,streamAddress p k + 48,8)]⟩]

theorem writeFlagsTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ writeFlagsTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [writeFlagsTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 190 5 (by decide) (by decide)
    intro op h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> exact Or.inl (fieldFit g fit 48 8 (by decide) (by decide))

theorem writeFlags (e : Loaded l a) (ctl : Control a s) (pc : Located a s 190)
    (view : View (buffers a) (arena a s) m)
    (base : s.regs.rcx = streamPtr a)
    :
    let v := readWord m (flagsField (streamKey a)) ||| 64
    ∃ t, Segment a d (writeFlagsTrace (buffers a) (streamKey a)) s t ∧
      Located a t 195 ∧ Control a t ∧
      View (buffers a) (arena a t) ((Write.mk (streamKey a + 48) 8 v.toNat).apply m) ∧
      t.regs.rcx = streamPtr a := by
  let p := buffers a
  let v := readWord m (flagsField (streamKey a)) ||| 64
  have word : s.mem.readSize .q (streamPtr a + 48) ||| 64 = v :=
    congrArg (fun x : Address => x ||| 64) (readField e view 48 (by decide))
  have fit := fieldRoom a (o := 48) (by decide)
  have safe := writeFlagsTraceSafe e.geometry (tableFit a)
  have loc : streamPtr a + 48 = p.state + BitVec.ofNat 64 (streamKey a + 48) := field _ _ 48
  let t := scalar p.entry s 190
  have path : Steps p.entry p.heapEntry (writeFlagsTrace p (streamKey a)) s t := by
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide) (.stop t)
    simpa only [observe,writeFlagsTrace,base] using exec
  have mem : t.mem = s.mem.writeSize .q (p.state + BitVec.ofNat 64 (streamKey a + 48)) v := by
    change s.mem.writeSize .q (s.regs.rcx + 48) (s.mem.readSize .q (s.regs.rcx + 48) ||| 64) = _
    rw [base,word,loc]
  have changed : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in e.geometry.stateValid (inside_offset e.geometry.stateValid fit (by decide : 0 < 8)) hj)
  have state := ctl.memory.trans (changed.weaken (fun _ h => Or.inl h))
  refine ⟨t,Segment.straight path safe,rfl,
    ⟨ctl.sp,ctl.live,ctl.regs,ctl.ambient,state,ctl.saved.stateWrite e.geometry changed⟩,?_,base⟩
  unfold arena
  have eq := arena_store p s.mem e.geometry.stateValid fit v.toNat
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw [mem,eq]
  exact view.write _

end Quic.StreamAdvance.X86_64
