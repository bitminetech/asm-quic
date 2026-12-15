import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Seen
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

def coveredTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 180,4,[(.read,streamAddress p k + 112,8)]⟩,
   ⟨addr p.entry 184,4,[(.read,streamAddress p k + 96,8)]⟩,
   ⟨addr p.entry 188,2,[]⟩]

theorem coveredTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ coveredTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [coveredTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 180 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))
  · apply siteBound g 184 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 96 8 (by decide) (by decide))
  · apply siteBound g 188 2 (by decide) (by decide)
    simp

theorem covered (e : Loaded l a) (ctl : Control a s) (pc : Located a s 180)
    (view : View (buffers a) (arena a s) m) (base : s.regs.rcx = streamPtr a) :
    ∃ t, Segment a d (coveredTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if (frontier (streamKey a) m).toNat < readLE m (writtenField (streamKey a)) 8 then 195 else 190) ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧ t.regs.rcx = streamPtr a := by
  let p := buffers a
  let k := streamKey a
  have safe := coveredTraceSafe e.geometry (tableFit a)
  let f := frontier (streamKey a) m
  let written := readWord m (writtenField (streamKey a))
  have count : written.toNat = readLE m (writtenField (streamKey a)) 8 := wordNat _ _
  let u := scalar p.entry s 180
  let v := scalar p.entry u 184
  let t := scalar p.entry v 188
  have b : u.regs.rcx = streamPtr a := base
  have ack : u.regs.rax = f := by
    change s.mem.readSize .q (s.regs.rcx + 112) = _
    rw [base];exact readField e view 112 (by decide)
  have size : u.mem.readSize .q (u.regs.rcx+96) = written := by
    rw [b];exact readField e view 96 (by decide)
  have path : Steps p.entry p.heapEntry (coveredTrace p k) s t := by
    have img := ctl.image e
    have code := canonical_code e
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide)
      (scalarStep (s := u) (receive := fun h => ((by decide : 184 ≠ 92) h).elim) 184 (by decide) img rfl ctl.live code
          (fun h => ((by decide : 184 ≠ 163) h).elim) (fun h => ((by decide : 184 ≠ 201) h).elim)
        (scalarStep (s := v) (receive := fun h => ((by decide : 188 ≠ 92) h).elim) 188 (by decide) img rfl ctl.live code
          (fun h => ((by decide : 188 ≠ 163) h).elim) (fun h => ((by decide : 188 ≠ 201) h).elim) (.stop t)))
    simpa only [observe,coveredTrace,base,b] using exec
  have cf : v.flags.cf = decide (f.toNat < readLE m (writtenField (streamKey a)) 8) := by
    change (Quic.HeapFree.X86_64.cmp u .q u.regs.rax (u.mem.readSize .q (u.regs.rcx+96))).flags.cf = _
    rw [Quic.HeapFree.X86_64.comparison_carry,ack,size,count]
  refine ⟨t,Segment.straight path safe,?_,?_,rfl,base⟩
  · change addr p.entry (if v.flags.cf then 195 else 190) =
      addr p.entry (if f.toNat < readLE m (writtenField (streamKey a)) 8 then 195 else 190)
    rw [cf];simp
  · refine ctl.keep rfl rfl ?_ rfl rfl
    intro j h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Quic.StreamAdvance.X86_64
