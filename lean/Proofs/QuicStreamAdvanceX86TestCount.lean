import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86CountTrace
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


theorem testCount (e : Loaded l a) (ctl : Control a s)
    (pc : Located a s 19) (view : View (buffers a) (arena a s) m) :
    ∃ t, Segment a d (countTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if RangesRemove.count m (ranges (streamKey a)) = 0 then 99 else 33) ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧
      t.regs.rcx = streamAddress (buffers a) (streamKey a) := by
  let p := buffers a
  let k := streamKey a
  let n := RangesRemove.count m (ranges k)
  have count := countRead e view
  have safe := countTraceSafe e.geometry (tableFit a)
  let u := scalar p.entry s 19
  let v := scalar p.entry u 24
  let t := scalar p.entry v 31
  have base : u.regs.rcx = streamAddress p k := by
    change s.mem.readSize .q (s.regs.rsp + 8) = _
    rw [ctl.sp];exact ctl.saved.stream
  have flag : v.flags.zf = decide (n = 0) := by
    change (Quic.HeapFree.X86_64.cmp u .b (u.mem.readSize .b (u.regs.rcx + 200)) 0).flags.zf = _
    rw [countFlag, base,show streamAddress p k + 200 = listPtr p k from field _ _ 200]
    exact congrArg (fun i => decide (i = 0)) count
  have img := ctl.image e
  have code := canonical_code e
  have path : Steps p.entry p.heapEntry (countTrace p k) s t := by
    have exec := scalarStep (callee := p.heapEntry) (s := s) 19 (by decide) img pc ctl.live code
      (by intro h;contradiction) (by intro h;contradiction)
      (scalarStep (s := u) 24 (by decide) img rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction)
        (scalarStep (s := v) 31 (by decide) img rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction) (.stop t)))
    have stack : s.regs.rsp + 8 = frame p + 16 := by rw [ctl.sp,workingStack,BitVec.add_assoc];rfl
    simpa only [observe,countTrace,stack,base] using exec
  refine ⟨t,Segment.straight path safe,?_,?_,rfl,base⟩
  · change addr p.entry (if v.flags.zf = true then 99 else 33) = addr p.entry (if n = 0 then 99 else 33)
    rw [flag];simp
  · apply ctl.keep (t := t) rfl rfl _ rfl rfl
    intro j h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Quic.StreamAdvance.X86_64
