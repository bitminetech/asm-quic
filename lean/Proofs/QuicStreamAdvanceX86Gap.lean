import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Field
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

def gapTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 33,4,[(.read,streamAddress p k + 112,8)]⟩,
   ⟨addr p.entry 37,7,[(.read,streamAddress p k + 208,8)]⟩,
   ⟨addr p.entry 44,2,[]⟩]

theorem gapTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ gapTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [gapTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 33 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))
  · apply siteBound g 37 7 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 208 8 (by decide) (by decide))
  · apply siteBound g 44 2 (by decide) (by decide)
    simp

theorem testGap (e : Loaded l a) (ctl : Control a s)
    (pc : Located a s 33) (view : View (buffers a) (arena a s) m)
    (base : s.regs.rcx = streamPtr a)
    {r : Interval} {rs : List Interval} (shape : pending (streamKey a) m = r :: rs) :
    let f := frontier (streamKey a) m
    ∃ t, Segment a d (gapTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if f.toNat < r.start.toNat then 99 else 46) ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧
      t.regs.rcx = streamPtr a ∧ t.regs.rax = f := by
  let p := buffers a
  let f := frontier (streamKey a) m
  have safe := gapTraceSafe e.geometry (tableFit a)
  have start := (readField e view 208 (by decide)).trans (fields shape).1
  have ack := readField e view 112 (by decide)
  let u := scalar p.entry s 33
  let v := scalar p.entry u 37
  let t := scalar p.entry v 44
  have val : u.regs.rax = f := by
    change s.mem.readSize .q (s.regs.rcx + 112) = _
    rw [base];exact ack
  have other : u.mem.readSize .q (u.regs.rcx + 208) = r.start := by
    change s.mem.readSize .q (s.regs.rcx + 208) = _
    rw [base];exact start
  have flag : v.flags.cf = decide (f.toNat < r.start.toNat) := by
    change (Quic.HeapFree.X86_64.cmp u .q u.regs.rax (u.mem.readSize .q (u.regs.rcx + 208))).flags.cf = _
    rw [Quic.HeapFree.X86_64.comparison_carry,val,other]
  have img := ctl.image e
  have code := canonical_code e
  have path : Steps p.entry p.heapEntry (gapTrace p (streamKey a)) s t := by
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide)
      (scalarStep (s := u) 37 (by decide) img rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction)
        (scalarStep (s := v) 44 (by decide) img rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction) (.stop t)))
    have q : u.regs.rcx = streamPtr a := base
    simpa only [observe,gapTrace,q,base] using exec
  refine ⟨t,Segment.straight path safe,?_,?_,rfl,base,val⟩
  · change addr p.entry (if v.flags.cf = true then 99 else 46) =
      addr p.entry (if f.toNat < r.start.toNat then 99 else 46)
    rw [flag];simp
  · apply ctl.keep (t := t) rfl rfl _ rfl rfl
    intro j h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Quic.StreamAdvance.X86_64
