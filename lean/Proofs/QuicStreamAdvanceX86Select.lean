import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Gap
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

def selectTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 46,7,[(.read,streamAddress p k + 216,8)]⟩,
   ⟨addr p.entry 53,3,[]⟩,
   ⟨addr p.entry 56,4,[]⟩]

theorem selectTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ selectTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [selectTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 46 7 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 216 8 (by decide) (by decide))
  · apply siteBound g 53 3 (by decide) (by decide)
    simp
  · apply siteBound g 56 4 (by decide) (by decide)
    simp

theorem selectEnd (e : Loaded l a) (ctl : Control a s) (pc : Located a s 46)
    (view : View (buffers a) (arena a s) m) (base : s.regs.rcx = streamPtr a)
    {r : Interval} {rs : List Interval} (shape : pending (streamKey a) m = r :: rs)
    {f : Address} (ack : s.regs.rax = f) :
    ∃ t, Segment a d (selectTrace (buffers a) (streamKey a)) s t ∧
      Located a t 60 ∧ Control a t ∧ bytes t.mem = bytes s.mem ∧
      t.regs.rcx = streamPtr a ∧ t.regs.rax = (if f ≤ r.stop then r.stop else f) := by
  let p := buffers a
  let u := scalar p.entry s 46
  let v := scalar p.entry u 53
  let t := scalar p.entry v 56
  have last := (readField e view 216 (by decide)).trans (fields shape).2
  have lim : v.regs.rdx = r.stop := by
    change s.mem.readSize .q (s.regs.rcx + 216) = _
    rw [base];exact last
  have flag : v.flags.cf = decide (v.regs.rax.toNat < v.regs.rdx.toNat) :=
    Quic.HeapFree.X86_64.comparison_carry u _ _
  have img := ctl.image e
  have code := canonical_code e
  have path : Steps p.entry p.heapEntry (selectTrace p (streamKey a)) s t := by
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide)
      (scalarStep (s := u) 53 (by decide) img rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction)
        (scalarStep (s := v) 56 (by decide) img rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction) (.stop t)))
    simpa only [observe,selectTrace,base] using exec
  have effect := select_effect p.entry v flag
  rw [lim, show v.regs.rax = f from ack] at effect
  refine ⟨t,Segment.straight path (selectTraceSafe e.geometry (tableFit a)),?_⟩
  unfold t
  rw [effect]
  refine ⟨rfl,?_,rfl,base,rfl⟩
  refine ctl.keep rfl rfl ?_ rfl rfl
  intro j h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Quic.StreamAdvance.X86_64
