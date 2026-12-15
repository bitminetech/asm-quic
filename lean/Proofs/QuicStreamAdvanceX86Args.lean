import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Dispatch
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

def argTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 64,7,[]⟩,
   ⟨addr p.entry 71,2,[]⟩,
   ⟨addr p.entry 73,5,[(.write,frame p + 24,8)]⟩,
   ⟨addr p.entry 78,9,[(.write,frame p + 32,8)]⟩,
   ⟨addr p.entry 87,5,[]⟩]

theorem argTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ argTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [argTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 64 7 (by decide) (by decide)
    simp
  · apply siteBound g 71 2 (by decide) (by decide)
    simp
  · apply siteBound g 73 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (stackRoom g 24 8 (by decide) (by decide))
  · apply siteBound g 78 9 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (stackRoom g 32 8 (by decide) (by decide))
  · apply siteBound g 87 5 (by decide) (by decide)
    simp

theorem prepare (e : Loaded l a) (ctl : Control a s) (pc : Located a s 64)
    (base : s.regs.rcx = streamPtr a) :
    ∃ t, Segment a d (argTrace (buffers a) (streamKey a)) s t ∧
      Located a t 92 ∧ Control a t ∧ t.mem = request (buffers a) s.mem ∧
      t.regs.rdi = listPtr (buffers a) (streamKey a) ∧ t.regs.rsi = nestedOffset (buffers a) := by
  let p := buffers a
  let u := scalar p.entry s 64
  let v := scalar p.entry u 71
  let w := scalar p.entry v 73
  let y := scalar p.entry w 78
  let t := scalar p.entry y 87
  have g := e.geometry
  have sp : v.regs.rsp + 16 = frame p + 24 := by
    change s.regs.rsp + 16 = _
    rw [ctl.sp,workingStack,BitVec.add_assoc];rfl
  have sp' : w.regs.rsp + 24 = frame p + 32 := by
    change s.regs.rsp + 24 = _
    rw [ctl.sp,workingStack,BitVec.add_assoc];rfl
  have mem1 : w.mem = s.mem.writeSize .q (frame p + 24) 0 := by
    change s.mem.writeSize .q (v.regs.rsp + 16) 0 = _
    rw [sp]
  have mem : t.mem = request p s.mem := by
    change w.mem.writeSize .q (w.regs.rsp + 24) 6 = _
    rw [sp',mem1];rfl
  have ct : Control a t := by
    refine ⟨ctl.sp,ctl.live,?_,ctl.ambient,?_,?_⟩
    · intro j h
      refine Eq.trans ?_ (ctl.regs j h)
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [mem]
      exact ctl.memory.trans ((requestFrame g s.mem).weaken fun _ h => Or.inr h)
    · rw [mem];exact requestSaved e ctl
  have path : Steps p.entry p.heapEntry (argTrace p (streamKey a)) s t := by
    have img := ctl.image e
    have mw : MemoryFrame (allowed os p) s.mem w.mem := by
      rw [mem1]
      exact (stack_store g _ 24 (by decide) _).weaken fun _ h => Or.inr h
    have mid := mw.image img (wrapper_outside g)
    have code := canonical_code e
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide)
      (scalarStep (s := u) 71 (by decide) img rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction)
        (scalarStep (s := v) 73 (by decide) img rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction)
          (scalarStep (s := w) 78 (by decide) mid rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction)
            (scalarStep (s := y) 87 (by decide) (ct.image e) rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction) (.stop t)))))
    simpa only [observe,argTrace,sp,sp'] using exec
  refine ⟨t,Segment.straight path (argTraceSafe g (tableFit a)),rfl,ct,mem,?_,sp⟩
  change s.regs.rcx + 200 = _
  rw [base]; exact field _ _ 200

end Quic.StreamAdvance.X86_64
