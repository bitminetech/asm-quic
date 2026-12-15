import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Args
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

def callTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 92,5,[(.write,frame p + 0,8)]⟩]

theorem callTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ callTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [callTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 92 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (stackRoom g 0 8 (by decide) (by decide))

theorem enter (e : Loaded l a) (srv : Services a d) (ctl : Control a s) (pc : Located a s 92)
    {u : Mem} (mem : s.mem = request (buffers a) u)
    (arg : s.regs.rdi = listPtr (buffers a) (streamKey a))
    (req : s.regs.rsi = nestedOffset (buffers a))
    (view : View (buffers a) (arena a s) m) :
    ∃ t, Segment a d (callTrace (buffers a) (streamKey a)) s t ∧
      RemovalReady a d t (RangesRemove.count m (ranges (streamKey a))) ∧ View (buffers a) (arena a t) m := by
  let p := buffers a
  have g := e.geometry
  have pos := removalAddress e srv
  let t := scalar p.entry s 92
  have sp : s.regs.rsp - 8 = frame p := by rw [ctl.sp,workingStack,BitVec.add_sub_cancel]
  have path : Steps p.entry p.heapEntry (callTrace p (streamKey a)) s t := by
    have exec := scalarStep (s := s) (callee := p.heapEntry) 92 (by decide) (ctl.image e)
      pc ctl.live (canonical_code e) (by intro h;contradiction) (by intro h;contradiction)
      (.stop t) (fun _ => removeCanonical e srv)
    simpa only [observe,callTrace,sp,show frame p + 0 = frame p by bv_omega] using exec
  have push : t.mem = s.mem.writeSize .q (frame p) (addr p.entry 97) := by
    change s.mem.writeSize .q (s.regs.rsp - 8) _ = _
    rw [sp]
  have zero : frame p + BitVec.ofNat 64 0 = frame p := BitVec.add_zero _
  have stack := stack_store g s.mem 0 (by decide) (addr p.entry 97)
  rw [zero,← push] at stack
  have vt : View p (arena a t) m :=
    View.trans (stack.state g.stateValid (fun v h w =>
      g.stateApart (p.stackRead os.profile) (by simp [p]) v h (write_is_readable_stack os p v w))) view
  have ct : Borrowed a t := by
    refine ⟨sp,?_,ctl.ambient,ctl.memory.trans (stack.weaken fun _ h => Or.inr h),?_⟩
    · intro j h
      refine Eq.trans ?_ (ctl.regs j h)
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have saved := ctl.saved.stackWrite g 0 (by decide) (addr p.entry 97)
      rw [zero,← push] at saved; exact saved
  have pushedMem : t.mem = pushed p u := by rw [push,mem];rfl
  have words := requestData (s := t) e pushedMem req ct.sp
  refine ⟨t,Segment.straight path (callTraceSafe g (tableFit a)),
    ⟨ct,pos.1.symm,words.2.2.trans pos.2.symm,arg,req,ctl.live,words.1,words.2.1,?_⟩,vt⟩
  change ((t.mem.read s.regs.rdi).zeroExtend 64).toNat = _
  rw [arg,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  exact countRead e vt

end Quic.StreamAdvance.X86_64
