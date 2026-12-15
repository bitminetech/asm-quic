import Expected.QuicStreamAdvanceARM64Complete
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Return
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}

def postTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 200,4,[]⟩,
   ⟨pcAt p 204,4,[(.read,frame p + 0,16)]⟩,
   ⟨pcAt p 208,4,[]⟩]

theorem postTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ postTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [postTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 200 (by decide)
    simp
  · apply siteBound g 204 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stack_inside g (off := 0) (by decide) (by decide)))
  · apply siteBound g 208 (by decide)
    simp

theorem returnSafe (g : Geometry os.profile p) {k : Nat} (fit : k+streamBytes ≤ p.extent) :
    ∀ ev ∈ returnTrace p, localEvent os.profile p ev := by
  have same : returnTrace p = postTrace p k := by
    unfold returnTrace postTrace
    rw [show frame p + 0 = frame p by bv_omega]
  rw [same]
  exact postTraceSafe g fit

theorem leave (e : Loaded l a) (ctl : Control a s)
    (pc : Located a s 200) :
    ∃ t, Segment a d (returnTrace (buffers a)) s t ∧
      t.pc = continuation l ∧
      bytes t.mem = bytes s.mem ∧
      reg t 0 = 0 ∧
      (registered os).abi l a t := by
  have safe := returnSafe e.geometry (tableFit a)
  have restored : Restored a s := ⟨ctl.sp,ctl.live,ctl.vregs,ctl.regs,ctl.image e,
    fun i hi => read_at_frame ctl e i hi,ctl.saved.fp,ctl.saved.lr⟩
  obtain ⟨run,back,mem,status,sp,live,vec,regs⟩ := return_zero e restored pc
  have ret := back.trans e.returning
  refine ⟨_,Segment.straight run safe,ret,congrArg bytes mem,status,ret,sp,live,vec,regs,?_⟩
  intro v
  change (returnZero s).mem.perm v = _
  rw [mem];exact ctl.memory.perm v

end Quic.StreamAdvance.ARM64
