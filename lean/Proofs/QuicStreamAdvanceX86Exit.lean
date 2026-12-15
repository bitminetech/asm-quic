import Expected.QuicStreamAdvanceX86Complete
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Return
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

def postTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 195,2,[]⟩,
   ⟨addr p.entry 197,4,[]⟩,
   ⟨addr p.entry 201,1,[(.read,frame p + 48,8)]⟩]

theorem postTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ postTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [postTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 195 2 (by decide) (by decide)
    simp
  · apply siteBound g 197 4 (by decide) (by decide)
    simp
  · apply siteBound g 201 1 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (Or.inr (stack_inside g (off := 48) (by decide) (by decide)))

theorem returnSafe (g : Geometry os.profile p) {k : Nat} (fit : k+streamBytes ≤ p.extent) :
    ∀ ev ∈ returnTrace p, localEvent os.profile p ev := by
  have same : returnTrace p = postTrace p k := by
    unfold returnTrace postTrace
    rw [show frame p + 48 = p.sp by unfold frame;bv_omega]
  rw [same]
  exact postTraceSafe g fit

theorem leave (e : Loaded l a) (ctl : Control a s)
    (pc : Located a s 195) :
    ∃ t, Segment a d (returnTrace (buffers a)) s t ∧
      t.rip = continuation l ∧
      bytes t.mem = bytes s.mem ∧
      t.regs.rax = 0 ∧
      (registered os).abi l a t := by
  have safe := returnSafe e.geometry (tableFit a)
  have restored : Restored a s := ⟨ctl.sp,ctl.live,ctl.regs,ctl.ambient,ctl.image e,ctl.saved.returning⟩
  obtain ⟨run,back,mem,status,sp,live,regs,env⟩ := return_zero e restored pc
  have ret := back.trans e.returning
  exact ⟨_,Segment.straight run safe,ret,congrArg bytes mem,status,ret,sp,live,regs,env⟩

end Quic.StreamAdvance.X86_64
