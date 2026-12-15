import Proofs.QuicStreamAckedARM64MarkResult
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)


def Located (a : Invocation os) (s : State) (i : Nat) :=
  s.pc = (buffers a).entry + BitVec.ofNat 64 i

structure Working (a : Invocation os) (s : State) (r : Interval) : Prop extends Control a s where
  state : reg s 19 = (buffers a).state
  ptr : reg s 20 = streamPtr a
  start : reg s 21 = r.start
  stop : reg s 22 = r.stop

structure Branch (a : Invocation os) (s : State) : Prop extends Working a s (input a).incoming where
  pc : Located a s (if (input a).fin = 0 then 80 else 60)
  view : View (buffers a) (arena a s) (arena a a.initial)
  flag : reg s 9 = flags a

theorem Tested.view (h : Tested a s) (g : Geometry os.profile (buffers a)) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  keep_state h.stackOnly g.stateValid fun _ st sp => g.stateApart _ st (stack_in sp)

def branchTrace (p : Buffers) : List Event := [⟨p.entry + 56,4,[]⟩]

theorem branch_run (e : Loaded l a) (h : Tested a s) (live : skipped a = false) :
    ∃ t, Steps (buffers a).entry (branchTrace (buffers a)) s t ∧ Branch a t := by
  have pc : s.pc = (buffers a).entry + 56 := by simpa only [live, Bool.false_eq_true, if_false] using h.pc
  let t := scalar s 14
  have path := scalarStep (s := s) ⟨14,by decide⟩ (h.image e) h.running pc trivial (.stop t)
  have target : t = if (input a).fin = 0 then s.setPC (s.pc+24) else s.advancePC := by
    change (program 0).evalInst (.cbz .W64 false (.gpr 3) 24) s = _
    have w : s.readReg64 (.gpr 3#5) = (input a).fin := h.fin
    simp [Program.evalInst,execInstWithSvc,State.readReg,w]
  refine ⟨_,path,?_⟩
  rw [target]
  split <;> rename_i branch
  all_goals
    refine ⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.state,h.ptr,h.start,h.stop⟩,
      ?_,h.view e.geometry,h.flag⟩
    simp only [Located,branch,if_true,if_false]
    simp [State.advancePC,State.setPC,pc,BitVec.add_assoc]

end Quic.StreamAcked.ARM64
