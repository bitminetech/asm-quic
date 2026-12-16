import Proofs.QuicStreamAckedARM64Cmp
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

structure Checkpoint (a : Invocation os) (s : State) (r : Interval) (i : Nat) : Prop
    extends Working a s r where
  pc : Located a s i
  packet : Packed (buffers a) s.mem (input a).incoming 6

def decisionTrace (p : Buffers) : List Event :=
  [⟨p.entry + 104,4,[]⟩,⟨p.entry + 108,4,[]⟩]

theorem decisionSafe (g : Geometry os.profile p) :
    ∀ ev ∈ decisionTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [decisionTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 104 (by decide); simp
  · apply siteBound g 108 (by decide); simp

theorem decision_run (e : Loaded l a) {r : Interval} {v : Address}
    (h : Inserted a false s r v) :
    ∃ t, Steps (buffers a).entry (decisionTrace (buffers a)) s t ∧
      Checkpoint a t r (if v = 1 then 112 else 216) ∧
      arena a t = arena a s := by
  let p := buffers a
  have pc : s.pc = p.entry + 104 := h.pc
  let u := scalar s 26
  have loc : u.pc = p.entry + 108 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have flags : u.pstate = RangesRemove.ARM64.compareFlags v 1 := by
    unfold u; rw [compare_imm,h.code];rfl
  have path := scalarStep (s := s) ⟨26,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := u) ⟨27,by decide⟩ (h.image e) h.running loc trivial (.stop _))
  rw [ne_effect u flags] at path
  split at path <;> rename_i eq
  all_goals
    refine ⟨_,path,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.state,h.ptr,h.start,h.stop⟩,
      ?_,h.packet⟩,rfl⟩
    simp only [Located,eq,if_true,if_false]
    simp [State.setPC,State.advancePC,loc,BitVec.add_assoc,p]

end Quic.StreamAcked.ARM64
