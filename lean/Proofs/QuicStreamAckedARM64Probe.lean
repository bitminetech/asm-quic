import Proofs.QuicStreamAckedARM64Decide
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

def frontTrace (p : Buffers) (q : Nat) : List Event :=
  [⟨p.entry + 112,4,[(.read,ptr p q + 112,8)]⟩,⟨p.entry + 116,4,[]⟩,⟨p.entry + 120,4,[]⟩]

theorem frontSafe (g : Geometry os.profile p) {q : Nat} (fit : q+352 ≤ p.extent) :
    ∀ ev ∈ frontTrace p q, allowed os.profile p ev := by
  intro ev mem
  simp only [frontTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 112 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 112 8 (by decide) (by decide))
  · apply siteBound g 116 (by decide); simp
  · apply siteBound g 120 (by decide); simp

theorem front_run (e : Loaded l a) {r : Interval} {v : Address}
    (h : Checkpoint a s r 112) (value : readWord (arena a s) ((input a).stream+112) = v)
    : ∃ t, Steps (buffers a).entry (frontTrace (buffers a) (input a).stream) s t ∧
      Checkpoint a t r (if r.start ≤ v then 124 else 140) ∧ arena a t = arena a s ∧
      reg t 9 = v := by
  let p := buffers a
  have get := (field_word (s := s) e (u := arena a s) (fun _ _ => rfl) 112 (by decide)).trans value
  have pc : s.pc = p.entry + 112 := h.pc
  let u := scalar s 28
  let t := scalar u 29
  have grant : Grant s 28 := by
    change s.mem.canRead (reg s 20 + 112) 8 = true
    rw [h.ptr]
    exact h.writes.readable _ _ (e.readable _ _ (Or.inl (stream_scope e 112 8 (by decide) (by decide))))
  have low : reg u 9 = v := by
    change s.mem.read64 (reg s 20 + 112) = _
    rw [h.ptr];exact get
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n9 : j ≠ 9#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (s.regs.write 9 (s.mem.read64 (reg s 20 + 112))).read j = _
    simp [RegFile.read,RegFile.write,n9]
  have pu : u.pc = p.entry + 116 := by change s.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have pt : t.pc = p.entry + 120 := by change u.pc+4 = _;rw [pu,BitVec.add_assoc];rfl
  have flags : t.pstate = RangesRemove.ARM64.compareFlags r.start v := by
    have first : reg u 21 = r.start := h.start
    change ((program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0) u).pstate = _
    rw [compare_pair,first,low]; rfl
  have path := scalarStep (s := s) ⟨28,by decide⟩ (h.image e) h.running pc grant
    (scalarStep (s := u) ⟨29,by decide⟩ (h.image e) h.running pu trivial
      (scalarStep (s := t) ⟨30,by decide⟩ (h.image e) h.running pt trivial (.stop _)))
  rw [hi_effect t flags] at path
  split at path <;> rename_i eq
  all_goals
    simp only [observe,h.ptr] at path
    refine ⟨_,path,⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,h.state,h.ptr,h.start,h.stop⟩,
      ?_,h.packet⟩,rfl,low⟩
    · simp only [Located,eq,if_true,if_false]
      simp [State.setPC,State.advancePC,pt,BitVec.add_assoc,p]

end Quic.StreamAcked.ARM64
