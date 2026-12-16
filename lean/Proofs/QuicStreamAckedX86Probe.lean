import Proofs.QuicStreamAckedX86Decide
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def frontTrace (p : Buffers) (q : Nat) : List Event :=
  [⟨addr p.entry 104,4,[(.read,ptr p q + 112,8)]⟩,⟨addr p.entry 108,3,[]⟩,⟨addr p.entry 111,2,[]⟩]

theorem frontSafe (g : Geometry os.profile p) {q : Nat} (fit : q+352 ≤ p.extent) :
    ∀ ev ∈ frontTrace p q, allowed os.profile p ev := by
  intro ev mem
  simp only [frontTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 104 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 112 8 (by decide) (by decide))
  · apply siteBound g 108 3 (by decide) (by decide); simp
  · apply siteBound g 111 2 (by decide) (by decide); simp

theorem front_run (e : Loaded l a) (targets : Targets (buffers a)) {r : Interval} {v : Address}
    (h : Checkpoint a s r 104) (value : readWord (arena a s) ((input a).stream+112) = v)
    : ∃ t, Steps (buffers a).entry (frontTrace (buffers a) (input a).stream) s t ∧
      Checkpoint a t r (if r.start ≤ v then 113 else 126) ∧ arena a t = arena a s ∧
      t.regs.rax = v := by
  let p := buffers a
  have get := (field_word (s := s) e (u := arena a s) (fun _ _ => rfl) 112 (by decide)).trans value
  let u := scalar p.entry s 104
  let t := scalar p.entry u 108
  let endState := scalar p.entry t 111
  have low : u.regs.rax = v := by
    change s.mem.readSize .q (s.regs.rbp + 112) = _
    rw [h.ptr];exact get
  have first : u.regs.r12 = r.start := h.start
  have cond : (!t.flags.cf && !t.flags.zf) = decide (v < r.start) := by
    change (!(Quic.HeapFree.X86_64.cmp u .q u.regs.r12 u.regs.rax).flags.cf &&
      !(Quic.HeapFree.X86_64.cmp u .q u.regs.r12 u.regs.rax).flags.zf) = _
    rw [above_flag,first,low]
  have path := scalarStep (s := s) 104 (by decide) (h.image e) h.pc h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (104 : Nat) ≠ 222) bad))
    (scalarStep (s := u) 108 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (108 : Nat) ≠ 222) bad))
    (scalarStep (s := t) 111 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (111 : Nat) ≠ 222) bad)) (.stop endState)))
  refine ⟨endState,?_,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.ptr,h.start,h.stop,h.list⟩,
    ?_,h.packet⟩,rfl,low⟩
  · simpa only [frontTrace,observe,h.ptr] using path
  · change addr p.entry (if !t.flags.cf && !t.flags.zf then 126 else 113) = _
    rw [cond]
    simp only [Bool.not_eq_true,decide_eq_false_iff_not,decide_eq_true_eq]
    split <;> split <;> first | rfl | exfalso; bv_omega

end Quic.StreamAcked.X86_64
