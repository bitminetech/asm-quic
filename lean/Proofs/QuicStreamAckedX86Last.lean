import Proofs.QuicStreamAckedX86Probe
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

def lastTrace (p : Buffers) (q : Nat) : List Event :=
  [⟨addr p.entry 126,4,[(.read,ptr p q + 200 + 88,8)]⟩,⟨addr p.entry 130,3,[]⟩,⟨addr p.entry 133,2,[]⟩]

theorem lastSafe (g : Geometry os.profile p) {q : Nat} (fit : q+352 ≤ p.extent) :
    ∀ ev ∈ lastTrace p q, allowed os.profile p ev := by
  intro ev mem
  simp only [lastTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 126 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    rw [BitVec.add_assoc]
    exact Or.inl (fieldScope g fit 288 8 (by decide) (by decide))
  · apply siteBound g 130 3 (by decide) (by decide); simp
  · apply siteBound g 133 2 (by decide) (by decide); simp

theorem last_run (e : Loaded l a) (targets : Targets (buffers a)) {r : Interval} {v : Address}
    (h : Checkpoint a s r 126) (value : readWord (arena a s) ((input a).stream+288) = v)
    : ∃ t, Steps (buffers a).entry (lastTrace (buffers a) (input a).stream) s t ∧
      Checkpoint a t r (if r.start < v then 135 else 156) ∧ arena a t = arena a s ∧
      t.regs.rax = v := by
  let p := buffers a
  have get := (field_word (s := s) e (u := arena a s) (fun _ _ => rfl) 288 (by decide)).trans value
  let u := scalar p.entry s 126
  let t := scalar p.entry u 130
  let endState := scalar p.entry t 133
  have low : u.regs.rax = v := by
    change s.mem.readSize .q (s.regs.rbx + 88) = _
    rw [h.list,BitVec.add_assoc];exact get
  have first : u.regs.r12 = r.start := h.start
  have cond : (!t.flags.cf) = !decide (r.start < v) := by
    change (!(Quic.HeapFree.X86_64.cmp u .q u.regs.r12 u.regs.rax).flags.cf) = _
    rw [Quic.HeapFree.X86_64.comparison_carry,first,low];rfl
  have path := scalarStep (s := s) 126 (by decide) (h.image e) h.pc h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (126 : Nat) ≠ 222) bad))
    (scalarStep (s := u) 130 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (130 : Nat) ≠ 222) bad))
    (scalarStep (s := t) 133 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (133 : Nat) ≠ 222) bad)) (.stop endState)))
  refine ⟨endState,?_,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.ptr,h.start,h.stop,h.list⟩,
    ?_,h.packet⟩,rfl,low⟩
  · simpa only [lastTrace,observe,h.list] using path
  · change addr p.entry (if !t.flags.cf then 156 else 135) = _
    rw [cond]
    by_cases lt : r.start < v <;> simp [lt,p]

end Quic.StreamAcked.X86_64
