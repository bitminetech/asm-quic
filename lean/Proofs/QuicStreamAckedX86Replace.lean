import Proofs.QuicStreamAckedX86Cut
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

def replaceTrace (p : Buffers) (q : Nat) : List Event :=
  [⟨addr p.entry 135,3,[]⟩,
   ⟨addr p.entry 138,4,[(.read,ptr p q + 296,8)]⟩,
   ⟨addr p.entry 142,3,[(.write,ptr p q + 200,1)]⟩,
   ⟨addr p.entry 145,3,[]⟩,
   ⟨addr p.entry 148,3,[]⟩]

theorem replaceSafe (g : Geometry os.profile p) {q : Nat} (fit : q+352 ≤ p.extent) :
    ∀ ev ∈ replaceTrace p q, allowed os.profile p ev := by
  intro ev mem
  simp only [replaceTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 135 3 (by decide) (by decide); simp
  · apply siteBound g 138 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 296 8 (by decide) (by decide))
  · apply siteBound g 142 3 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 200 1 (by decide) (by decide))
  · apply siteBound g 145 3 (by decide) (by decide); simp
  · apply siteBound g 148 3 (by decide) (by decide); simp

theorem replace_run (e : Loaded l a) (targets : Targets (buffers a)) {r last : Interval}
    (h : Checkpoint a s r 135) (low : s.regs.rax = last.start)
    (high : readWord (arena a s) ((input a).stream+296) = last.stop) :
    ∃ t, Steps (buffers a).entry (replaceTrace (buffers a) (input a).stream) s t ∧
      AddArgs a t 151 last ∧ arena a t = truncate (arena a s) (input a).stream := by
  let p := buffers a
  obtain ⟨w,out⟩ := cut_spec e s.mem
  let s135 := scalar p.entry s 135
  let s138 := scalar p.entry s135 138
  let s142 := scalar p.entry s138 142
  let s145 := scalar p.entry s142 145
  let t := scalar p.entry s145 148
  have get := (field_word (s := s) e (u := arena a s) (fun _ _ => rfl) 296 (by decide)).trans high
  have stop : t.regs.r13 = last.stop := by
    change s.mem.readSize .q (s.regs.rbx + 96) = _
    rw [h.list,BitVec.add_assoc];exact get
  have mem : t.mem = cut a s.mem := by
    change s.mem.writeSize .b s.regs.rbx 5 = _
    rw [h.list];rfl
  have c : Control a t := by
    refine ⟨h.running,h.sp,h.fixed,?_,?_⟩
    · rw [mem]; exact h.saved.stateWrite e.geometry w
    · rw [mem]; exact h.writes.trans (w.weaken fun _ => Or.inl)
  have path := scalarStep (s := s) 135 (by decide) (h.image e) h.pc h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (135 : Nat) ≠ 222) bad))
    (scalarStep (s := s135) 138 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (138 : Nat) ≠ 222) bad))
    (scalarStep (s := s138) 142 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (142 : Nat) ≠ 222) bad))
    (scalarStep (s := s142) 145 (by decide) (c.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (145 : Nat) ≠ 222) bad))
    (scalarStep (s := s145) 148 (by decide) (c.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (148 : Nat) ≠ 222) bad)) (.stop t)))))
  refine ⟨t,?_,⟨⟨c,h.ptr,low,stop,h.list⟩,rfl,h.list,h.sp,?_⟩,?_⟩
  · have u : s135.regs.rbx = streamPtr a + 200 := h.list
    have v : s138.regs.rbx = streamPtr a + 200 := h.list
    simpa only [replaceTrace,observe,u,v,BitVec.add_assoc] using path
  · rw [mem]; exact h.packet.stateWrite e.geometry w
  · unfold arena; rw [mem]; exact out

end Quic.StreamAcked.X86_64
