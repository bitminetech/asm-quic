import Proofs.QuicStreamAckedX86Branch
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


structure Marked (a : Invocation os) (s : Cpu) : Prop extends Working a s (input a).incoming where
  pc : Located a s 69
  view : View (buffers a) (arena a s) (mark (arena a a.initial) (input a))

theorem Branch.no_fin (h : Branch a s) (v : (input a).fin = 0) : Marked a s := by
  have pc := h.pc
  rw [if_pos v] at pc
  refine ⟨h.toWorking,pc,?_⟩
  rw [mark,if_pos v]
  exact h.view

def markTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 61,4,[(.read,ptr p k + 48,1),(.write,ptr p k + 48,1)]⟩,
   ⟨addr p.entry 65,4,[(.read,ptr p k + 200 + 7,1),(.write,ptr p k + 200 + 7,1)]⟩]

theorem mark_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Branch a s)
    (fin : (input a).fin ≠ 0) :
    ∃ t, Steps (buffers a).entry (markTrace (buffers a) (input a).stream) s t ∧ Marked a t := by
  let p := buffers a
  let u := scalar p.entry s 61
  let t := scalar p.entry u 65
  have pc := h.pc
  rw [if_neg fin] at pc
  obtain ⟨w1,w2,v⟩ := mark_step e h.view fin
  have mid : u.mem = putFlags a s.mem := by
    change patchByte s.mem (s.regs.rbp + 48) 32 = _
    rw [h.ptr]; rfl
  have w : MemoryFrame (mutable os.profile p) a.initial.mem u.mem := by
    rw [mid]; exact h.writes.trans (w1.weaken fun _ => Or.inl)
  have list : u.regs.rbx = streamPtr a + 200 := h.list
  have endMem : t.mem = putHeader a (putFlags a s.mem) := by
    change patchByte u.mem (u.regs.rbx + 7) 128 = _
    rw [mid,list]; rfl
  have code : readsImage u.mem.read p.entry x86Image := by
    apply w.image
    · simpa only [p,buffers,e.caller] using e.wrapperImage
    intro i fit
    exact e.geometry.protect_code (address_inside _ e.geometry.codeValid
      (by change i < (p.code os.profile).size;rw [code_size]; exact fit))
  have path := scalarStep (s := s) 61 (by decide) (h.image e) pc h.running (canonical_code e)
    targets.add targets.advance targets.lost (by intro bad; exact False.elim ((by decide : (61 : Nat) ≠ 222) bad))
    (scalarStep (s := u) 65 (by decide) code rfl h.running (canonical_code e)
      targets.add targets.advance targets.lost (by intro bad; exact False.elim ((by decide : (65 : Nat) ≠ 222) bad)) (.stop t))
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,?_,?_⟩,h.ptr,h.start,h.stop,h.list⟩,rfl,?_⟩
  · simpa only [markTrace,observe,h.ptr,list] using path
  · rw [endMem]; exact h.saved.stateWrite e.geometry (w1.trans w2)
  · rw [endMem]; exact h.writes.trans ((w1.trans w2).weaken fun _ => Or.inl)
  · unfold arena; rw [endMem]; exact v

end Quic.StreamAcked.X86_64
