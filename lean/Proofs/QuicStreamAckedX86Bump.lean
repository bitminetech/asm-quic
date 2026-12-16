import Proofs.QuicStreamAckedSame
import Proofs.QuicStreamAckedX86Last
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

open Quic.StreamAdvance (frontier bump)

def bumpTrace (p : Buffers) (q : Nat) (_v _stop : Address) : List Event :=
  [⟨addr p.entry 113,3,[]⟩,⟨addr p.entry 116,4,[]⟩,
   ⟨addr p.entry 120,4,[(.write,ptr p q + 112,8)]⟩,⟨addr p.entry 124,2,[]⟩]

theorem bumpSafe (g : Geometry os.profile p) {q : Nat} (fit : q+352 ≤ p.extent) (v stop : Address) :
    ∀ ev ∈ bumpTrace p q v stop, allowed os.profile p ev := by
  intro ev mem
  simp only [bumpTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · apply siteBound g 113 3 (by decide) (by decide); simp
  · apply siteBound g 116 4 (by decide) (by decide); simp
  · apply siteBound g 120 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 112 8 (by decide) (by decide))
  · apply siteBound g 124 2 (by decide) (by decide); simp

theorem bump_run (e : Loaded l a) (targets : Targets (buffers a)) {r : Interval} {v : Address}
    {m : Bytes} (h : Checkpoint a s r 113) (value : s.regs.rax = v)
    (view : View (buffers a) (arena a s) m) (_atF : frontier (input a).stream m = v) :
    ∃ t, Steps (buffers a).entry (bumpTrace (buffers a) (input a).stream v r.stop) s t ∧
      Checkpoint a t r 195 ∧ View (buffers a) (arena a t)
        ((bump (input a).stream (if v ≤ r.stop then r.stop else v)).apply m) := by
  let p := buffers a
  let chosen := if v ≤ r.stop then r.stop else v
  obtain ⟨w,out⟩ := write_field e s.mem 112 (by decide) chosen
  let u := scalar p.entry s 113
  let z := Quic.HeapFree.X86_64.atPC p.entry 120 (Quic.HeapFree.X86_64.write u .rax chosen)
  let t := scalar p.entry z 120
  have select : scalar p.entry u 116 = z := by
    have flag : (!u.flags.cf && !u.flags.zf) = decide (u.regs.rax < u.regs.r13) :=
      above_flag s s.regs.r13 s.regs.rax
    rw [select_effect _ _ flag,show u.regs.rax = v from value,show u.regs.r13 = r.stop from h.stop]
  have ptr : z.regs.rbp = streamPtr a := h.ptr
  have mem : t.mem = s.mem.writeSize .q (streamPtr a + 112) chosen := by
    change s.mem.writeSize .q (z.regs.rbp + 112) chosen = _
    rw [ptr]
  have c : Control a t := by
    refine ⟨h.running,h.sp,h.fixed,?_,?_⟩
    · rw [mem];exact h.saved.stateWrite e.geometry w
    · rw [mem];exact h.writes.trans (w.weaken fun _ => Or.inl)
  have tail := scalarStep (s := z) 120 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (120 : Nat) ≠ 222) bad))
    (scalarStep (s := t) 124 (by decide) (c.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (124 : Nat) ≠ 222) bad)) (.stop _))
  have path := scalarStep (s := s) 113 (by decide) (h.image e) h.pc h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (113 : Nat) ≠ 222) bad))
    (scalarStep (s := u) 116 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (116 : Nat) ≠ 222) bad)) (events := [observe p.entry 120 z,observe p.entry 124 t])
      (t := scalar p.entry t 124) (by rw [select];exact tail))
  refine ⟨scalar p.entry t 124,?_,⟨⟨⟨c.running,c.sp,c.fixed,c.saved,c.writes⟩,
    h.ptr,h.start,h.stop,h.list⟩,rfl,?_⟩,?_⟩
  · simpa only [bumpTrace,observe,ptr] using path
  · change Packed _ t.mem _ _
    rw [mem]; exact h.packet.stateWrite e.geometry w
  · change View p (stateBytes (bytes t.mem) p) _
    rw [mem]
    exact View.trans (show View p _ ((bump (input a).stream chosen).apply (arena a s)) from
      fun i _ => congrFun out i) (view.write _)

end Quic.StreamAcked.X86_64
