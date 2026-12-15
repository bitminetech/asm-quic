import Proofs.QuicStreamAckedX86Pack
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

structure AddArgs (a : Invocation os) (s : Cpu) (i : Nat) (r : Interval) : Prop
    extends Working a s r where
  pc : Located a s i
  listArg : s.regs.rdi = streamPtr a + 200
  reqArg : s.regs.rsi = frame (buffers a)
  packet : Packed (buffers a) s.mem (input a).incoming 6

def argsTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 69,3,[]⟩,⟨addr p.entry 72,4,[(.write,frame p,8)]⟩,
   ⟨addr p.entry 76,5,[(.write,frame p + 8,8)]⟩,⟨addr p.entry 81,9,[(.write,frame p + 16,8)]⟩,
   ⟨addr p.entry 90,3,[]⟩]

theorem args_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Marked a s) :
    ∃ t, Steps (buffers a).entry (argsTrace (buffers a)) s t ∧
      AddArgs a t 93 (input a).incoming ∧
      View (buffers a) (arena a t) (mark (arena a a.initial) (input a)) := by
  let p := buffers a
  obtain ⟨packet,saved,writes⟩ := pack_spec e.geometry h.saved (input a).incoming 6
  let s69 := scalar p.entry s 69
  let s72 := scalar p.entry s69 72
  let s76 := scalar p.entry s72 76
  let s81 := scalar p.entry s76 81
  let s90 := scalar p.entry s81 90
  let m1 := s.mem.writeSize .q (slot p 0) (input a).incoming.start
  let m2 := m1.writeSize .q (slot p 8) (input a).incoming.stop
  have w1 := stack_word e.geometry 0 (by decide) s.mem (input a).incoming.start
  have w2 := w1.trans (stack_word e.geometry 8 (by decide) m1 (input a).incoming.stop)
  have first : s72.mem = m1 := by
    change s.mem.writeSize .q s.regs.rsp s.regs.r12 = _
    rw [h.sp,h.start]; simp [m1,slot,p]
  have mid : s76.mem = m2 := by
    change s72.mem.writeSize .q (s.regs.rsp + 8) s.regs.r13 = _
    rw [first,h.sp,h.stop]; rfl
  have final : s81.mem = pack p s.mem (input a).incoming 6 := by
    change s76.mem.writeSize .q (s.regs.rsp + 16) 6 = _
    rw [mid,h.sp]; rfl
  have im1 : readsImage s72.mem.read p.entry x86Image := by
    rw [first]; exact image_preserved e.geometry (h.image e) w1
  have im2 : readsImage s76.mem.read p.entry x86Image := by
    rw [mid]; exact image_preserved e.geometry (h.image e) w2
  have im3 : readsImage s81.mem.read p.entry x86Image := by
    rw [final]; exact image_preserved e.geometry (h.image e) writes
  have path := scalarStep (s := s) 69 (by decide) (h.image e) h.pc h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (69 : Nat) ≠ 222) bad))
    (scalarStep (s := s69) 72 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (72 : Nat) ≠ 222) bad))
    (scalarStep (s := s72) 76 (by decide) im1 rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (76 : Nat) ≠ 222) bad))
    (scalarStep (s := s76) 81 (by decide) im2 rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (81 : Nat) ≠ 222) bad))
    (scalarStep (s := s81) 90 (by decide) im3 rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (90 : Nat) ≠ 222) bad)) (.stop s90)))))
  have endMem : s90.mem = pack p s.mem (input a).incoming 6 := final
  refine ⟨s90,?_,⟨⟨⟨h.running,h.sp,h.fixed,?_,?_⟩,h.ptr,h.start,h.stop,h.list⟩,rfl,h.list,h.sp,?_⟩,?_⟩
  · have sp1 : s69.regs.rsp = frame p := h.sp
    have sp2 : s72.regs.rsp = frame p := h.sp
    have sp3 : s76.regs.rsp = frame p := h.sp
    simpa only [argsTrace,observe,sp1,sp2,sp3] using path
  · rw [endMem]; exact saved
  · rw [endMem]; exact h.writes.trans (writes.weaken fun _ => Or.inr)
  · rw [endMem]; exact packet
  · unfold arena; rw [endMem]
    exact View.trans (keep_state writes e.geometry.stateValid
      fun _ st sp => e.geometry.stateApart _ st (stack_in sp)) h.view

end Quic.StreamAcked.X86_64
