import Proofs.QuicStreamAckedX86MoveInvoke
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

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

structure LossArgs (a : Invocation os) (s : Cpu) (r : Interval) : Prop
    extends Control a s where
  pc : Located a s (callOffset .retry)
  stateArg : s.regs.rdi = (streamPtr a)
  requestArg : s.regs.rsi = ((buffers a).arg os.profile)
  packet : Packed (buffers a) s.mem r 0

def retryTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 171,3,[]⟩,
   ⟨addr p.entry 174,3,[]⟩,
   ⟨addr p.entry 177,3,[(.write,slot p 0,8)]⟩,
   ⟨addr p.entry 180,4,[(.write,slot p 8,8)]⟩,
   ⟨addr p.entry 184,4,[(.write,slot p 16,8)]⟩]

theorem retrySafe (g : Geometry os.profile p) :
    ∀ ev ∈ retryTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [retryTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 171 3 (by decide) (by decide);simp
  · apply siteBound g 174 3 (by decide) (by decide);simp
  · apply siteBound g 177 3 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 0 8 (by decide) (by decide))
  · apply siteBound g 180 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 8 8 (by decide) (by decide))
  · apply siteBound g 184 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 16 8 (by decide) (by decide))

theorem retry_args (e : Loaded l a) (targets : Targets (buffers a)) (h : Moved a true s r) :
    ∃ t, Steps (buffers a).entry (retryTrace (buffers a)) s t ∧
      LossArgs a t r ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  obtain ⟨packet,saved,writes⟩ := pack_spec e.geometry h.saved r 0
  let s171 := scalar p.entry s 171
  let s174 := scalar p.entry s171 174
  let s177 := scalar p.entry s174 177
  let s180 := scalar p.entry s177 180
  let t := scalar p.entry s180 184
  let m1 := s.mem.writeSize .q (slot p 0) r.start
  let m2 := m1.writeSize .q (slot p 8) r.stop
  have w1 := stack_word e.geometry 0 (by decide) s.mem r.start
  have w2 := w1.trans (stack_word e.geometry 8 (by decide) m1 r.stop)
  have first : s177.mem = m1 := by
    change s.mem.writeSize .q s.regs.rsp s.regs.r12 = _
    rw [h.sp,h.start]; simp [m1,slot,p]
  have mid : s180.mem = m2 := by
    change s177.mem.writeSize .q (s.regs.rsp + 8) s.regs.r13 = _
    rw [first,h.sp,h.stop]; rfl
  have final : t.mem = pack p s.mem r 0 := by
    change s180.mem.writeSize .q (s.regs.rsp + 16) s.regs.rax = _
    rw [mid,h.sp,h.zero]; rfl
  have im1 : readsImage s177.mem.read p.entry x86Image := by
    rw [first]; exact image_preserved e.geometry (h.image e) w1
  have im2 : readsImage s180.mem.read p.entry x86Image := by
    rw [mid]; exact image_preserved e.geometry (h.image e) w2
  have path := scalarStep (s := s) 171 (by decide) (h.image e) h.pc h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (171 : Nat) ≠ 222) bad))
    (scalarStep (s := s171) 174 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (174 : Nat) ≠ 222) bad))
    (scalarStep (s := s174) 177 (by decide) (h.image e) rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (177 : Nat) ≠ 222) bad))
    (scalarStep (s := s177) 180 (by decide) im1 rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (180 : Nat) ≠ 222) bad))
    (scalarStep (s := s180) 184 (by decide) im2 rfl h.running
      (canonical_code e) targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (184 : Nat) ≠ 222) bad)) (.stop t)))))
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,?_,?_⟩,rfl,h.ptr,?_,?_⟩,?_⟩
  · have p1 : s174.regs.rsi = frame p := h.sp
    have p2 : s177.regs.rsi = frame p := h.sp
    have p3 : s180.regs.rsi = frame p := h.sp
    simpa only [observe,retryTrace,p1,p2,p3,slot,BitVec.add_zero] using path
  · rw [final];exact saved
  · rw [final];exact h.writes.trans (writes.weaken fun _ => Or.inr)
  · rw [arg_eq];exact h.sp
  · rw [final];exact packet
  · unfold arena;rw [final]
    exact keep_state writes e.geometry.stateValid fun _ st sp => e.geometry.stateApart _ st (stack_in sp)

end Quic.StreamAcked.X86_64
