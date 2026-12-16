import Proofs.QuicConfirmARM64Point
import Proofs.QuicConfirmARM64DiscardEffect

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

structure Submitted (a : Invocation os) (s : State) : Prop extends DiscardArgs a s where
  firstWord : getLocal (buffers a) s.mem 0 = conn a
  secondWord : getLocal (buffers a) s.mem 8 = 1
  view : View (buffers a) (arena a s) (confirm (arena a a.initial) (index a))
  connPtr : reg s 19 = connection a
  savedBase : reg s 27 = (buffers a).state

def submitTrace (p : Buffers) : List Event :=
  [⟨p.entry+52,4,[]⟩,
   ⟨p.entry+56,4,[]⟩,
   ⟨p.entry+60,4,[(.write,localWord p 0,16)]⟩,
   ⟨p.entry+64,4,[]⟩,
   callEvent p .discard]

theorem submit_run (e : Loaded l a) (h : Pointed a s) :
    ∃ t, Steps (buffers a).entry (submitTrace (buffers a)) s t ∧ Submitted a t := by
  let p := buffers a
  have image := h.image e
  let u1 := scalar s 13
  have pcu1 : u1.pc = p.entry + 56 := by
    change s.pc + 4 = _
    have before : s.pc = p.entry + 52 := h.pc
    rw [before,BitVec.add_assoc]; rfl
  let u2 := scalar u1 14
  have pcu2 : u2.pc = p.entry + 60 := by
    change u1.pc + 4 = _
    have before : u1.pc = p.entry + 56 := pcu1
    rw [before,BitVec.add_assoc]; rfl
  let u3 := scalar u2 15
  have pcu3 : u3.pc = p.entry + 64 := by
    change u2.pc + 4 = _
    have before : u2.pc = p.entry + 60 := pcu2
    rw [before,BitVec.add_assoc]; rfl
  let t := scalar u3 16
  have pct : t.pc = p.entry + 68 := by
    change u3.pc + 4 = _
    have before : u3.pc = p.entry + 64 := pcu3
    rw [before,BitVec.add_assoc]; rfl
  have grant : Grant u2 15 := by
    have align := e.geometry.frame_align (by cases os <;> exact e.stackAligned)
    rw [frame_base] at align
    change s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true ∧ s.mem.canWrite ((s.sp + 96) + 8) 8 = true
    refine ⟨spAligned_of_mod s (h.sp.symm ▸ align),?_⟩
    rw [h.sp,h.writes.writeable,h.writes.writeable,BitVec.add_assoc]
    exact ⟨e.writable _ _ (.inr (stack_room e.geometry 96 8 (by decide) (by decide))),
      e.writable _ _ (.inr (stack_room e.geometry 104 8 (by decide) (by decide)))⟩
  have raw : reg s 19 - reg s 0 = conn a := by
    rw [h.connPtr,h.base]
    change ((buffers a).state + conn a) - (buffers a).state = _
    bv_omega
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 9 (reg s 19 - reg s 0)).write 10 (1)).write 1 (s.sp+96)).read j = _
    have n1 : j ≠ 1#5 := by bv_omega
    have n9 : j ≠ 9#5 := by bv_omega
    have n10 : j ≠ 10#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n1,n9,n10]
  have mem : t.mem = putLocal p (putLocal p s.mem 0 (conn a)) 8 1 := by
    change (s.mem.write64 (s.sp + 96) (reg s 19 - reg s 0)).write64 ((s.sp + 96) + 8) 1 = _
    rw [h.sp,raw,BitVec.add_assoc];rfl
  have arg : reg t 1 = p.arg os.profile := by
    change s.sp + 96 = _
    rw [h.sp,local_arg];rfl
  have stack := local_frame e.geometry s.mem 0 (by decide) (conn a)
  have keep := local_frame e.geometry (putLocal p s.mem 0 (conn a)) 8 (by decide) 1
  have writes := stack.trans keep
  have saved := (h.saved.put e.geometry 0 (by decide) (conn a)).put e.geometry 8 (by decide) 1
  rw [← mem] at writes saved
  have ctrl : Control a t := ⟨h.running,h.sp,fixed,saved,h.writes.trans (writes.weaken fun _ => Or.inr)⟩
  have first : getLocal p t.mem 0 = conn a := by
    rw [mem,local_keep e.geometry _ 8 0 (by decide) (by decide) (by decide),local_written e.geometry _ _ (by decide)]
  have second : getLocal p t.mem 8 = 1 := by
    rw [mem,local_written e.geometry _ _ (by decide)]
  have v := View.trans (keep_state writes e.geometry.stateValid fun _ st sp => e.geometry.stateApart _ st (stack_in sp)) h.view
  have path := scalarStep (s := s) ⟨13,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u1) ⟨14,by decide⟩ image h.running pcu1 trivial
    (scalarStep (s := u2) ⟨15,by decide⟩ image h.running pcu2 grant
    (scalarStep (s := u3) ⟨16,by decide⟩ (ctrl.image e) h.running pcu3 trivial
    (.stop t))))
  obtain ⟨go,arrived,view⟩ := launch_site e ctrl .discard pct
  refine ⟨launch p .discard t,?_,⟨arrived,h.base,arg⟩,first,second,View.trans view v,h.connPtr,h.savedBase⟩
  have wp : u2.sp = frame p := h.sp
  simpa only [submitTrace,observe,p,wp,localWord,slot,List.cons_append,List.nil_append] using path.append go

end Quic.Confirm.Machine.ARM64
