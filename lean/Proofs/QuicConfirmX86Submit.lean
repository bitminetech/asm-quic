import Proofs.QuicConfirmX86Point
import Proofs.QuicConfirmX86DiscardEffect

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

structure Submitted (a : Invocation os) (s : Cpu) : Prop extends DiscardArgs a s where
  firstWord : getLocal (buffers a) s.mem 0 = conn a
  secondWord : getLocal (buffers a) s.mem 8 = 1
  view : View (buffers a) (arena a s) (confirm (arena a a.initial) (index a))
  connPtr : s.regs.rbx = connection a
  savedBase : s.regs.rbp = (buffers a).state

def submitTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 20,3,[(.read,p.request,8)]⟩,
   ⟨addr p.entry 23,4,[(.write,frame p,8)]⟩,
   ⟨addr p.entry 27,9,[(.write,frame p + 8,8)]⟩,
   ⟨addr p.entry 36,3,[]⟩,
   callEvent p .discard]

theorem submit_run (e : Loaded l a) (targets : ∀ k, canonical (childEntry (buffers a) k) = true) (h : Pointed a s) :
    ∃ t, Steps (buffers a).entry (submitTrace (buffers a)) s t ∧ Submitted a t := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u1 := scalar p.entry s 20
  let u2 := scalar p.entry u1 23
  let u3 := scalar p.entry u2 27
  let t := scalar p.entry u3 36
  have raw : s.mem.readSize .q s.regs.rsi = conn a := by
    rw [h.request,h.writes.read64]
    · apply BitVec.eq_of_toNat_eq
      rw [show conn a = RangesAdd.readWord (bytes a.initial.mem) p.request.toNat from rfl,
        StreamAdvance.wordNat]
      exact (Quic.HeapFree.X86_64.le64 a.initial.mem (buffers a).request e.geometry.inputValid).symm
    · intro i hi wr
      have cover : inside (buffers a).input (buffers a).request 8 := ⟨Nat.le_refl _,Nat.le_refl _⟩
      have inside := offset_in e.geometry.inputValid cover hi
      exact wr.elim (fun r => e.geometry.argumentsApart _ r inside) (fun w => e.geometry.inputApart _ inside (stack_in w))
  have mem1 : u2.mem = putLocal p s.mem 0 (conn a) := by
    change s.mem.writeSize .q s.regs.rsp (s.mem.readSize .q s.regs.rsi) = _
    rw [raw,h.sp];simp [putLocal,localWord,slot,p]
  have mem2 : t.mem = putLocal p u2.mem 8 1 := by
    change u2.mem.writeSize .q (s.regs.rsp+8) 1 = _
    rw [h.sp]; rfl
  obtain ⟨c,v,one⟩ := Control.localStore e h.toControl h.view 0 (by decide) (conn a) mem1 h.running h.sp h.fixed
  obtain ⟨ctrl,final,two⟩ := Control.localStore e c v 8 (by decide) 1 mem2 h.running h.sp h.fixed
  have first : getLocal p t.mem 0 = conn a := by
    rw [mem2,local_keep e.geometry _ 8 0 (by decide) (by decide) (by decide)]
    exact one
  have path := scalarStep (s := s) 20 (by decide) image h.pc h.running code (by intro bad; contradiction)
    (scalarStep (s := u1) 23 (by decide) image rfl h.running code (by intro bad; contradiction)
    (scalarStep (s := u2) 27 (by decide) (c.image e) rfl h.running code (by intro bad; contradiction)
    (scalarStep (s := u3) 36 (by decide) (ctrl.image e) rfl h.running code (by intro bad; contradiction)
    (.stop t))))
  obtain ⟨go,arrived,view⟩ := launch_site e targets ctrl .discard rfl
  refine ⟨launch p .discard t,?_,⟨arrived,h.base,?_⟩,?_,?_,View.trans view final,h.connPtr,h.savedBase⟩
  · have sp1 : u1.regs.rsp = frame p := h.sp
    have sp2 : u2.regs.rsp = frame p := h.sp
    simpa only [submitTrace,observe,h.request,sp1,sp2,List.cons_append,List.nil_append] using path.append go
  · change s.regs.rsp = _
    rw [h.sp,local_arg];simp [localWord,slot]
  · exact (pushed_keep p t.mem (linkPC p .discard) (i := 0) (by decide)).trans first
  · exact (pushed_keep p t.mem (linkPC p .discard) (i := 8) (by decide)).trans two

end Quic.Confirm.Machine.X86_64
