import Proofs.QuicRecordGoneX86Cursor
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def putCount (p : Buffers) (m : Mem) (v : Address) := m.writeSize .q (frame p + 8) v
def getCount (p : Buffers) (m : Mem) := m.readSize .q (frame p + 8)

theorem Spills.putCount (h : Spills p s m) (g : Geometry os.profile p) (v : Address) : Spills p s (Quic.RecordGone.X86_64.putCount p m v) := by
  have keep (j : Nat) (hj : 72 ≤ j ∧ j+8 ≤ 128) :
      (Quic.RecordGone.X86_64.putCount p m v).readSize .q (slot p j) = m.readSize .q (slot p j) :=
    stack_keep g m j 8 (by omega) (by omega) (by omega) v
  exact ⟨(keep 112 (by decide)).trans h.savedrbx,
    (keep 104 (by decide)).trans h.savedrbp,
    (keep 96 (by decide)).trans h.savedr12,
    (keep 88 (by decide)).trans h.savedr13,
    (keep 80 (by decide)).trans h.savedr14,
    (keep 72 (by decide)).trans h.savedr15,
    (keep 120 (by decide)).trans h.link⟩

theorem count_written (g : Geometry os.profile p) (m : Mem) (v : Address) :
    getCount p (putCount p m v) = v :=
  stack_written g m 8 (by decide) v

theorem count_keep (g : Geometry os.profile p) (m : Mem) (i : Nat)
    (fit : i+8 ≤ 32) (v : Address) :
    getCount p (putLocal p m i v) = getCount p m :=
  stack_keep g m 8 (32+i) (by decide) (by omega) (by omega) v

theorem word_keep (g : Geometry os.profile p) (m : Mem) (v : Address) :
    getLocal p (putCount p m v) 0 = getLocal p m 0 :=
  stack_keep g m 32 8 (by decide) (by decide) (by decide) v

theorem count_store (e : Loaded l a) (h : Control a s) (v : Address)
    (mem : t.mem = putCount (buffers a) s.mem v) (live : t.ms = none)
    (sp : t.regs.rsp = frame (buffers a)) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) (arena a s) ∧
    getCount (buffers a) t.mem = v := by
  have stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains s.mem
      (putCount (buffers a) s.mem v) := stack_word e.geometry 8 (by decide) s.mem v
  have saves := h.saved.putCount e.geometry v
  have read := count_written e.geometry s.mem v
  rw [← mem] at stack saves read
  refine ⟨⟨live,sp,fixed,saves,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,?_,read⟩
  exact keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)

def numberSetup (p : Buffers) : List Event :=
  [⟨addr p.entry 156,3,[]⟩,⟨addr p.entry 159,4,[]⟩,⟨addr p.entry 163,5,[]⟩,
   ⟨addr p.entry 168,5,[(.write,frame p+8,8)]⟩]

def offsetSetup (p : Buffers) : List Event :=
  [⟨addr p.entry 173,4,[]⟩,⟨addr p.entry 177,3,[]⟩,
   ⟨addr p.entry 180,5,[(.write,frame p+32,8)]⟩,⟨addr p.entry 185,3,[]⟩]

def initTrace (p : Buffers) := numberSetup p ++ offsetSetup p

theorem number_setup (e : Loaded l a) (targets : Targets (buffers a)) (h : Accounted a s) :
    ∃ t, Steps (buffers a).entry (numberSetup (buffers a)) s t ∧
      Ledger a t 173 (account (arena a a.initial) (req a)) ∧
      getCount (buffers a) t.mem = left a 0 := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 156
  let v := scalar p.entry u 159
  let w := scalar p.entry v 163
  let y := scalar p.entry w 168
  have path := scalarStep (s := s) 156 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 156 ≠ 262) h))
    (scalarStep (s := u) 159 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 159 ≠ 262) h))
      (scalarStep (s := v) 163 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 163 ≠ 262) h))
        (scalarStep (s := w) 168 (by decide) image rfl h.running code
          targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 168 ≠ 262) h)) (.stop y))))
  have sp : w.regs.rsp = frame p := h.sp
  have value : w.regs.rax = left a 0 := by
    change (s.regs.r13 >>> (32 : Nat)) &&& 255 = _
    rw [h.detail,left_init]
  have mem : y.mem = putCount p s.mem (left a 0) := by
    change s.mem.writeSize .q (w.regs.rsp + 8) w.regs.rax = _
    rw [sp,value];rfl
  obtain ⟨hy,vy,rd⟩ := count_store (t := y) e h.toControl _ mem h.running h.sp h.fixed
  refine ⟨y,?_,⟨hy,rfl,h.base,h.recPtr,h.connPtr,h.ack,h.detail,vy.trans h.view⟩,rd⟩
  simpa only [numberSetup,observe,sp] using path

theorem offset_setup (e : Loaded l a) (targets : Targets (buffers a))
    (h : Ledger a s 173 (account (arena a a.initial) (req a)))
    (count : getCount (buffers a) s.mem = left a 0) :
    ∃ t, Steps (buffers a).entry (offsetSetup (buffers a)) s t ∧ Cursor a t 0 188 ∧
      View (buffers a) (arena a t) (account (arena a a.initial) (req a)) := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 173
  let v := scalar p.entry u 177
  let w := scalar p.entry v 180
  have path := scalarStep (s := s) 173 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 173 ≠ 262) h))
    (scalarStep (s := u) 177 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 177 ≠ 262) h))
      (scalarStep (s := v) 180 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 180 ≠ 262) h)) (.stop w)))
  have sp : v.regs.rsp = frame p := h.sp
  have value : v.regs.rax = offsetWord a 0 := by
    change s.regs.rbp + 24 - s.regs.r15 = _
    rw [h.recPtr,h.base,ptr_init,framePtr];bv_omega
  have mem : w.mem = putLocal p s.mem 0 (offsetWord a 0) := by
    change s.mem.writeSize .q (v.regs.rsp + 32) v.regs.rax = _
    rw [sp,value];rfl
  obtain ⟨hw,vw,rd⟩ := Control.localStore (t := w) e h.toControl h.view 0 (by decide)
    (offsetWord a 0) mem h.running h.sp h.fixed
  let t := scalar p.entry w 185
  have last := scalarStep (s := w) 185 (by decide) (hw.image e) rfl hw.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 185 ≠ 262) h)) (.stop t)
  have cn : t.regs.rbx = conn a := by
    change s.regs.rbx - s.regs.r15 = _
    rw [h.connPtr,h.base]
    change (buffers a).state + conn a - (buffers a).state = _
    bv_omega
  have kept : getCount p w.mem = left a 0 := by
    rw [mem,count_keep e.geometry s.mem 0 (by decide)]
    exact count
  refine ⟨t,?_,⟨⟨hw.running,hw.sp,hw.fixed,hw.saved,hw.writes⟩,rfl,h.base,h.recPtr,
    cn,h.ack,rd,kept⟩,vw⟩
  simpa only [offsetSetup,observe,sp,List.cons_append,List.nil_append] using path.append last

theorem init_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Accounted a s) :
    ∃ t, Steps (buffers a).entry (initTrace (buffers a)) s t ∧ Cursor a t 0 188 ∧
      View (buffers a) (arena a t) (account (arena a a.initial) (req a)) := by
  obtain ⟨u,path,hu,slot⟩ := number_setup e targets h
  obtain ⟨t,next,ht,v⟩ := offset_setup e targets hu slot
  exact ⟨t,path.append next,ht,v⟩

end Quic.RecordGone.X86_64