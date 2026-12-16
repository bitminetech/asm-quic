import Proofs.QuicRecordGoneX86LossRead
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


def lossTrace (p : Buffers) (pr : Profile) (r : Address) : List Event :=
  [⟨addr p.entry 216,4,[(.write,p.arg pr+8,8)]⟩,
   ⟨addr p.entry 220,4,[(.read,r+18,1)]⟩,⟨addr p.entry 224,4,[(.write,p.arg pr+16,8)]⟩]

theorem loss_finish (e : Loaded l a) (targets : Targets (buffers a)) {i : Nat}
    (h : Prepared a s i 220) (second : getLocal (buffers a) s.mem 8 = conn a)
    (mode : (req a).acknowledged = false) (res : Resident a.input) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s)) :
    ∃ t, Steps (buffers a).entry ((lossTrace (buffers a) os.profile (recordPtr a)).drop 1) s t ∧
      LossArgs a t i ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let v := scalar p.entry s 220
  let t := scalar p.entry v 224
  have path := scalarStep (s := s) 220 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 220 ≠ 262) h))
    (scalarStep (s := v) 224 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 224 ≠ 262) h)) (.stop t))
  have ptr : s.regs.rbp = recordPtr a := h.recPtr
  have arg : v.regs.rsi = p.arg os.profile := h.requestArg
  have val : v.regs.rax = pn a := by
    change s.mem.readSize .b (s.regs.rbp + 18) &&& 255 = _
    rw [ptr]
    exact loss_byte e mode res prev
  have mem' : t.mem = putLocal p s.mem 16 (pn a) := by
    change s.mem.writeSize .q (v.regs.rsi + 16) v.regs.rax = _
    rw [arg,slot16,val];rfl
  obtain ⟨ht,vt,third⟩ := Control.localStore (t := t) (m := arena a s) e h.toControl (fun _ _ => rfl) 16 (by decide) (pn a)
    mem' h.running h.sp h.fixed
  have first : getLocal p t.mem 0 = offsetWord a i := by
    rw [mem',local_keep e.geometry _ 16 0 (by decide) (by decide) (by decide)]
    exact h.first
  refine ⟨t,?_,⟨⟨⟨ht,rfl,h.base,h.recPtr,h.connPtr,h.ack,first,?_⟩,h.stateArg,arg,first⟩,?_,third⟩,vt⟩
  · simpa only [List.drop_succ_cons,List.drop_zero,lossTrace,observe,ptr,h.requestArg,arg] using path
  · change getCount p t.mem = _
    rw [mem',count_keep e.geometry _ 16 (by decide)]
    exact h.remaining
  · rw [mem',local_keep e.geometry _ 16 8 (by decide) (by decide) (by decide)]
    exact second

theorem loss_run (e : Loaded l a) (targets : Targets (buffers a)) {i : Nat}
    (h : Prepared a s i 216)
    (mode : (req a).acknowledged = false) (res : Resident a.input) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s)) :
    ∃ t, Steps (buffers a).entry (lossTrace (buffers a) os.profile (recordPtr a)) s t ∧
      LossArgs a t i ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 216
  have path := scalarStep (s := s) 216 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 216 ≠ 262) h)) (.stop u)
  have mem : u.mem = putLocal p s.mem 8 (conn a) := by
    change s.mem.writeSize .q (s.regs.rsi + 8) s.regs.rbx = _
    rw [h.requestArg,slot8,h.connPtr];rfl
  obtain ⟨hu,vu,second⟩ := Control.localStore (t := u) (m := arena a s) e h.toControl
    (fun _ _ => rfl) 8 (by decide) (conn a) mem h.running h.sp h.fixed
  have first : getLocal p u.mem 0 = offsetWord a i := by
    rw [mem,local_keep e.geometry _ 8 0 (by decide) (by decide) (by decide)]
    exact h.first
  have count : getCount p u.mem = left a i := by
    rw [mem,count_keep e.geometry _ 8 (by decide)]
    exact h.remaining
  have next : Prepared a u i 220 :=
    ⟨⟨hu,rfl,h.base,h.recPtr,h.connPtr,h.ack,first,count⟩,h.stateArg,h.requestArg,first⟩
  obtain ⟨t,tail,done,vt⟩ := loss_finish e targets next second mode res (fresh_view vu prev)
  have lead : Steps p.entry [⟨addr p.entry 216,4,[(.write,p.arg os.profile+8,8)]⟩] s u := by
    simpa only [observe,h.requestArg] using path
  exact ⟨t,lead.append tail,done,vt.trans vu⟩

end Quic.RecordGone.X86_64