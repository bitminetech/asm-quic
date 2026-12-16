import Proofs.QuicRecordGoneX86Control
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

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.HeapFree.X86_64 (ambient preserved)

structure Returned (a : Invocation os) (s : Cpu) : Prop where
  pc : s.rip = (buffers a).ret
  zero : s.regs.rax = 0
  sp : s.regs.rsp = a.initial.regs.rsp + 8
  live : s.ms = none
  other : ambient s = ambient a.initial
  regs : ∀ j, preserved j → s.regs.get j = a.initial.regs.get j
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

def returnTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 246,2,[]⟩,
   ⟨addr p.entry 248,4,[]⟩,
   ⟨addr p.entry 252,2,[(.read,slot p 72,8)]⟩,
   ⟨addr p.entry 254,2,[(.read,slot p 80,8)]⟩,
   ⟨addr p.entry 256,2,[(.read,slot p 88,8)]⟩,
   ⟨addr p.entry 258,2,[(.read,slot p 96,8)]⟩,
   ⟨addr p.entry 260,1,[(.read,slot p 104,8)]⟩,
   ⟨addr p.entry 261,1,[(.read,slot p 112,8)]⟩,
   ⟨addr p.entry 262,1,[(.read,slot p 120,8)]⟩]

theorem return_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (pc : s.rip = addr (buffers a).entry 246) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s246 := scalar p.entry s 246
  let s248 := scalar p.entry s246 248
  let s252 := scalar p.entry s248 252
  let s254 := scalar p.entry s252 254
  let s256 := scalar p.entry s254 256
  let s258 := scalar p.entry s256 258
  let s260 := scalar p.entry s258 260
  let s261 := scalar p.entry s260 261
  let s262 := scalar p.entry s261 262
  have image := h.image e
  have code := canonical_code e
  have sp248 : s248.regs.rsp = slot p 72 := by
    change s.regs.rsp + 72 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp252 : s252.regs.rsp = slot p 80 := by
    change s.regs.rsp + 72 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp254 : s254.regs.rsp = slot p 88 := by
    change s.regs.rsp + 72 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp256 : s256.regs.rsp = slot p 96 := by
    change s.regs.rsp + 72 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp258 : s258.regs.rsp = slot p 104 := by
    change s.regs.rsp + 72 + 8 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp260 : s260.regs.rsp = slot p 112 := by
    change s.regs.rsp + 72 + 8 + 8 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp261 : s261.regs.rsp = slot p 120 := by
    change s.regs.rsp + 72 + 8 + 8 + 8 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have returning : s261.mem.readSize .q s261.regs.rsp = p.ret := by
    rw [sp261]; exact h.saved.link
  have canonicalRet : canonical (s261.mem.readSize .q s261.regs.rsp) = true := by
    rw [returning,e.returning]
    exact e.canonicalReturn
  have reached : Steps p.entry (returnTrace p) s s262 := by
    have run :=
      scalarStep (s := s) 246 (by decide) image pc h.running code
        targets.space targets.ack targets.loss (by intro h; contradiction)
      (scalarStep (s := s246) 248 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (by intro h; contradiction)
      (scalarStep (s := s248) 252 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (by intro h; contradiction)
      (scalarStep (s := s252) 254 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (by intro h; contradiction)
      (scalarStep (s := s254) 256 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (by intro h; contradiction)
      (scalarStep (s := s256) 258 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (by intro h; contradiction)
      (scalarStep (s := s258) 260 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (by intro h; contradiction)
      (scalarStep (s := s260) 261 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (by intro h; contradiction)
      (scalarStep (s := s261) 262 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (fun _ => canonicalRet) (.stop s262)))))))))
    simpa only [returnTrace,observe,sp248,sp252,sp254,sp256,sp258,sp260,sp261] using run
  refine ⟨s262,reached,⟨returning,rfl,?_,h.running,h.fixed,?_,h.writes⟩,rfl⟩
  · change s261.regs.rsp + 8 = p.sp + 8
    rw [sp261]
    unfold slot frame
    bv_omega
  · intro j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · change s.mem.readSize .q s260.regs.rsp = _
      rw [sp260]
      exact h.saved.savedrbx
    · change s.mem.readSize .q s258.regs.rsp = _
      rw [sp258]
      exact h.saved.savedrbp
    · change s.mem.readSize .q s256.regs.rsp = _
      rw [sp256]
      exact h.saved.savedr12
    · change s.mem.readSize .q s254.regs.rsp = _
      rw [sp254]
      exact h.saved.savedr13
    · change s.mem.readSize .q s252.regs.rsp = _
      rw [sp252]
      exact h.saved.savedr14
    · change s.mem.readSize .q s248.regs.rsp = _
      rw [sp248]
      exact h.saved.savedr15

end Quic.RecordGone.X86_64