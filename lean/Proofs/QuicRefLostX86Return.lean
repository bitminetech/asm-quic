import Proofs.QuicRefLostX86Control
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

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
  [⟨addr p.entry 282,2,[]⟩,
   ⟨addr p.entry 284,4,[]⟩,
   ⟨addr p.entry 288,2,[(.read,slot p 40,8)]⟩,
   ⟨addr p.entry 290,2,[(.read,slot p 48,8)]⟩,
   ⟨addr p.entry 292,1,[(.read,slot p 56,8)]⟩,
   ⟨addr p.entry 293,1,[(.read,slot p 64,8)]⟩,
   ⟨addr p.entry 294,1,[(.read,slot p 72,8)]⟩]

theorem return_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (pc : s.rip = addr (buffers a).entry 282) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s282 := scalar p.entry s 282
  let s284 := scalar p.entry s282 284
  let s288 := scalar p.entry s284 288
  let s290 := scalar p.entry s288 290
  let s292 := scalar p.entry s290 292
  let s293 := scalar p.entry s292 293
  let s294 := scalar p.entry s293 294
  have image := h.image e
  have code := canonical_code e
  have sp284 : s284.regs.rsp = slot p 40 := by
    change s.regs.rsp + 40 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp288 : s288.regs.rsp = slot p 48 := by
    change s.regs.rsp + 40 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp290 : s290.regs.rsp = slot p 56 := by
    change s.regs.rsp + 40 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp292 : s292.regs.rsp = slot p 64 := by
    change s.regs.rsp + 40 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp293 : s293.regs.rsp = slot p 72 := by
    change s.regs.rsp + 40 + 8 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have returning : s293.mem.readSize .q s293.regs.rsp = p.ret := by
    rw [sp293]; exact h.saved.link
  have canonicalRet : canonical (s293.mem.readSize .q s293.regs.rsp) = true := by
    rw [returning,e.returning]
    exact e.canonicalReturn
  have reached : Steps p.entry (returnTrace p) s s294 := by
    have run :=
      scalarStep (s := s) 282 (by decide) image pc h.running code
        targets.space targets.lookup targets.stream (by intro h; contradiction)
        (scalarStep (s := s282) 284 (by decide) image rfl h.running code
          targets.space targets.lookup targets.stream (by intro h; contradiction)
          (scalarStep (s := s284) 288 (by decide) image rfl h.running code
            targets.space targets.lookup targets.stream (by intro h; contradiction)
            (scalarStep (s := s288) 290 (by decide) image rfl h.running code
              targets.space targets.lookup targets.stream (by intro h; contradiction)
              (scalarStep (s := s290) 292 (by decide) image rfl h.running code
                targets.space targets.lookup targets.stream (by intro h; contradiction)
                (scalarStep (s := s292) 293 (by decide) image rfl h.running code
                  targets.space targets.lookup targets.stream (by intro h; contradiction)
                  (scalarStep (s := s293) 294 (by decide) image rfl h.running code
                    targets.space targets.lookup targets.stream (fun _ => canonicalRet) (.stop s294)))))))
    simpa only [returnTrace,observe,sp284,sp288,sp290,sp292,sp293] using run
  refine ⟨s294,reached,⟨returning,rfl,?_,h.running,h.fixed.1,?_,h.writes⟩,rfl⟩
  · change s293.regs.rsp + 8 = p.sp + 8
    rw [sp293]
    unfold slot frame
    bv_omega
  · intro j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · change s.mem.readSize .q s292.regs.rsp = _
      rw [sp292]
      exact h.saved.savedrbx
    · change s.mem.readSize .q s290.regs.rsp = _
      rw [sp290]
      exact h.saved.savedrbp
    · change s.mem.readSize .q s288.regs.rsp = _
      rw [sp288]
      exact h.saved.savedr12
    · change s.mem.readSize .q s284.regs.rsp = _
      rw [sp284]
      exact h.saved.savedr13
    · exact h.fixed.2.1
    · exact h.fixed.2.2

end Quic.RefLost.X86_64
