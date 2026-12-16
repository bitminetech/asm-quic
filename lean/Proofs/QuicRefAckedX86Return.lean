import Proofs.QuicRefAckedX86Control
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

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
  [⟨addr p.entry 115,2,[]⟩,
   ⟨addr p.entry 117,4,[]⟩,
   ⟨addr p.entry 121,1,[(.read,slot p 40,8)]⟩,
   ⟨addr p.entry 122,1,[(.read,slot p 48,8)]⟩,
   ⟨addr p.entry 123,1,[(.read,slot p 56,8)]⟩]

theorem return_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (pc : s.rip = addr (buffers a).entry 115) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s115 := scalar p.entry s 115
  let s117 := scalar p.entry s115 117
  let s121 := scalar p.entry s117 121
  let s122 := scalar p.entry s121 122
  let s123 := scalar p.entry s122 123
  have image := h.image e
  have code := canonical_code e
  have sp117 : s117.regs.rsp = slot p 40 := by
    change s.regs.rsp + 40 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp121 : s121.regs.rsp = slot p 48 := by
    change s.regs.rsp + 40 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp122 : s122.regs.rsp = slot p 56 := by
    change s.regs.rsp + 40 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have returning : s122.mem.readSize .q s122.regs.rsp = p.ret := by
    rw [sp122]; exact h.saved.link
  have canonicalRet : canonical (s122.mem.readSize .q s122.regs.rsp) = true := by
    rw [returning,e.returning]
    exact e.canonicalReturn
  have reached : Steps p.entry (returnTrace p) s s123 := by
    have run :=
      scalarStep (s := s) 115 (by decide) image pc h.running code
        targets.lookup targets.stream targets.reset (by intro h; contradiction)
        (scalarStep (s := s115) 117 (by decide) image rfl h.running code
          targets.lookup targets.stream targets.reset (by intro h; contradiction)
              (scalarStep (s := s117) 121 (by decide) image rfl h.running code
                targets.lookup targets.stream targets.reset (by intro h; contradiction)
                (scalarStep (s := s121) 122 (by decide) image rfl h.running code
                  targets.lookup targets.stream targets.reset (by intro h; contradiction)
                  (scalarStep (s := s122) 123 (by decide) image rfl h.running code
                    targets.lookup targets.stream targets.reset (fun _ => canonicalRet) (.stop s123)))))
    simpa only [returnTrace,observe,sp117,sp121,sp122] using run
  refine ⟨s123,reached,⟨returning,rfl,?_,h.running,h.fixed.1,?_,h.writes⟩,rfl⟩
  · change s122.regs.rsp + 8 = p.sp + 8
    rw [sp122]
    unfold slot frame
    bv_omega
  · intro j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · change s.mem.readSize .q s121.regs.rsp = _
      rw [sp121]
      exact h.saved.savedrbx
    · change s.mem.readSize .q s117.regs.rsp = _
      rw [sp117]
      exact h.saved.savedrbp
    · exact h.fixed.2.1
    · exact h.fixed.2.2.1
    · exact h.fixed.2.2.2.1
    · exact h.fixed.2.2.2.2

end Quic.RefAcked.X86_64
