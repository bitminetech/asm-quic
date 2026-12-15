import Proofs.QuicStreamAckedX86Test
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
  [⟨addr p.entry 210,2,[]⟩,
   ⟨addr p.entry 212,4,[]⟩,
   ⟨addr p.entry 216,2,[(.read,slot p 40,8)]⟩,
   ⟨addr p.entry 218,2,[(.read,slot p 48,8)]⟩,
   ⟨addr p.entry 220,1,[(.read,slot p 56,8)]⟩,
   ⟨addr p.entry 221,1,[(.read,slot p 64,8)]⟩,
   ⟨addr p.entry 222,1,[(.read,slot p 72,8)]⟩]

theorem return_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (pc : s.rip = addr (buffers a).entry 210) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s210 := scalar p.entry s 210
  let s212 := scalar p.entry s210 212
  let s216 := scalar p.entry s212 216
  let s218 := scalar p.entry s216 218
  let s220 := scalar p.entry s218 220
  let s221 := scalar p.entry s220 221
  let s222 := scalar p.entry s221 222
  have image := h.image e
  have code := canonical_code e
  have sp212 : s212.regs.rsp = slot p 40 := by
    change s.regs.rsp + 40 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp216 : s216.regs.rsp = slot p 48 := by
    change s.regs.rsp + 40 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp218 : s218.regs.rsp = slot p 56 := by
    change s.regs.rsp + 40 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp220 : s220.regs.rsp = slot p 64 := by
    change s.regs.rsp + 40 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp221 : s221.regs.rsp = slot p 72 := by
    change s.regs.rsp + 40 + 8 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have returning : s221.mem.readSize .q s221.regs.rsp = p.ret := by
    rw [sp221]; exact h.saved.link
  have canonicalRet : canonical (s221.mem.readSize .q s221.regs.rsp) = true := by
    rw [returning,e.returning]
    exact e.canonicalReturn
  have reached : Steps p.entry (returnTrace p) s s222 := by
    have run :=
      scalarStep (s := s) 210 (by decide) image pc h.running code
        targets.add targets.advance targets.lost (by intro h; contradiction)
        (scalarStep (s := s210) 212 (by decide) image rfl h.running code
          targets.add targets.advance targets.lost (by intro h; contradiction)
          (scalarStep (s := s212) 216 (by decide) image rfl h.running code
            targets.add targets.advance targets.lost (by intro h; contradiction)
            (scalarStep (s := s216) 218 (by decide) image rfl h.running code
              targets.add targets.advance targets.lost (by intro h; contradiction)
              (scalarStep (s := s218) 220 (by decide) image rfl h.running code
                targets.add targets.advance targets.lost (by intro h; contradiction)
                (scalarStep (s := s220) 221 (by decide) image rfl h.running code
                  targets.add targets.advance targets.lost (by intro h; contradiction)
                  (scalarStep (s := s221) 222 (by decide) image rfl h.running code
                    targets.add targets.advance targets.lost (fun _ => canonicalRet) (.stop s222)))))))
    simpa only [returnTrace,observe,sp212,sp216,sp218,sp220,sp221] using run
  refine ⟨s222,reached,⟨returning,rfl,?_,h.running,h.fixed.1,?_,h.writes⟩,rfl⟩
  · change s221.regs.rsp + 8 = p.sp + 8
    rw [sp221]
    unfold slot frame
    bv_omega
  · intro j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · change s.mem.readSize .q s220.regs.rsp = _
      rw [sp220]
      exact h.saved.savedrbx
    · change s.mem.readSize .q s218.regs.rsp = _
      rw [sp218]
      exact h.saved.savedrbp
    · change s.mem.readSize .q s216.regs.rsp = _
      rw [sp216]
      exact h.saved.savedr12
    · change s.mem.readSize .q s212.regs.rsp = _
      rw [sp212]
      exact h.saved.savedr13
    · exact h.fixed.2.1
    · exact h.fixed.2.2

end Quic.StreamAcked.X86_64
