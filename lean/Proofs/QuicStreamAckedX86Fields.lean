import Proofs.QuicStreamAckedX86Read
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


def fieldTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 10,5,[(.write,slot p 32,8)]⟩, ⟨addr p.entry 15,3,[(.read,p.request,8)]⟩,
   ⟨addr p.entry 18,5,[(.write,slot p 24,8)]⟩, ⟨addr p.entry 23,4,[]⟩,
   ⟨addr p.entry 27,4,[(.read,p.request+8,8)]⟩, ⟨addr p.entry 31,4,[(.read,p.request+16,8)]⟩,
   ⟨addr p.entry 35,3,[]⟩]

theorem field_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (fieldTrace (buffers a)) s t ∧ Fields a t := by
  let p := buffers a
  let s10 := scalar p.entry s 10
  let s15 := scalar p.entry s10 15
  let s18 := scalar p.entry s15 18
  let s23 := scalar p.entry s18 23
  let s27 := scalar p.entry s23 27
  let s31 := scalar p.entry s27 31
  let s35 := scalar p.entry s31 35
  have code := canonical_code e
  have fetch := stack_image e h.writes
  have m10 : s10.mem = s.mem.writeSize .q (slot p 32) p.state := by
    change s.mem.writeSize .q (s.regs.rsp + 32) s.regs.rdi = _
    rw [h.sp,h.state]
    rfl
  have w10 : MemoryFrame (p.stackWrite os.profile).Contains a.initial.mem s10.mem := by
    rw [m10]
    exact h.writes.trans (stack_word e.geometry 32 (by decide) _ _)
  have k : s10.mem.readSize .q s.regs.rsi = key a := by
    rw [h.arg]
    exact (request_words e w10).r0
  have m18 : s18.mem = s10.mem.writeSize .q (slot p 24) (key a) := by
    change s10.mem.writeSize .q (s.regs.rsp + 24) (s10.mem.readSize .q s.regs.rsi) = _
    rw [h.sp,k]
    rfl
  have w18 : MemoryFrame (p.stackWrite os.profile).Contains a.initial.mem s18.mem := by
    rw [m18]
    exact w10.trans (stack_word e.geometry 24 (by decide) _ _)
  have fetch10 := stack_image e w10
  have fetch18 := stack_image e w18
  have reads := request_words e w18
  have path : Steps p.entry (fieldTrace p) s s35 := by
    have run :=
      scalarStep (s := s) 10 (by decide) fetch h.pc h.running code
        targets.add targets.advance targets.lost (by intro h; contradiction)
        (scalarStep (s := s10) 15 (by decide) fetch10 rfl h.running code
          targets.add targets.advance targets.lost (by intro h; contradiction)
          (scalarStep (s := s15) 18 (by decide) fetch10 rfl h.running code
            targets.add targets.advance targets.lost (by intro h; contradiction)
            (scalarStep (s := s18) 23 (by decide) fetch18 rfl h.running code
              targets.add targets.advance targets.lost (by intro h; contradiction)
              (scalarStep (s := s23) 27 (by decide) fetch18 rfl h.running code
                targets.add targets.advance targets.lost (by intro h; contradiction)
                (scalarStep (s := s27) 31 (by decide) fetch18 rfl h.running code
                  targets.add targets.advance targets.lost (by intro h; contradiction)
                  (scalarStep (s := s31) 35 (by decide) fetch18 rfl h.running code
                    targets.add targets.advance targets.lost (by intro h; contradiction) (.stop s35)))))))
    have a10 : s10.regs.rsi = p.request := h.arg
    have a23 : s23.regs.rsi = p.request := h.arg
    have a27 : s27.regs.rsi = p.request := h.arg
    have sp : s15.regs.rsp = frame p := h.sp
    simpa only [observe,a10,a23,a27,sp,h.sp,fieldTrace] using run
  refine ⟨s35,path,rfl,h.running,h.sp,?_,?_,?_,h.arg,?_,?_,w18⟩
  · change s.regs.rdi + s10.mem.readSize .q s.regs.rsi = _
    rw [h.state,k]; rfl
  · change s18.mem.readSize .q (s.regs.rsi + 8) = _
    rw [h.arg]; exact reads.r8
  · change s18.mem.readSize .q (s.regs.rsi + 16) + s18.mem.readSize .q (s.regs.rsi + 8) = _
    rw [h.arg,reads.r16,reads.r8,BitVec.add_comm]; rfl
  · exact h.fixed
  · change Saved p a.initial (key a) s18.mem
    rw [m18,m10]
    exact save_offset e.geometry h.spills _

end Quic.StreamAcked.X86_64
