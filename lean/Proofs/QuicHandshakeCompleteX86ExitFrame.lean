import Proofs.QuicHandshakeCompleteX86Control
import Proofs.QuicHandshakeCompleteGeometry

namespace Quic.HandshakeComplete.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.HeapFree.X86_64 (ambient preserved)

structure Returned (a : Invocation os) (s : Cpu) : Prop where
  pc : s.rip = (buffers a).ret
  result : s.regs.rax = 0
  sp : s.regs.rsp = a.initial.regs.rsp + 8
  live : s.ms = none
  other : ambient s = ambient a.initial
  regs : ∀ j, preserved j → s.regs.get j = a.initial.regs.get j
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

def returnTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 81,4,[]⟩,
   ⟨addr p.entry 85,1,[(.read,slot p 40,8)]⟩,
   ⟨addr p.entry 86,1,[(.read,slot p 48,8)]⟩,
   ⟨addr p.entry 87,1,[(.read,slot p 56,8)]⟩]

theorem return_run (e : Loaded l a) (h : Control a s)
    (pc : s.rip = addr (buffers a).entry 81)
    (value : s.regs.rax = 0) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s1 : Cpu := {s with
    regs := {s.regs with rsp := s.regs.rsp + 40}
    flags := Flags.add .q s.regs.rsp 40 s.flags
    rip := addr p.entry 85}
  let s2 : Cpu := {s1 with
    regs := {s1.regs with rsp := s1.regs.rsp + 8, rbp := s.mem.readSize .q s1.regs.rsp}
    rip := addr p.entry 86}
  let s3 : Cpu := {s2 with
    regs := {s2.regs with rsp := s2.regs.rsp + 8, rbx := s.mem.readSize .q s2.regs.rsp}
    rip := addr p.entry 87}
  let s4 : Cpu := {s3 with
    regs := {s3.regs with rsp := s3.regs.rsp + 8}
    rip := s.mem.readSize .q s3.regs.rsp}
  have image := h.image e
  have code := canonical_code e
  have sp1 : s1.regs.rsp = slot p 40 := by
    change s.regs.rsp + 40 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp2 : s2.regs.rsp = slot p 48 := by
    change s.regs.rsp + 40 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp3 : s3.regs.rsp = slot p 56 := by
    change s.regs.rsp + 40 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have returning : s3.mem.readSize .q s3.regs.rsp = p.ret := by
    rw [sp3]; exact h.saved.link
  have canonicalRet : canonical (s3.mem.readSize .q s3.regs.rsp) = true := by
    rw [returning,e.returning]
    exact e.canonicalReturn
  have reached : Steps p.entry (returnTrace p) s s4 := by
    have run :=
      scalarStep (s := s) 81 (by decide) image pc h.running code
        (fun bad => False.elim ((by decide : 81 ≠ 87) bad))
      (scalarStep (s := s1) 85 (by decide) image rfl h.running code
        (fun bad => False.elim ((by decide : 85 ≠ 87) bad))
      (scalarStep (s := s2) 86 (by decide) image rfl h.running code
        (fun bad => False.elim ((by decide : 86 ≠ 87) bad))
      (scalarStep (s := s3) 87 (by decide) image rfl h.running code
        (fun _ => canonicalRet) (.stop s4))))
    simpa only [returnTrace,observe,sp1,sp2,sp3] using run
  refine ⟨s4,reached,⟨returning,value,?_,h.running,h.fixed.1,?_,h.writes⟩,rfl⟩
  · change s3.regs.rsp + 8 = p.sp + 8
    rw [sp3]
    unfold slot frame
    bv_omega
  · intro j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · change s.mem.readSize .q s2.regs.rsp = _
      rw [sp2]
      exact h.saved.savedrbx
    · change s.mem.readSize .q s1.regs.rsp = _
      rw [sp1]
      exact h.saved.savedrbp
    · exact h.fixed.2.1
    · exact h.fixed.2.2.1
    · exact h.fixed.2.2.2.1
    · exact h.fixed.2.2.2.2

end Quic.HandshakeComplete.Machine.X86_64
