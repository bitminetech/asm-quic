import Proofs.QuicHandshakeCompleteARM64Test

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

structure Selected (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s 72
  base : reg s 0 = (buffers a).state
  connPtr : reg s 19 = connection a
  raw : reg s 12 = conn a
  bits : reg s 9 = chosen a
  mode : reg s 10 = role a
  view : View (buffers a) (arena a s) (staged (arena a a.initial) (index a))

def selectTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨p.entry+60,4,[]⟩] ++ if Server a then [⟨p.entry+64,4,[]⟩,⟨p.entry+68,4,[]⟩] else []

theorem select_run (e : Loaded l a) (h : Tested a s) :
    ∃ t, Steps (buffers a).entry (selectTrace a) s t ∧ Selected a t := by
  let p := buffers a
  have image := h.image e
  have path := scalarStep (s := s) ⟨15,by decide⟩ image h.running h.pc trivial (.stop _)
  have step : scalar s 15 = (if role a = 0 then s.setPC (s.pc+12) else s.advancePC) := by
    rw [← h.mode]
    change (program 0).evalInst (.cbz .W64 false (.gpr 10) 12) s =
      (if s.readReg64 (.gpr 10) = 0 then s.setPC (s.pc+12) else s.advancePC)
    simp [Program.evalInst,execInstWithSvc,State.readReg]
  rw [step] at path
  by_cases srv : Server a
  · rw [if_neg ((as_server a).mp srv)] at path
    let u := s.advancePC
    have pc : u.pc = p.entry + 64 := by
      change s.pc + 4 = _
      have here : s.pc = p.entry + 60 := h.pc
      rw [here,BitVec.add_assoc]; rfl
    let u1 := scalar u 16
    have pcu1 : u1.pc = p.entry + 68 := by
      change u.pc + 4 = _
      have before : u.pc = p.entry + 64 := pc
      rw [before,BitVec.add_assoc]; rfl
    let t := scalar u1 17
    have pct : t.pc = p.entry + 72 := by
      change u1.pc + 4 = _
      have before : u1.pc = p.entry + 68 := pcu1
      rw [before,BitVec.add_assoc]; rfl
    have more := scalarStep (s := u) ⟨16,by decide⟩ image h.running pc trivial
      (scalarStep (s := u1) ⟨17,by decide⟩ image h.running pcu1 trivial
      (.stop t))
    have fixed : Fixed a t := by
      refine ⟨h.fixed.1,?_⟩
      intro j hi n19 n20 n21 n22 n23 n24 n29 n30
      rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
      change ((s.regs.write 11 (72)).write 9 (reg s 9 ||| 72)).read j = _
      have n9 : j ≠ 9#5 := by bv_omega
      have n11 : j ≠ 11#5 := by bv_omega
      simp [RegFile.read,RegFile.write,n9,n11]
    refine ⟨t,?_,⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pct,h.base,h.connPtr,h.raw,?_,h.mode,h.view⟩
    · simpa only [selectTrace,if_pos srv,observe] using path.append more
    · change reg s 9 ||| 72 = _
      rw [h.bits]
      unfold chosen completed;rw [if_pos srv];rfl
  · have zero : role a = 0 := Classical.byContradiction fun ne => srv ((as_server a).mpr ne)
    rw [if_pos zero] at path
    refine ⟨s.setPC (s.pc+12),?_,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.connPtr,h.raw,?_,h.mode,h.view⟩
    · simpa only [selectTrace,if_neg srv,observe,List.append_nil] using path
    · change s.pc + 12 = p.entry + 72
      have here : s.pc = p.entry + 60 := h.pc
      rw [here,BitVec.add_assoc]; rfl
    · change reg s 9 = _
      rw [h.bits]
      unfold chosen completed;rw [if_neg srv];rfl

end Quic.HandshakeComplete.Machine.ARM64
