import Proofs.QuicStreamAckedARM64Control
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def flags (a : Invocation os) := readWord (arena a a.initial) ((input a).stream + 48)
def skipped (a : Invocation os) := reset (arena a a.initial) (input a).stream

structure Tested (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + (if skipped a then 228 else 56)
  state : reg s 19 = (buffers a).state
  ptr : reg s 20 = streamPtr a
  start : reg s 21 = (input a).start
  stop : reg s 22 = (input a).incoming.stop
  fin : reg s 3 = (input a).fin
  flag : reg s 9 = flags a

  stackOnly : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

def testTrace (p : Buffers) (stream : Nat) : List Event :=
  [⟨p.entry + 44,4,[(.read,ptr p stream + 48,8)]⟩,⟨p.entry + 48,4,[]⟩,⟨p.entry + 52,4,[]⟩]

theorem test_run (e : Loaded l a) (h : Fields a s) :
    ∃ t, Steps (buffers a).entry (testTrace (buffers a) (input a).stream) s t ∧ Tested a t := by
  let p := buffers a
  let u := scalar s 11
  let z := scalar u 12
  let t := scalar z 13
  have grant : Grant s 11 := by
    change s.mem.canRead (reg s 20 + 48) 8 = true
    rw [h.ptr]
    exact h.writes.readable _ _ (e.readable _ _ (Or.inl (stream_scope e 48 8 (by decide) (by decide))))
  have f : reg u 9 = flags a := by
    change s.mem.read64 (reg s 20 + 48) = _
    rw [h.ptr]
    exact field_word e (h.view e.geometry) 48 (by decide)
  have zero : z.pstate.z = !skipped a := by
    change ((reg u 9 &&& 2048) == 0) = !(flags a).getLsbD 11
    rw [f,Bool.eq_iff_iff,beq_iff_eq]
    have m := mask_reset (flags a)
    cases hv : (flags a).getLsbD 11 <;> rw [hv] at m <;> simp at m ⊢ <;> exact m
  have pc1 : u.pc = p.entry + 48 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have pc2 : z.pc = p.entry + 52 := by
    change u.pc + 4 = _
    rw [pc1,BitVec.add_assoc]; rfl
  have image := h.control.image e
  have run : Steps p.entry (testTrace p (input a).stream) s t := by
    have path := scalarStep (s := s) ⟨11,by decide⟩ image h.running h.pc grant
      (scalarStep (s := u) ⟨12,by decide⟩ image h.running pc1 trivial
        (scalarStep (s := z) ⟨13,by decide⟩ image h.running pc2 trivial (.stop t)))
    simpa only [testTrace,observe,h.ptr] using path
  have target : t = z.setPC (p.entry + (if skipped a then 228 else 56)) := by
    change (program 0).evalInst (.bCond .NE 176) z = _
    simp only [Program.evalInst,execInstWithSvc,ConditionHolds,zero,pc2]
    cases skipped a <;> simp [State.advancePC,State.setPC,pc2,BitVec.add_assoc]
  refine ⟨t,run,?_⟩
  rw [target]
  refine ⟨⟨h.running,h.sp,?_,h.saved,h.control.writes⟩,rfl,h.state,h.ptr,h.start,h.stop,h.fin,f,h.writes⟩
  refine ⟨h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n29 n30
  have n9 : j ≠ 9#5 := by intro eq; subst j; contradiction
  rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
  change (s.regs.write 9 (s.mem.read64 (reg s 20 + 48))).read j = _
  simp [RegFile.read,RegFile.write,n9]

end Quic.StreamAcked.ARM64
