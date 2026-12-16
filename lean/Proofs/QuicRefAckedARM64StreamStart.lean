import Proofs.QuicRefAckedARM64Fill
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



structure StreamReady (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s (callOffset .stream)
  state : reg s 0 = (buffers a).state
  request : reg s 1 = (buffers a).arg os.profile
  packed : Packed a s.mem
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

def streamSetup (p : Buffers) : List Event :=
  [⟨p.entry+108,4,[]⟩,⟨p.entry+112,4,[]⟩]

theorem stream_ready (e : Loaded l a) (h : Filled a s) :
    ∃ t, Steps (buffers a).entry (streamSetup (buffers a)) s t ∧ StreamReady a t := by
  let p := buffers a
  let u := scalar s 27
  let t := scalar u 28
  have loc : s.pc = p.entry + 108 := h.pc
  have pc1 : u.pc = p.entry + 112 := by
    change s.pc + 4 = _
    rw [loc,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨27,by decide⟩ (h.image e) h.running loc trivial
    (scalarStep (s := u) ⟨28,by decide⟩ (h.image e) h.running pc1 trivial (.stop t))
  refine ⟨t,path,⟨h.running,h.sp,?_,h.saved,h.writes⟩,?_,h.base,?_,h.packed,h.stack⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n0 : j ≠ 0#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
    have n1 : j ≠ 1#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (1#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 0 (reg s 19)).write 1 (s.sp + 64)).read j = _
    simp [RegFile.read,RegFile.write,n0,n1]
  · change u.pc + 4 = p.entry + 116
    rw [pc1,BitVec.add_assoc];rfl
  · change s.sp + 64 = _
    rw [h.sp,local_arg];rfl

structure StreamStart (a : Invocation os) (s : State) : Prop extends Launched a .stream s where
  state : reg s 0 = (buffers a).state
  request : reg s 1 = (buffers a).arg os.profile
  packed : Packed a s.mem
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

theorem stream_start (e : Loaded l a) (h : Filled a s) :
    ∃ t, Steps (buffers a).entry (streamSetup (buffers a) ++ [callEvent (buffers a) .stream]) s t ∧
      StreamStart a t := by
  obtain ⟨u,path,ready⟩ := stream_ready e h
  obtain ⟨run,entered,_⟩ := launch_site e ready.toControl _ ready.pc
  exact ⟨_,path.append run,entered,
    ready.state,ready.request,ready.packed,
    ready.stack⟩

end Quic.RefAcked.ARM64
