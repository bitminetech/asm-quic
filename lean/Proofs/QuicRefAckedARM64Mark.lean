import Proofs.QuicRefAckedReset
import Proofs.QuicRefAckedARM64Live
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




theorem flags_slot (e : Loaded l a) (live : answer a ≠ 0) :
    FlagSlot (buffers a) (answer a) := by
  obtain ⟨fit,_,aligned⟩ := a.input.live live
  exact e.geometry.flags fit aligned

structure MarkReady (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s (callOffset .reset)
  flags : reg s 0 = flagsPtr (buffers a) (answer a)
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

def markSetup (p : Buffers) : List Event :=
  [⟨p.entry+124,4,[]⟩,⟨p.entry+128,4,[]⟩]

theorem mark_ready (e : Loaded l a) (h : Selected a s)
    (pc : AtSite a s 124) :
    ∃ t, Steps (buffers a).entry (markSetup (buffers a)) s t ∧ MarkReady a t := by
  let p := buffers a
  let u := scalar s 31
  let t := scalar u 32
  have loc : s.pc = p.entry + 124 := pc
  have pc1 : u.pc = p.entry + 128 := by
    change s.pc + 4 = _
    rw [loc,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨31,by decide⟩ (h.image e) h.running loc trivial
    (scalarStep (s := u) ⟨32,by decide⟩ (h.image e) h.running pc1 trivial (.stop t))
  refine ⟨t,path,⟨h.running,h.sp,?_,h.saved,h.writes⟩,?_,?_,h.stack⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n0 : j ≠ 0#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 0 (reg s 19 + reg s 0)).write 0 (reg u 0 + 48)).read j = _
    simp [RegFile.read,RegFile.write,n0]
  · change u.pc + 4 = p.entry + 132
    rw [pc1,BitVec.add_assoc];rfl
  · change reg s 19 + reg s 0 + 48 = _
    rw [h.base,h.result];rfl

structure MarkStart (a : Invocation os) (s : State) : Prop extends Launched a .reset s where
  flags : reg s 0 = flagsPtr (buffers a) (answer a)
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

theorem mark_start (e : Loaded l a) (h : Selected a s)
    (pc : AtSite a s 124) :
    ∃ t, Steps (buffers a).entry (markSetup (buffers a) ++ [callEvent (buffers a) .reset]) s t ∧
      MarkStart a t := by
  obtain ⟨u,path,ready⟩ := mark_ready e h pc
  obtain ⟨run,entered,_⟩ := launch_site e ready.toControl _ ready.pc
  exact ⟨_,path.append run,entered,
    ready.flags,
    ready.stack⟩

end Quic.RefAcked.ARM64
