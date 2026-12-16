import Proofs.QuicRefLostARM64Boot
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



def req (a : Invocation os) := request (bytes a.initial.mem) (buffers a)
def connection (a : Invocation os) := (buffers a).state + (req a).conn

structure Located (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + 36
  state : reg s 0 = (buffers a).state
  arg : reg s 1 = (buffers a).request
  base : reg s 19 = (buffers a).state
  refPtr : reg s 20 = frameRef a
  connPtr : reg s 21 = connection a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

def locateTrace (p : Buffers) : List Event :=
  [⟨p.entry + 20,4,[]⟩,⟨p.entry + 24,4,[(.read,p.request,16)]⟩,⟨p.entry + 28,4,[]⟩,⟨p.entry + 32,4,[]⟩]

theorem locate_run (e : Loaded l a) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  let u := scalar s 5
  let v := scalar u 6
  let w := scalar v 7
  let t := scalar w 8
  have c : Control a s := ⟨h.running,h.sp,h.fixed,h.spills,h.writes.weaken fun _ => Or.inr⟩
  have image := c.image e
  have r : reg u 1 = p.request := h.arg
  have grant : Grant u 6 := by
    change s.mem.canRead (reg u 1) 8 = true ∧ s.mem.canRead (reg u 1 + 8) 8 = true
    rw [r]
    constructor
    · exact h.writes.readable _ _ (e.readable _ _ (Or.inr (Or.inl (by
        change p.request.toNat ≤ p.request.toNat ∧ p.request.toNat + 8 ≤ p.request.toNat + 24
        omega))))
    · exact h.writes.readable _ _ (e.readable _ _ (Or.inr (Or.inl
        (inside_offset e.geometry.inputValid (show 8 + 8 ≤ 24 by decide) (by decide : 0 < 8)))))
  have pc5 : u.pc = p.entry + 24 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have pc6 : v.pc = p.entry + 28 := by
    change u.pc + 4 = _
    rw [pc5,BitVec.add_assoc]; rfl
  have pc7 : w.pc = p.entry + 32 := by
    change v.pc + 4 = _
    rw [pc6,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨5,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨6,by decide⟩ image h.running pc5 grant
      (scalarStep (s := v) ⟨7,by decide⟩ image h.running pc6 trivial
        (scalarStep (s := w) ⟨8,by decide⟩ image h.running pc7 trivial (.stop t))))
  have offset : s.mem.read64 (reg s 1) = input a := by
    rw [h.arg]
    simpa [input,refOffset] using input_read e.geometry h.writes 0 (by decide)
  have conn : s.mem.read64 (reg s 1 + 8) = (req a).conn := by
    rw [h.arg]
    exact input_read e.geometry h.writes 8 (by decide)
  refine ⟨t,by simpa only [locateTrace,observe,r] using path,
    ⟨h.running,h.sp,?_,h.spills,c.writes⟩,?_,h.state,h.arg,h.state,?_,?_,h.writes⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n29 n30
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30]
    change (((((s.regs.write 19 (reg s 0)).write 20 (s.mem.read64 (reg s 1))).write 21
      (s.mem.read64 (reg s 1 + 8))).write 20 (reg s 0 + s.mem.read64 (reg s 1))).write 21
      (reg s 0 + s.mem.read64 (reg s 1 + 8))).read j = _
    simp [RegFile.read,RegFile.write,n19,n20,n21]
  · change w.pc + 4 = _
    rw [pc7,BitVec.add_assoc]; rfl
  · change reg s 0 + s.mem.read64 (reg s 1) = _
    rw [h.state,offset]; rfl
  · change reg s 0 + s.mem.read64 (reg s 1 + 8) = _
    rw [h.state,conn]; rfl

end Quic.RefLost.ARM64
