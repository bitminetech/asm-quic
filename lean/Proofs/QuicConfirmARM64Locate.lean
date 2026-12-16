import Proofs.QuicConfirmARM64DiscardEffect
import Proofs.QuicConfirmPhase

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

def conn (a : Invocation os) := connWord (bytes a.initial.mem) (buffers a)
def connection (a : Invocation os) := ptrConn (bytes a.initial.mem) (buffers a)
def index (a : Invocation os) := connIndex (bytes a.initial.mem) (buffers a)

structure Located (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s 40
  base : reg s 0 = (buffers a).state
  connPtr : reg s 19 = connection a
  savedBase : reg s 27 = (buffers a).state
  view : View (buffers a) (arena a s) (arena a a.initial)

def locateTrace (p : Buffers) : List Event :=
  [⟨p.entry+28,4,[]⟩,⟨p.entry+32,4,[(.read,p.request,8)]⟩,⟨p.entry+36,4,[]⟩]

theorem locate_run (e : Loaded l a) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  let u := scalar s 7
  have pcu : u.pc = p.entry + 32 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  let v := scalar u 8
  have pcv : v.pc = p.entry + 36 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc]; rfl
  let t := scalar v 9
  have pct : t.pc = p.entry + 40 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc]; rfl
  have c : Control a s := ⟨h.running,h.sp,h.fixed,h.spills,h.writes.weaken fun _ => Or.inr⟩
  have image := c.image e
  have arg : reg u 1 = p.request := h.arg
  have grant : Grant u 8 := by
    change s.mem.canRead (reg u 1) 8 = true
    rw [arg]
    exact h.writes.readable _ _ (e.readable _ _ (.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)))
  have path := scalarStep (s := s) ⟨7,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨8,by decide⟩ image h.running pcu grant
    (scalarStep (s := v) ⟨9,by decide⟩ image h.running pcv trivial
    (.stop t)))
  have cw : s.mem.read64 (reg s 1) = conn a := by
    rw [h.arg]
    simpa [conn,connWord] using input_read e.geometry h.writes 0 (by decide)
  refine ⟨t,by simpa only [locateTrace,observe,arg] using path,
    ⟨h.running,h.sp,⟨h.fixed.1,?_⟩,h.spills,c.writes⟩,pct,h.state,?_,h.state,h.view e⟩
  · intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (((s.regs.write 27 (reg s 0)).write 19 (s.mem.read64 (reg s 1))).write 19 (reg s 0 + s.mem.read64 (reg s 1))).read j = _
    simp [RegFile.read,RegFile.write,n27,n19]
  · change reg s 0 + s.mem.read64 (reg s 1) = _
    rw [h.state,cw]; rfl

end Quic.Confirm.Machine.ARM64
