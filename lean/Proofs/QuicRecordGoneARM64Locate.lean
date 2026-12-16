import Proofs.QuicRecordGoneARM64Store
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def conn (a : Invocation os) := connWord (bytes a.initial.mem) (buffers a)
def record (a : Invocation os) := recordWord (bytes a.initial.mem) (buffers a)
def acked (a : Invocation os) := ackWord (bytes a.initial.mem) (buffers a)
def connection (a : Invocation os) := ptrConn (bytes a.initial.mem) (buffers a)
def recordPtr (a : Invocation os) := ptrRecord (bytes a.initial.mem) (buffers a)
def input (a : Invocation os) := requestBytes (bytes a.initial.mem) (buffers a)
def req (a : Invocation os) := request (input a)
def packed (a : Invocation os) := RangesAdd.readWord (arena a a.initial) ((req a).record+16)

theorem record_ptr (a : Invocation os) :
    recordPtr a + 16 = (buffers a).state + BitVec.ofNat 64 ((req a).record+16) :=
  (a.input.recordField 16 (by decide) (by decide)).pos

structure Located (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + 48
  base : reg s 27 = (buffers a).state
  recPtr : reg s 20 = (recordPtr a)
  connPtr : reg s 19 = (connection a)
  ack : reg s 21 = (acked a)
  view : View (buffers a) (arena a s) (arena a a.initial)

def locateTrace (p : Buffers) : List Event :=
  [⟨p.entry+28,4,[]⟩,⟨p.entry+32,4,[(.read,p.request,16)]⟩,
   ⟨p.entry+36,4,[(.read,p.request+16,8)]⟩,⟨p.entry+40,4,[]⟩,⟨p.entry+44,4,[]⟩]

theorem locate_run (e : Loaded l a) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (locateTrace (buffers a)) s t ∧ Located a t := by
  let p := buffers a
  let u := scalar s 7
  let v := scalar u 8
  let w := scalar v 9
  let y := scalar w 10
  let t := scalar y 11
  have c : Control a s := ⟨h.running,h.sp,h.fixed,h.spills,h.writes.weaken fun _ => Or.inr⟩
  have image := c.image e
  have r : reg u 1 = p.request := h.arg
  have r' : reg v 1 = p.request := h.arg
  have read (i : Nat) (hi : i+8 ≤ 24) :
      s.mem.canRead (p.request + BitVec.ofNat 64 i) 8 = true :=
    h.writes.readable _ _ (e.readable _ _ (.inr (.inl
      (inside_offset e.geometry.inputValid hi (by decide : 0 < 8)))))
  have grant : Grant u 8 := by
    change s.mem.canRead (reg u 1) 8 = true ∧ s.mem.canRead (reg u 1 + 8) 8 = true
    rw [r]
    exact ⟨by simpa using read 0 (by decide),read 8 (by decide)⟩
  have grant' : Grant v 9 := by
    change s.mem.canRead (reg v 1 + 16) 8 = true
    rw [r']
    exact read 16 (by decide)
  have pc7 : u.pc = p.entry + 32 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have pc8 : v.pc = p.entry + 36 := by
    change u.pc + 4 = _
    rw [pc7,BitVec.add_assoc]; rfl
  have pc9 : w.pc = p.entry + 40 := by
    change v.pc + 4 = _
    rw [pc8,BitVec.add_assoc]; rfl
  have pc10 : y.pc = p.entry + 44 := by
    change w.pc + 4 = _
    rw [pc9,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨7,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨8,by decide⟩ image h.running pc7 grant
      (scalarStep (s := v) ⟨9,by decide⟩ image h.running pc8 grant'
        (scalarStep (s := w) ⟨10,by decide⟩ image h.running pc9 trivial
          (scalarStep (s := y) ⟨11,by decide⟩ image h.running pc10 trivial (.stop t)))))
  have cw : s.mem.read64 (reg s 1) = conn a := by
    rw [h.arg]
    simpa [conn,connWord] using input_read e.geometry h.writes 0 (by decide)
  have rw8 : s.mem.read64 (reg s 1 + 8) = record a := by
    rw [h.arg]; exact input_read e.geometry h.writes 8 (by decide)
  have aw : s.mem.read64 (reg s 1 + 16) = acked a := by
    rw [h.arg]; exact input_read e.geometry h.writes 16 (by decide)
  refine ⟨t,by simpa only [locateTrace,observe,r,r'] using path,
    ⟨h.running,h.sp,?_,h.spills,c.writes⟩,?_,h.state,?_,?_,aw,h.view e⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((((((s.regs.write 27 (reg s 0)).write 19 (s.mem.read64 (reg s 1))).write 20 (s.mem.read64 (reg s 1 + 8))).write 21 (s.mem.read64 (reg s 1 + 16))).write 19 (reg s 0 + s.mem.read64 (reg s 1))).write 20 (reg s 0 + s.mem.read64 (reg s 1 + 8))).read j = _
    simp [RegFile.read,RegFile.write,n27,n19,n20,n21]
  · change y.pc + 4 = _
    rw [pc10,BitVec.add_assoc]; rfl
  · change reg s 0 + s.mem.read64 (reg s 1 + 8) = _
    rw [h.state,rw8]; rfl
  · change reg s 0 + s.mem.read64 (reg s 1) = _
    rw [h.state,cw]; rfl

end Quic.RecordGone.ARM64