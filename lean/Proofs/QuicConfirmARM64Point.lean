import Proofs.QuicConfirmARM64Locals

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

structure Pointed (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s 52
  base : reg s 0 = (buffers a).state
  connPtr : reg s 19 = connection a
  savedBase : reg s 27 = (buffers a).state
  view : View (buffers a) (arena a s) (confirm (arena a a.initial) (index a))

def pointTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨p.entry+40,4,[(.read,connection a + 72,8)]⟩,
   ⟨p.entry+44,4,[]⟩,
   ⟨p.entry+48,4,[(.write,(connection a + 72),8)]⟩]

theorem point_run (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (pointTrace a) s t ∧ Pointed a t := by
  let p := buffers a
  have field := Input.connField (mem := (bytes a.initial.mem)) (p := p) a.input 72 (by decide) (by decide)
  have read := prior_word h.view e field
  have image := h.image e
  let u := scalar s 10
  have pcu : u.pc = p.entry + 44 := by
    change s.pc + 4 = _
    have before : s.pc = p.entry + 40 := h.pc
    rw [before,BitVec.add_assoc];rfl
  let v := scalar u 11
  have pcv : v.pc = p.entry + 48 := by
    change u.pc + 4 = _
    have before : u.pc = p.entry + 44 := pcu
    rw [before,BitVec.add_assoc];rfl
  let t := scalar v 12
  have pct : t.pc = p.entry + 52 := by
    change v.pc + 4 = _
    have before : v.pc = p.entry + 48 := pcv
    rw [before,BitVec.add_assoc];rfl
  have gr : Grant s 10 := by
    change s.mem.canRead (reg s 19 + 72) 8 = true
    rw [h.connPtr]
    exact h.writes.readable _ _ (e.readable _ _ (.inl (field.area e.geometry)))
  have ptr : reg v 19 + 72 = connection a + 72 := by rw [show reg v 19 = connection a from h.connPtr]
  have gw : Grant v 12 := by
    change s.mem.canWrite (reg v 19 + 72) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have path := scalarStep (s := s) ⟨10,by decide⟩ image h.running h.pc gr
    (scalarStep (s := u) ⟨11,by decide⟩ image h.running pcu trivial
    (scalarStep (s := v) ⟨12,by decide⟩ image h.running pcv gw
    (.stop t)))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 9 (s.mem.read64 (reg s 19+72))).write 9 (s.mem.read64 (reg s 19+72) ||| 8)).read j = _
    have n9 : j ≠ 9#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n9]
  have mem : t.mem = s.mem.write64 ((connection a + 72)) (RangesAdd.readWord (arena a a.initial) (index a+72) ||| 8) := by
    change s.mem.write64 (reg v 19 + 72) (s.mem.read64 (reg s 19+72) ||| 8) = _
    have value : s.mem.read64 (reg s 19+72) = RangesAdd.readWord (arena a a.initial) (index a+72) := by
      rw [h.connPtr]; exact read
    rw [value,ptr]
  obtain ⟨ctrl,view⟩ := Control.store h.toControl e h.view field
    (RangesAdd.readWord (arena a a.initial) (index a+72) ||| 8) mem h.running h.sp fixed
  refine ⟨t,?_,ctrl,pct,h.base,h.connPtr,h.savedBase,?_⟩
  · simpa only [pointTrace,observe,ptr,h.connPtr] using path
  · rw [← confirm_flags]
    exact view

end Quic.Confirm.Machine.ARM64
