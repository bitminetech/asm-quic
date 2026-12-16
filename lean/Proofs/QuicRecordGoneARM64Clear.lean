import Proofs.QuicRecordGoneAccounting
import Proofs.QuicRecordGoneARM64Locate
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


structure Ledger (a : Invocation os) (s : State) (off : Nat) (m : Bytes) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  base : reg s 27 = (buffers a).state
  recPtr : reg s 20 = (recordPtr a)
  connPtr : reg s 19 = (connection a)
  ack : reg s 21 = (acked a)
  detail : reg s 22 = packed a
  view : View (buffers a) (arena a s) m

theorem infoField (a : Invocation os) : Field (buffers a) (recordPtr a + 16) ((req a).record+16) :=
  a.input.recordField 16 (by decide) (by decide)

def maskWord (a : Invocation os) := packed a &&& 0xfffffffffeffffff#64

def clearTrace (p : Buffers) (recPtr : Address) : List Event :=
  [⟨p.entry+48,4,[(.read,recPtr+16,8)]⟩,⟨p.entry+52,4,[]⟩,
   ⟨p.entry+56,4,[(.write,recPtr+16,8)]⟩]

theorem clear_run (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (clearTrace (buffers a) (recordPtr a)) s t ∧
      Ledger a t 60 (cleared (arena a a.initial) (req a)) := by
  let p := buffers a
  let u := scalar s 12
  let v := scalar u 13
  let t := scalar v 14
  have image := h.image e
  have f := infoField a
  have r : reg v 20 = recordPtr a := h.recPtr
  have read : Grant s 12 := by
    change s.mem.canRead (reg s 20 + 16) 8 = true
    rw [h.recPtr]
    exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have write : Grant v 14 := by
    change s.mem.canWrite (reg s 20 + 16) 8 = true
    rw [h.recPtr]
    rw [h.writes.writeable];exact e.writable _ _ (.inl (f.area e.geometry))
  have pc12 : u.pc = p.entry + 52 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have pc13 : v.pc = p.entry + 56 := by
    change u.pc + 4 = _
    rw [pc12,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨12,by decide⟩ image h.running h.pc read
    (scalarStep (s := u) ⟨13,by decide⟩ image h.running pc12 trivial
      (scalarStep (s := v) ⟨14,by decide⟩ image h.running pc13 write (.stop t)))
  have val : s.mem.read64 (reg s 20 + 16) = packed a := by
    rw [h.recPtr]
    exact prior_word h.view e f
  have mem : t.mem = s.mem.write64 (recordPtr a + 16) (maskWord a) := by
    change s.mem.write64 (reg s 20 + 16) (s.mem.read64 (reg s 20 + 16) &&& 0xfffffffffeffffff) = _
    rw [val,h.recPtr]; rfl
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 22 (s.mem.read64 (reg s 20 + 16))).write 9 (s.mem.read64 (reg s 20 + 16) &&& 0xfffffffffeffffff)).read j = _
    simp [RegFile.read,RegFile.write,n22,n9]
  have done := h.toControl.store e h.view f _ mem h.running h.sp fixed
  refine ⟨t,by simpa only [clearTrace,observe,h.recPtr,r] using path,
    done.1,?_,h.base,h.recPtr,h.connPtr,h.ack,val,done.2⟩
  change v.pc + 4 = _
  rw [pc13,BitVec.add_assoc]; rfl

end Quic.RecordGone.ARM64