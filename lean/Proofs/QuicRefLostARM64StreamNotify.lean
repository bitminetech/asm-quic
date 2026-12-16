import Proofs.QuicRefLostARM64Notify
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



open Quic.RangesAdd (readWord)

def streamFlagTrace (p : Buffers) (v : Address) : List Event :=
  [⟨p.entry + 280,4,[(.read,v,8)]⟩,⟨p.entry + 284,4,[]⟩,⟨p.entry + 288,4,[(.write,v,8)]⟩]

theorem streamFlag (e : Loaded l a) (h : Control a s)
    (prior : View (buffers a) (arena a s) (arena a a.initial))
    {b mask : Address} {d : Nat} (f : Field (buffers a) (b + 48) d)
    (here : s.pc = (buffers a).entry + 280)
    (pointer : reg s 0 = b) (bits : reg s 22 = mask) :
    ∃ t, Steps (buffers a).entry (streamFlagTrace (buffers a) (b + 48)) s t ∧
      Control a t ∧ t.pc = (buffers a).entry + 292 ∧
      View (buffers a) (arena a t) (StreamLost.writeWord (arena a a.initial) d
        (readWord (arena a a.initial) d ||| mask)) := by
  let p := buffers a
  let old := readWord (arena a a.initial) d
  have read := prior_word prior e f
  let u := scalar s 70
  let v := scalar u 71
  let t := scalar v 72
  have pc1 : u.pc = p.entry + 284 := by
    change s.pc + 4 = _
    rw [here,BitVec.add_assoc]; rfl
  have pc2 : v.pc = p.entry + 288 := by
    change u.pc + 4 = _
    rw [pc1,BitVec.add_assoc]; rfl
  have g1 : Grant s 70 := by
    change s.mem.canRead (reg s 0 + 48) 8 = true
    rw [pointer]
    exact h.writes.readable _ _ (e.readable _ _ (Or.inl (f.area e.geometry)))
  have g2 : Grant v 72 := by
    change s.mem.canWrite (reg s 0 + 48) 8 = true
    rw [pointer]
    rw [h.writes.writeable]
    exact e.writable _ _ (Or.inl (f.area e.geometry))
  have image := h.image e
  have path := scalarStep (s := s) ⟨70,by decide⟩ image h.running here g1
    (scalarStep (s := u) ⟨71,by decide⟩ image h.running pc1 trivial
      (scalarStep (s := v) ⟨72,by decide⟩ image h.running pc2 g2 (.stop t)))
  have mem : t.mem = s.mem.write64 (b + 48) (old ||| mask) := by
    change s.mem.write64 (reg s 0 + 48) (s.mem.read64 (reg s 0 + 48) ||| reg s 22) = _
    rw [pointer,bits,read]
  have fx : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro i bound n19 n20 n21 n22 n23 n24 n29 n30
    have ne : i ≠ 9#5 := by intro eq;subst i;contradiction
    rw [← h.fixed.2 i bound n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 9 (s.mem.read64 (reg s 0 + 48))).write 9 (reg u 9 ||| reg u 22)).read i = _
    simp [RegFile.read,RegFile.write,ne]
  have done := h.store (t := t) e prior f _ mem h.running h.sp fx
  have last : reg v 0 = b := pointer
  refine ⟨t,by simpa only [observe,streamFlagTrace,pointer,last] using path,done.1,?_,done.2⟩
  change v.pc + 4 = _
  rw [pc2,BitVec.add_assoc]; rfl

end Quic.RefLost.ARM64
