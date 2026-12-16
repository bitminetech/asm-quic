import Proofs.QuicStreamAckedSame
import Proofs.QuicStreamAckedARM64Last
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

open Quic.StreamAdvance (frontier bump)

def bumpTrace (p : Buffers) (q : Nat) (_v _stop : Address) : List Event :=
  [⟨p.entry + 124,4,[]⟩,⟨p.entry + 128,4,[]⟩,
   ⟨p.entry + 132,4,[(.write,ptr p q + 112,8)]⟩,⟨p.entry + 136,4,[]⟩]

theorem bumpSafe (g : Geometry os.profile p) {q : Nat} (fit : q+352 ≤ p.extent) (v stop : Address) :
    ∀ ev ∈ bumpTrace p q v stop, allowed os.profile p ev := by
  intro ev mem
  simp only [bumpTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · apply siteBound g 124 (by decide); simp
  · apply siteBound g 128 (by decide); simp
  · apply siteBound g 132 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 112 8 (by decide) (by decide))
  · apply siteBound g 136 (by decide); simp

theorem bump_run (e : Loaded l a) {r : Interval} {v : Address}
    {m : Bytes} (h : Checkpoint a s r 124) (value : reg s 9 = v)
    (view : View (buffers a) (arena a s) m) (_atF : frontier (input a).stream m = v) :
    ∃ t, Steps (buffers a).entry (bumpTrace (buffers a) (input a).stream v r.stop) s t ∧
      Checkpoint a t r 216 ∧ View (buffers a) (arena a t)
        ((bump (input a).stream (if v ≤ r.stop then r.stop else v)).apply m) := by
  let p := buffers a
  let chosen := if v ≤ r.stop then r.stop else v
  obtain ⟨w,out⟩ := write_field e s.mem 112 (by decide) chosen
  have pc : s.pc = p.entry + 124 := h.pc
  let u := scalar s 31
  let z := (u.writeReg64 (.gpr 9) chosen).advancePC
  let t := scalar z 33
  have loc : u.pc = p.entry + 128 := by change s.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have atZ : z.pc = p.entry + 132 := by change u.pc+4 = _;rw [loc,BitVec.add_assoc];rfl
  have atT : t.pc = p.entry + 136 := by change z.pc+4 = _;rw [atZ,BitVec.add_assoc];rfl
  have select : scalar u 32 = z := by
    have flags : u.pstate = RangesRemove.ARM64.compareFlags (reg u 22) (reg u 9) := by
      change ((program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 9) .LSL 0) s).pstate = _
      rw [compare_pair];rfl
    rw [select_effect u flags,show reg u 22 = r.stop from h.stop,show reg u 9 = v from value]
  have fixed : Fixed a z := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n9 : j ≠ 9#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (s.regs.write 9 chosen).read j = _
    simp [RegFile.read,RegFile.write,n9]
  have ptr : reg z 20 = streamPtr a := h.ptr
  have g : Grant z 33 := by
    change s.mem.canWrite (reg z 20 + 112) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (Or.inl (stream_scope e 112 8 (by decide) (by decide)))
  have mem : t.mem = s.mem.write64 (streamPtr a + 112) chosen := by
    change s.mem.write64 (reg z 20 + 112) chosen = _
    rw [ptr]
  have c : Control a t := by
    refine ⟨h.running,h.sp,fixed,?_,?_⟩
    · rw [mem];exact h.saved.stateWrite e.geometry w
    · rw [mem];exact h.writes.trans (w.weaken fun _ => Or.inl)
  have tail := scalarStep (s := z) ⟨33,by decide⟩ (h.image e) h.running atZ g
    (scalarStep (s := t) ⟨34,by decide⟩ (c.image e) h.running atT trivial (.stop _))
  have path := scalarStep (s := s) ⟨31,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := u) ⟨32,by decide⟩ (h.image e) h.running loc trivial
      (by rw [select]; exact tail) (events := [observe p.entry 33 z,observe p.entry 34 t])
      (t := scalar t 34))
  refine ⟨scalar t 34,?_,⟨⟨⟨c.running,c.sp,c.fixed,c.saved,c.writes⟩,h.state,h.ptr,h.start,h.stop⟩,?_,?_⟩,?_⟩
  · simpa only [bumpTrace,observe,ptr] using path
  · change t.pc + 80 = _
    rw [atT,BitVec.add_assoc];rfl
  · change Packed _ t.mem _ _
    rw [mem]; exact h.packet.stateWrite e.geometry w
  · change View p (stateBytes (bytes t.mem) p) _
    rw [mem]
    exact View.trans (show View p _ ((bump (input a).stream chosen).apply (arena a s)) from
      fun i _ => congrFun out i) (view.write _)

end Quic.StreamAcked.ARM64
