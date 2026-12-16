import Proofs.QuicStreamAckedARM64MoveInvoke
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

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

structure LossArgs (a : Invocation os) (s : State) (r : Interval) : Prop
    extends Control a s where
  pc : Located a s (callOffset .retry)
  stateArg : reg s 0 = (streamPtr a)
  requestArg : reg s 1 = ((buffers a).arg os.profile)
  packet : Packed (buffers a) s.mem r 0

def retryTrace (p : Buffers) : List Event :=
  [⟨p.entry + 192,4,[]⟩,
   ⟨p.entry + 196,4,[]⟩,
   ⟨p.entry + 200,4,[(.write,slot p 64,16)]⟩,
   ⟨p.entry + 204,4,[(.write,slot p 80,8)]⟩]

theorem retrySafe (g : Geometry os.profile p) :
    ∀ ev ∈ retryTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [retryTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · apply siteBound g 192 (by decide);simp
  · apply siteBound g 196 (by decide);simp
  · apply siteBound g 200 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 64 16 (by decide) (by decide))
  · apply siteBound g 204 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 80 8 (by decide) (by decide))

theorem retry_args (e : Loaded l a) (h : Moved a true s r) :
    ∃ t, Steps (buffers a).entry (retryTrace (buffers a)) s t ∧
      LossArgs a t r ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  obtain ⟨packet,saved,writes⟩ := pack_spec e.geometry h.saved r 0
  let s48 := scalar s 48
  let s49 := scalar s48 49
  let s50 := scalar s49 50
  let t := scalar s50 51
  have pc : s.pc = p.entry + 192 := h.pc
  have loc : s48.pc = p.entry + 196 := by change s.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have pc49 : s49.pc = p.entry + 200 := by change s48.pc+4 = _;rw [loc,BitVec.add_assoc];rfl
  have pc50 : s50.pc = p.entry + 204 := by change s49.pc+4 = _;rw [pc49,BitVec.add_assoc];rfl
  have endPc : t.pc = p.entry + 208 := by change s50.pc+4 = _;rw [pc50,BitVec.add_assoc];rfl
  let m1 := s.mem.write64 (slot p 64) r.start
  let m2 := m1.write64 (slot p 72) r.stop
  have w2 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m2 := (stack_word e.geometry 64 (by decide) s.mem r.start).trans
    (stack_word e.geometry 72 (by decide) m1 r.stop)
  have ptr : reg s49 1 = frame p + 64 := by change s.sp + 64 = _;rw [h.sp]
  have ptr' : reg s50 1 = frame p + 64 := ptr
  have mid : s50.mem = m2 := by
    change (s.mem.write64 (reg s49 1) (reg s 21)).write64 ((reg s49 1)+8) (reg s 22) = _
    rw [ptr,h.start,h.stop,BitVec.add_assoc]; rfl
  have im2 : HasImage p.entry s50.mem := by
    rw [mid]; exact image_preserved e.geometry (h.image e) w2
  have g50 : Grant s49 50 := by
    change s.mem.canWrite (reg s49 1) 8 = true ∧ s.mem.canWrite (reg s49 1+8) 8 = true
    rw [ptr,BitVec.add_assoc,h.writes.writeable,h.writes.writeable]
    exact ⟨e.writable _ _ (Or.inr (stack_room e.geometry 64 8 (by decide) (by decide))),
      e.writable _ _ (Or.inr (stack_room e.geometry 72 8 (by decide) (by decide)))⟩
  have g51 : Grant s50 51 := by
    change s50.mem.canWrite (reg s50 1+16) 8 = true
    rw [mid,ptr',BitVec.add_assoc,w2.writeable,h.writes.writeable]
    exact e.writable _ _ (Or.inr (stack_room e.geometry 80 8 (by decide) (by decide)))
  have final : t.mem = pack p s.mem r 0 := by
    change s50.mem.write64 (reg s50 1 + 16) 0 = _
    rw [mid,ptr',BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨48,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := s48) ⟨49,by decide⟩ (h.image e) h.running loc trivial
    (scalarStep (s := s49) ⟨50,by decide⟩ (h.image e) h.running pc49 g50
    (scalarStep (s := s50) ⟨51,by decide⟩ im2 h.running pc50 g51 (.stop t))))
  refine ⟨t,?_,⟨⟨h.running,h.sp,?_,?_,?_⟩,endPc,h.ptr,?_,?_⟩,?_⟩
  · simpa only [observe,retryTrace,ptr,ptr',BitVec.add_assoc,slot] using path
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n0 : j ≠ 0#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
    have n1 : j ≠ 1#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 0 (reg s 20)).write 1 (s.sp + 64)).read j = _
    simp [RegFile.read,RegFile.write,n0,n1]
  · rw [final];exact saved
  · rw [final];exact h.writes.trans (writes.weaken fun _ => Or.inr)
  · rw [arg_eq];exact ptr
  · rw [final];exact packet
  · unfold arena;rw [final]
    exact keep_state writes e.geometry.stateValid fun _ st sp => e.geometry.stateApart _ st (stack_in sp)

end Quic.StreamAcked.ARM64
