import Proofs.QuicStreamAckedARM64Stage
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

def advanceSite (b : Bool) : Site := if b then .drain else .advance

structure MovingArgs (a : Invocation os) (b : Bool) (s : State) (r : Interval) : Prop
    extends Working a s r where
  pc : Located a s (callOffset (advanceSite b))
  stateArg : reg s 0 = (buffers a).state
  offsetArg : reg s 1 = ((buffers a).offsetPtr os.profile)

def movingTrace (p : Buffers) (b : Bool) : List Event :=
  if b then [⟨p.entry + 180,4,[]⟩,⟨p.entry + 184,4,[]⟩]
  else [⟨p.entry + 216,4,[]⟩,⟨p.entry + 220,4,[]⟩]

theorem movingSafe (g : Geometry os.profile p) (b : Bool) :
    ∀ ev ∈ movingTrace p b, allowed os.profile p ev := by
  intro ev mem
  cases b <;> simp [movingTrace] at mem <;> rcases mem with rfl|rfl
  · apply siteBound g 216 (by decide);simp
  · apply siteBound g 220 (by decide);simp
  · apply siteBound g 180 (by decide);simp
  · apply siteBound g 184 (by decide);simp

private theorem moving216 (e : Loaded l a)
    (h : Checkpoint a s r 216) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 216,4,[]⟩,⟨(buffers a).entry + 220,4,[]⟩] s t ∧
      MovingArgs a false t r ∧ arena a t = arena a s := by
  let p := buffers a
  have entry : s.pc = p.entry + 216 := h.pc
  let u := scalar s 54
  let t := scalar u 55
  have pc : u.pc = p.entry + 220 := by
    change s.pc + 4 = _
    rw [entry,BitVec.add_assoc];rfl
  have run := scalarStep (s := s) ⟨54,by decide⟩ (h.image e) h.running entry trivial
    (scalarStep (s := u) ⟨55,by decide⟩ (h.image e) h.running pc trivial (.stop t))
  refine ⟨t,run,⟨⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,h.state,h.ptr,h.start,h.stop⟩,?_,h.state,?_⟩,rfl⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n0 : j ≠ 0#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
    have n1 : j ≠ 1#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 0 (reg s 19)).write 1 (s.sp + 88)).read j = _
    simp [RegFile.read,RegFile.write,n0,n1]
  · change u.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  · change s.sp + 88 = _
    rw [h.sp,Buffers.offsetPtr,arg_eq,slot,BitVec.add_assoc];rfl

private theorem moving180 (e : Loaded l a)
    (h : Checkpoint a s r 180) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 180,4,[]⟩,⟨(buffers a).entry + 184,4,[]⟩] s t ∧
      MovingArgs a true t r ∧ arena a t = arena a s := by
  let p := buffers a
  have entry : s.pc = p.entry + 180 := h.pc
  let u := scalar s 45
  let t := scalar u 46
  have pc : u.pc = p.entry + 184 := by
    change s.pc + 4 = _
    rw [entry,BitVec.add_assoc];rfl
  have run := scalarStep (s := s) ⟨45,by decide⟩ (h.image e) h.running entry trivial
    (scalarStep (s := u) ⟨46,by decide⟩ (h.image e) h.running pc trivial (.stop t))
  refine ⟨t,run,⟨⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,h.state,h.ptr,h.start,h.stop⟩,?_,h.state,?_⟩,rfl⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n0 : j ≠ 0#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
    have n1 : j ≠ 1#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 0 (reg s 19)).write 1 (s.sp + 88)).read j = _
    simp [RegFile.read,RegFile.write,n0,n1]
  · change u.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  · change s.sp + 88 = _
    rw [h.sp,Buffers.offsetPtr,arg_eq,slot,BitVec.add_assoc];rfl

theorem moving_run (e : Loaded l a) (b : Bool)
    (h : Checkpoint a s r (if b then 180 else 216)) :
    ∃ t, Steps (buffers a).entry (movingTrace (buffers a) b) s t ∧
      MovingArgs a b t r ∧ arena a t = arena a s := by
  cases b
  · exact moving216 e h
  · exact moving180 e h

end Quic.StreamAcked.ARM64
