import Proofs.QuicStreamAckedARM64First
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


def Fixed (a : Invocation os) (s : State) : Prop :=
  s.vregs = a.initial.vregs ∧
  ∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 19#5 → j ≠ 20#5 → j ≠ 21#5 → j ≠ 22#5 →
    j ≠ 23#5 → j ≠ 24#5 → j ≠ 29#5 → j ≠ 30#5 → s.regs.read j = a.initial.regs.read j

structure Boot (a : Invocation os) (s : State) : Prop where
  pc : s.pc = (buffers a).entry + 20
  running : s.status = .Running
  sp : s.sp = frame (buffers a)
  state : reg s 0 = (buffers a).state
  arg : reg s 1 = (buffers a).request
  fixed : Fixed a s
  spills : Spills (buffers a) a.initial s.mem
  writes : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

theorem boot (e : Loaded l a) :
    ∃ s, Steps (buffers a).entry (firstTrace (buffers a)) a.initial s ∧ Boot a s := by
  obtain ⟨spills,writes⟩ := saved e.geometry a.initial a.initial.mem
  obtain ⟨path,pc,sp,running,mem⟩ := first_run e
  rw [← mem] at spills writes
  refine ⟨_,path,pc,running,sp,rfl,rfl,?_,spills,writes⟩
  refine ⟨rfl,?_⟩
  intro j _ _ _ _ _ _ _ ne _
  change (a.initial.regs.write 29 (frame (buffers a))).read j = _
  simp [RegFile.read,RegFile.write,ne]

structure Saved (p : Buffers) (s : State) (v : Address) (m : Memory) : Prop extends Spills p s m where
  offset : m.read64 (slot p 88) = v

theorem save_offset (g : Geometry os.profile p) {m : Memory} (h : Spills p s m) (v : Address) :
    Saved p s v (m.write64 (slot p 88) v) := by
  constructor
  · constructor
    · exact (stack_keep g m 0 88 (by decide) (by decide) (by decide) v).trans h.saved29
    · exact (stack_keep g m 8 88 (by decide) (by decide) (by decide) v).trans h.saved30
    · exact (stack_keep g m 16 88 (by decide) (by decide) (by decide) v).trans h.saved19
    · exact (stack_keep g m 24 88 (by decide) (by decide) (by decide) v).trans h.saved20
    · exact (stack_keep g m 32 88 (by decide) (by decide) (by decide) v).trans h.saved21
    · exact (stack_keep g m 40 88 (by decide) (by decide) (by decide) v).trans h.saved22
    · exact (stack_keep g m 48 88 (by decide) (by decide) (by decide) v).trans h.saved23
    · exact (stack_keep g m 56 88 (by decide) (by decide) (by decide) v).trans h.saved24
  · exact stack_written g m 88 (by decide) v

end Quic.StreamAcked.ARM64
