import Proofs.QuicHandshakeCompleteARM64Control
import Proofs.QuicHandshakeCompleteGeometry

namespace Quic.HandshakeComplete.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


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

end Quic.HandshakeComplete.Machine.ARM64
