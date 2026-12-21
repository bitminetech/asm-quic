import Proofs.QuicOnAckARM64SamplePath
import Proofs.QuicOnAckARM64DetectionSites

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def detectGateLog (b : Buffers) : List Event :=
  [⟨b.entry+616,4,[]⟩]

theorem detectGateScope (e : Loaded l a) : Scoped os.profile a.b (detectGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 616)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


private theorem ackBit (v : Address) : v.getLsbD 0 = false ↔ v &&& 1 = 0 := by
  constructor
  · intro low
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases eq : i = 0
    · subst i;simpa using low
    · simp [BitVec.getLsbD_and,BitVec.getLsbD_one,eq,Ne.symm eq]
  · intro hit
    have eq := congrArg (fun a : Address => a.getLsbD 0) hit
    simpa using eq

theorem detectGate (e : Loaded l a) (h : Sweep a q k m u z s 616) :
    ∃ t, Path engine os.profile a.b (detectGateLog a.b) s t ∧
      Sweep a q k m u z t (if z.flags &&& 1 = 0 then 824 else 620) := by
  have act := h.active
  let u0 := s
  have r0 := at_inst616 e act.frame act.live act.pc
  simp only [inst616,h.batch,ackBit] at r0
  by_cases take : z.flags &&& 1 = 0
  · rw [if_pos take] at r0 ⊢
    have target : s.pc+208 = a.b.entry+824 := by rw [act.pc,BitVec.add_assoc];rfl
    rw [target] at r0
    exact ⟨_,r0,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩
  · rw [if_neg take] at r0 ⊢
    have target : s.pc+4 = a.b.entry+620 := by rw [act.pc,BitVec.add_assoc];rfl
    rw [target] at r0
    exact ⟨_,r0,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩

end Quic.OnAck.ARM64
