import Proofs.QuicTPReadARM64PayloadSites
import Proofs.QuicTPReadSpan

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {first : Address} {body : Wire} {id n : Varint}

def payloadLog (b : Buffers) : List Event :=
  [⟨b.entry+348,4,[]⟩,
   ⟨b.entry+352,4,[]⟩,
   ⟨b.entry+356,4,[]⟩,
   ⟨b.entry+360,4,[]⟩]

theorem payloadScope (e : Loaded l a) : Scoped os.profile a.b (payloadLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 348)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 356)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 360)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def resumeLoopLog (b : Buffers) : List Event :=
  [⟨b.entry+1068,4,[]⟩,
   ⟨b.entry+1072,4,[]⟩]

theorem resumeLoopScope (e : Loaded l a) : Scoped os.profile a.b (resumeLoopLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1068)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1072)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

/-- Live operands shared by the known-field dispatch and the unknown-ID skip. -/
structure Payload (a : Invocation os) (s : Arm64.State) (first : Address) (id n : Varint) : Prop where
  key : reg s 24 = BitVec.ofNat 64 id.val
  len : reg s 25 = BitVec.ofNat 64 n.val
  finish : reg s 26 = first + BitVec.ofNat 64 n.val

theorem setupPayload (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 348 cur wire q)
    (remaining : Remaining a.b (bytes a.initial.mem) first body)
    (src : reg s 0 = first)
    (len : reg s 25 = BitVec.ofNat 64 n.val)
    (tag : reg s 24 = BitVec.ofNat 64 id.val) :
    ∃ t, Route engine os.profile a.b c ((payloadLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 16 < id.val then 1068 else 364) first body q ∧
      Payload a t first id n := by
  have p0 := h.pc
  have r0 := payloadOpStep0 (s := s) e h.frame h.live p0
  let u1 := payloadOp0 s
  have p1 : u1.pc = a.b.entry + 352 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := payloadOpStep1 (s := u1) e h.frame h.live p1
  let u2 := payloadOp1 u1
  have p2 : u2.pc = a.b.entry + 356 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := payloadOpStep2 (s := u2) e h.frame h.live p2
  let u3 := payloadOp2 u2
  have p3 : u3.pc = a.b.entry + 360 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := payloadOpStep3 (s := u3) e h.frame h.live p3
  have last : reg u3 26 = first + BitVec.ofNat 64 n.val := by
    change reg s 25 + reg s 0 = _
    rw [len,src,BitVec.add_comm]
  have path : Path engine os.profile a.b (payloadLog a.b) s (payloadOp3 u3) := by
    have steps := r0.append (r1.append (r2.append (r3)))
    exact steps
  have cond : ConditionHolds .HI u3.pstate = decide (16 < id.val) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 24) (~~~16#64) true).2 = _
    rw [cmpHI,tag,number_nat];rfl
  have run := Route.block (c := c) path (payloadScope e)
  unfold payloadOp3 at run
  rw [cond] at run
  by_cases unknown : 16 < id.val
  · simp only [decide_eq_true_eq,if_pos unknown] at run ⊢
    have target : u3.pc + 708 = a.b.entry + 1068 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,src,h.stop,h.seen,h.ambient,h.mem.move remaining⟩,
      tag,len,last⟩
  · simp only [decide_eq_true_eq,if_neg unknown] at run ⊢
    have target : u3.pc + 4 = a.b.entry + 364 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,src,h.stop,h.seen,h.ambient,h.mem.move remaining⟩,
      tag,len,last⟩

end Quic.TPRead.ARM64
