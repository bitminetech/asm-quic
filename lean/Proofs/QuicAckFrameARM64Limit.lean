import Proofs.QuicAckFrameARM64Count

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

structure Limited (a : Invocation os) (x : Input) (s : State) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes s.mem)
  slot : reg s 21 = rangeAt a.b 0
  start : reg s 9 = (BitVec.ofNat 64 x.start)
  amount : reg s 23 = (BitVec.ofNat 64 (selected x).length)

def limitLog (b : Buffers) (_ : Input) : List Event :=
  [⟨b.entry + 80,4,[]⟩]

theorem limit (e : Loaded l a) (_h : Inputs a.b (original a) x)
    (p : At a s 80) (q : Measured a x s) :
    ∃ t, Runs a (limitLog a.b x) s t ∧ At a t 84 ∧ Limited a x t := by
  let t := op9a8a92f7 s
  have r := site20 e p
  refine ⟨t,r,⟨?_,p.live,p.frame⟩,⟨q.core.saved,q.core.sp,q.core.state,q.core.request,q.core.answer,q.core.vector,?_⟩,q.view,q.slot,q.start,?_⟩
  · change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  · intro j hj
    refine Eq.trans ?_ (q.core.fixed j hj)
    change (s.regs.write 23 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 23 by rcases hj with rfl|q <;> bv_omega)]

  · change (if ConditionHolds .LS s.pstate then reg s 23 else reg s 10) = _
    rw [q.flag,q.values,q.capacity,selected_count]
    by_cases h : x.rest.length ≤ available x
    · rw [if_pos (decide_eq_true h),Nat.min_eq_right h]
    · rw [if_neg (by simpa using h),Nat.min_eq_left (by omega)]

theorem limitScope (e : Loaded l a) (x : Input) :
    Scoped os.profile a.b (limitLog a.b x) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold limitLog
  refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.ARM64
