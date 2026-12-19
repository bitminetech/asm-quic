import Proofs.QuicAckFrameTag
import Proofs.QuicAckFrameARM64Limit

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

structure ToTag (a : Invocation os) (x : Input) (s : State) : Prop where
  cursor : Cursor a s 0 (selected x).length
  view : SamePacket a.b (original a) (bytes s.mem)
  address : reg s 0 = dest a.b x.start
  tag : reg s 10 = 2
def counterLog (b : Buffers) : List Event :=
  [⟨b.entry + 84,4,[]⟩,
   ⟨b.entry + 88,4,[]⟩]

theorem toTag (e : Loaded l a) (p21 : At a s 84) (q : Limited a x s) :
    ∃ t, Runs a (counterLog a.b) s t ∧ At a t 92 ∧ ToTag a x t := by
  let u22 := op8b090260 s
  have r21 := site21 e p21
  have p22 : At a u22 88 := by
    refine ⟨?_,p21.live,p21.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p21.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  let u23 := op5280004a u22
  have r22 := site22 e p22
  have p23 : At a u23 92 := by
    refine ⟨?_,p22.live,p22.frame⟩
    change u22.pc + BitVec.ofNat 64 4 = _
    rw [p22.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  refine ⟨u23,r21.append r22,p23,⟨⟨q.core.saved,q.core.sp,q.core.state,q.core.request,q.core.answer,q.core.vector,?_⟩,q.slot,q.amount⟩,q.view,?_,rfl⟩
  · intro j hj
    refine Eq.trans ?_ (q.core.fixed j hj)
    change ((s.regs.write 0 _).write 10 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 0 by rcases hj with rfl|q <;> bv_omega),
      if_neg (show j ≠ 10 by rcases hj with rfl|q <;> bv_omega)]

  · change reg s 19 + reg s 9 = _
    rw [q.core.state,q.start];rfl

theorem counterScope (e : Loaded l a) :
    Scoped os.profile a.b (counterLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold counterLog
  refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.ARM64
