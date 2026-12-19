import Proofs.QuicAckFrameARM64Guard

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

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

variable {prev : Interval} {rs : List Interval}
def backLog (b : Buffers) : List Event :=
  [⟨b.entry + 620,4,[]⟩,
   ⟨b.entry + 624,4,[]⟩]

theorem backStep (e : Loaded l a) (p155 : At a s 620) (q : Accum a x i (n+1) bs s) :
    ∃ t, Runs a (backLog a.b) s t ∧ At a t 448 ∧ Accum a x i n bs t := by
  have dec : BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1 : Address)
  let u156 := opd10006f7 s
  have r155 := site155 e p155
  have p156 : At a u156 624 := by
    refine ⟨?_,p155.live,p155.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p155.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have r156 := site156 e p156
  have landing : u156.pc + (-176) = a.b.entry + BitVec.ofNat 64 448 := by
    rw [p156.pc,BitVec.add_assoc];rfl
  unfold op17ffffd4 at r156
  rw [landing] at r156
  refine ⟨_,r155.append r156,⟨rfl,p156.live,p156.frame⟩,⟨⟨q.cursor.saved,q.cursor.sp,q.cursor.state,q.cursor.request,q.cursor.answer,q.cursor.vector,?_⟩,q.cursor.slot,?_⟩,q.pkt,q.next⟩
  · intro j hj
    refine Eq.trans ?_ (q.cursor.fixed j hj)
    change (s.regs.write 23 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 23 by rcases hj with rfl|q <;> bv_omega)]

  · change reg s 23 - 1 = _
    rw [q.cursor.left,dec]

theorem backScope (e : Loaded l a) :
    Scoped os.profile a.b (backLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold backLog
  refine Scoped.cons (g.observed (d := 620) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 624) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.ARM64
