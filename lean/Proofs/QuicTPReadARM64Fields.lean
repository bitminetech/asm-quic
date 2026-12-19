import Proofs.QuicTPReadARM64Staged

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
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def tokenBitLog (b : Buffers) : List Event := [⟨b.entry+1152,4,[]⟩]

theorem tokenBit (e : Loaded l a) (c : Children Arm64.State) (h : PublishAt a s 1152 m q 9) :
    ∃ t, Route engine os.profile a.b c ((tokenBitLog a.b).map Observation.step) s t ∧
      PublishAt a t (if q.token.isSome then 1156 else 1176) m q 9 := by
  have scope : Scoped os.profile a.b (tokenBitLog a.b) :=
    .cons (e.geometry.observed (d := 1152) (by rw [size os];decide) (by decide) noAccess) .empty
  refine ⟨_,.block (commitOpStep0 e h.frame h.live h.pc) scope,?_⟩
  have cond : ((reg s 23).setWidth 32).getLsbD 2 = q.token.isSome := by
    rw [h.seen,BitVec.getLsbD_setWidth,mask_lookup _ _ (by decide)]
    simp [← h.mem.prepared.tracked.token]
  unfold commitOp0
  rw [cond]
  cases q.token.isSome <;> simp only [Bool.false_eq_true,if_true,if_false]
  · refine ⟨h.frame,h.live,?_,h.sp,h.conn,h.seen,h.ambient,h.base,h.mem⟩
    change s.pc + 24 = _
    rw [h.pc,BitVec.add_assoc];rfl
  · refine ⟨h.frame,h.live,?_,h.sp,h.conn,h.seen,h.ambient,h.base,h.mem⟩
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl

end Quic.TPRead.ARM64
