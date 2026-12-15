import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Arguments

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem releaseBlock {base want order : Nat}
    (ok : selection c.d.l.resources = some (want,order,base))
    (h : Invariant c .release (acquired c.d.a c.d.l.cap base want) s) :
    Reaches c s (.release base want order) .success (replacement c.d.l ok).bytes := by
  obtain ⟨ready,pc,state,old⟩ := h
  have hs : At c (acquired c.d.a c.d.l.cap base want) 88 s := ⟨ready,pc⟩
  let x := BitVec.ofNat 64 c.d.key.g.old
  have val : x.toNat = payload c.d.a.historyBlock := by
    change (BitVec.ofNat 64 (payload c.d.a.historyBlock)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (oldFits c.d)]
  have f : ScratchSlot os.profile 112 := by
    have eq : argumentOffset os.profile + 16 = 112 := by cases os <;> rfl
    rw [← eq];exact releaseSlot _
  obtain ⟨p₁,h₁⟩ := moveAt 0 22 hs (by decide) (by decide +kernel) (x := x) old rfl
  obtain ⟨p₂,h₂⟩ := spillAt 0 h₁ (by decide) (by decide +kernel) f (x := x) rfl
  obtain ⟨p₃,h₃⟩ := addressAt 1 112 h₂ (by decide) (by decide +kernel)
    (i := argumentOffset os.profile + 16) (by cases os <;> rfl) rfl
  obtain ⟨p₄,h₄⟩ := moveAt 0 27 h₃ (by decide) (by decide +kernel) (x := c.d.b.state) state rfl
  have rq : HeapFree.Registered.offsetWord (bytes (spill c s 112 x).mem) c.d.freeBuffers =
      payload c.d.a.historyBlock := by
    unfold HeapFree.Registered.offsetWord Data.freeBuffers
    dsimp only
    rw [show argumentOffset os.profile + 16 = 112 by cases os <;> rfl,spillRead c s f,val]
  obtain ⟨t,ht,tail,bound⟩ := releaseTail ok h₄ rfl rfl rq
  exact finishBlock ht (p₁.cons (p₂.cons (p₃.cons (p₄.cons tail)))) bound


end Quic.HistoryReserve.ARM64
