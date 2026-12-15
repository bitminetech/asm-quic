import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Arguments

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

theorem releaseBlock {base want order : Nat}
    (ok : selection c.d.l.resources = some (want,order,base))
    (h : Invariant c .release (acquired c.d.a c.d.l.cap base want) s) :
    Reaches c s (.release base want order) .success (replacement c.d.l ok).bytes := by
  obtain ⟨ready,pc,state,old⟩ := h
  have hs : At c (acquired c.d.a c.d.l.cap base want) 423 s := ⟨ready,pc⟩
  let x := BitVec.ofNat 64 c.d.key.g.old
  have val : x.toNat = payload c.d.a.historyBlock := by
    change (BitVec.ofNat 64 (payload c.d.a.historyBlock)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (oldFits c.d)]
  have f : ScratchSlot os.profile (8+48) := by
    have eq : argumentOffset os.profile + 16 = 8+48 := by cases os <;> rfl
    rw [← eq];exact releaseSlot _
  obtain ⟨p₁,h₁⟩ := moveAt .rdi .r13 hs 108 (by decide) rfl rfl (x := x) old rfl
  obtain ⟨p₂,h₂⟩ := spillAt .rdi 48 h₁ 109 (by decide) rfl rfl f (x := x) rfl
  obtain ⟨p₃,h₃⟩ := addressAt .rsi 48 h₂ 110 (by decide) rfl rfl rfl
  obtain ⟨p₄,h₄⟩ := moveAt .rdi .r15 h₃ 111 (by decide) rfl rfl (x := c.d.b.state) state rfl
  have ptr : Offset (fp c.d.b) 48 = c.d.freeBuffers.offset := by
    change _ = slot c.d.b os.profile (argumentOffset os.profile+16)
    unfold slot
    rw [stackFrame,show argumentOffset os.profile = 40 by cases os <;> rfl]
    simp only [Offset,fp,stack];bv_omega
  have rq : HeapFree.Registered.offsetWord (bytes (spill c s (8+48) x).mem) c.d.freeBuffers =
      payload c.d.a.historyBlock := by
    unfold HeapFree.Registered.offsetWord Data.freeBuffers
    dsimp only
    rw [show argumentOffset os.profile + 16 = 8+48 by cases os <;> rfl,spillRead c s f,val]
  obtain ⟨t,ht,tail,bound⟩ := releaseTail ok h₄ rfl ptr rq
  exact finishBlock ht (p₁.cons (p₂.cons (p₃.cons (p₄.cons tail)))) bound


end Quic.HistoryReserve.X86_64
