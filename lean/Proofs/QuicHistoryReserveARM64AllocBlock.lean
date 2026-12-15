import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Scale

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

theorem allocateBlock (small : c.d.a.requestSlots ≤ c.d.a.heap.bytes)
    (h : Invariant c .allocate c.d.a.readByte s) :
    Reaches c s .allocate .allocated ((response c.d.a).after c.d.a.readByte) := by
  obtain ⟨ready,pc,state,_,trailer,old,_,count,src,n⟩ := h
  have hs : At c c.d.a.readByte 54 s := ⟨ready,pc⟩
  let x := BitVec.ofNat 64 (requestBytes c.d.a)
  have sz : argumentOffset os.profile = 96 := by cases os <;> rfl
  have f := argumentSlot os.profile
  rw [sz] at f
  obtain ⟨p₀,h₀⟩ := scaleRequest hs n
  obtain ⟨p₁,h₁⟩ := spillAt 0 h₀ (by decide) (by decide +kernel) f (x := x) rfl
  obtain ⟨p₂,h₂⟩ := moveAt 0 27 h₁ (by decide) (by decide +kernel) (x := c.d.b.state) state rfl
  obtain ⟨p₃,h₃⟩ := addressAt 1 96 h₂ (by decide) (by decide +kernel)
    (i := argumentOffset os.profile) (by cases os <;> rfl) rfl
  obtain ⟨p₄,h₄⟩ := addressAt 2 104 h₃ (by decide) (by decide +kernel)
    (i := argumentOffset os.profile+8) (by cases os <;> rfl) rfl
  have req : HeapAlloc.Registered.requestWord (bytes (spill c s 96 x).mem) c.d.allocBuffers =
      requestBytes c.d.a := by
    unfold HeapAlloc.Registered.requestWord Data.allocBuffers
    dsimp only
    rw [sz,spillRead c s f];exact scaledFits _ small
  obtain ⟨t,ht,tail,bound⟩ := allocTail h₄ rfl rfl rfl state trailer old count src req
  have path := Route.append p₀ (p₁.cons (p₂.cons (p₃.cons (p₄.cons tail))))
  exact finishBlock ht path bound


end Quic.HistoryReserve.ARM64
