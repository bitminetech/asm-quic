import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64ConnOps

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

theorem initRing (h : Invariant c .pressure c.d.a.readByte s) :
    Reaches c s .ringInit (.ring 0) c.d.a.readByte := by
  obtain ⟨ready,pc,r₁,r₂,r₃,r₄,r₅,r₆,conn,base⟩ := h
  have hs : At c c.d.a.readByte 24 s := ⟨ready,pc⟩
  have hd := (connSpan c.d).part (w := 8) 2208 (by decide) (by decide)
  have ln := (connSpan c.d).part (w := 8) 2216 (by decide) (by decide)
  obtain ⟨p₁,h₁⟩ := loadWordAt 20 12 2208 hs (by decide) (by decide +kernel)
    (by rw [conn];exact offPlus _ _ 2208) hd rfl
  obtain ⟨p₂,h₂⟩ := loadWordAt 20 13 2216 h₁ (by decide) (by decide +kernel)
    (by change reg s 20 + 2216 = _;rw [conn];exact offPlus _ _ 2216) ln rfl
  obtain ⟨p₃,h₃⟩ := plusAt 12 9 12 7 h₂ (by decide) (by decide +kernel)
    (v := Offset c.d.b.state (c.d.key.g.slot 0))
    (by
      change reg s 9 + (word c.d.a.readByte (c.d.key.g.connection+2208) <<< (7 : Nat)) = _
      rw [base,ringHeadField];exact firstSlot c.d) rfl
  obtain ⟨p₄,h₄⟩ := plusAt 25 27 22 0 h₃ (by decide) (by decide +kernel)
    (v := Offset c.d.b.state c.d.key.g.old)
    (by change reg s 27 + (reg s 22 <<< (0 : Nat)) = _;rw [r₁,r₄];simp [Offset]) rfl
  rw [← offPlus c.d.b.state c.d.key.g.connection 2208] at p₁
  rw [← offPlus c.d.b.state c.d.key.g.connection 2216] at p₂
  exact finishBlock ⟨h₄.1,h₄.2,r₁,r₂,r₃,r₄,r₅,r₆,base,rfl,countField c.d,rfl⟩
    (p₁.cons (p₂.cons (p₃.cons p₄))) trivial

end Quic.HistoryReserve.ARM64
