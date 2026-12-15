import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Pointers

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

def descriptorEvents (k : Public) :=
  [cpu k 19 (some (.read,(Offset k.b.state k.g.trailer),16)),
       cpu k 20 (some (.read,(Offset (Offset k.b.state k.g.trailer) 16),8))]

theorem readDescriptor (h : At c c.d.a.readByte 19 s) (regs : Pointers c s) :
    ∃ t, At c c.d.a.readByte 21 t ∧ Registers c t .pressure ∧
      Route c s (descriptorEvents c.d.key) t := by
  obtain ⟨state,slots,conn,sent,ptr⟩ := regs
  have span := trailerSpan c.d
  obtain ⟨p,hp⟩ := loadPairAt 21 22 23 0 h (by decide) (by decide +kernel)
    (by rw [ptr];simp) (span.take (by decide)) rfl
  obtain ⟨q,hq⟩ := loadWordAt 21 24 16 hp (by decide) (by decide +kernel)
    (by change reg s 21 + 16 = _;rw [ptr];exact offPlus _ _ 16)
    (span.part 16 (by decide) (by decide)) rfl
  rw [← offPlus c.d.b.state c.d.key.g.trailer 16] at q
  exact ⟨_,hq,⟨state,slots,ptr,trailerOld c.d,trailerCapacity c.d,trailerLength c.d,conn,sent⟩,
    p.cons q⟩

end Quic.HistoryReserve.ARM64
