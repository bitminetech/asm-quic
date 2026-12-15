import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64At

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

variable {data next : Bytes} {dest cap i : Nat}

def recordEvents (d : Data os.profile) (dest i : Nat) :=
  [cpu d.key 76 (some (.read,(Offset d.b.state (d.key.g.source + 24*i)),16)),
       cpu d.key 77 (some (.read,(Offset (Offset d.b.state (d.key.g.source + 24*i)) 16),8)),
       cpu d.key 78 (some (.write,(Offset d.b.state (dest + 24*i)),16)),
       cpu d.key 79 (some (.write,(Offset (Offset d.b.state (dest + 24*i)) 16),8))]

theorem copyData (it : Iteration c.d dest i data next) (h : At c data 76 s)
    (regs : Registers c s (.copying dest cap i)) :
    ∃ t, At c next 80 t ∧ Registers c t (.copying dest cap i) ∧
      Route c s (recordEvents (os := os) c.d dest i) t := by
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,dst,n⟩ := regs
  let a := c.d.key.g.source + 24*i
  let b := dest + 24*i
  have ha : Span c.d a 24 := it.src
  have hb : Span c.d b 24 := it.dst
  rw [← it.step]
  have sa : reg s 25 = Offset c.d.b.state a := src
  have sb : reg s 9 = Offset c.d.b.state b := dst
  obtain ⟨p₁,h₁⟩ := loadPairAt 25 11 12 0#64 h (by decide) (by decide +kernel)
    (by rw [sa];simp) (ha.take (by decide)) rfl
  obtain ⟨p₂,h₂⟩ := loadWordAt 25 13 16 h₁ (by decide) (by decide +kernel)
    (by change reg s 25 + 16 = _;rw [sa];exact offPlus _ _ 16) (ha.part 16 (by decide) (by decide)) rfl
  obtain ⟨p₃,h₃⟩ := storePairAt 9 11 12 0#64 h₂ (by decide) (by decide +kernel)
    (by change reg s 9 + 0#64 = _;rw [sb];simp) (hb.take (by decide))
    (x := word data a) (y := word data (a+8)) rfl rfl
  obtain ⟨p₄,h₄⟩ := storeWordAt 9 13 16 h₃ (by decide) (by decide +kernel)
    (by change reg s 9 + 16 = _;rw [sb];exact offPlus _ _ 16) (hb.part 16 (by decide) (by decide))
    (x := word data (a+16)) rfl
  rw [wordNat,wordNat,wordNat] at h₄
  refine ⟨_,h₄,⟨r₁,r₂,r₃,r₄,r₅,r₆,src,dst,n⟩,?_⟩
  unfold recordEvents
  rw [offPlus,offPlus]
  exact p₁.cons (p₂.cons (p₃.cons p₄))


end Quic.HistoryReserve.ARM64
