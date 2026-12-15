import Proofs.QuicStreamLostX86_64Link
namespace Quic.StreamLoss.X86_64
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

def RequestOK (c : Call os) (s : Cpu) :=
  RangesAdd.requestAt (bytes s.mem) (c.d.b.arg os.profile).toNat = StreamLost.lostRange c.d.s c.d.q

theorem packetOK (c : Call os) (s : Cpu) :
    RequestOK c (spill c (spill c (spill c (spill c s 40 c.d.start) 48 c.d.q.stop) 56 4) 0 (c.d.b.resume os.profile)) := by
  unfold RequestOK
  rw [spillView c _ (linkSpace os),spillView c _ (packet16 os),spillView c _ (packet8 os),spillView c _ (packet0 os)]
  have a : argumentOffset os.profile = 40 := by cases os <;> rfl
  have pack := c.d.packet (bytes s.mem)
  unfold Data.pack Data.cursor at pack
  rw [a] at pack
  refine Eq.trans ?_ pack
  have apart := c.d.argBounds.1
  rw [profileStack] at apart
  have pos : (slot c.d.b os.profile 0).toNat + 8 ≤ (c.d.b.arg os.profile).toNat := by
    rw [(pushAddress c).2,← frameIs os]
    exact apart
  have keep (m : Bytes) (n i : Nat) (hi : (c.d.b.arg os.profile).toNat ≤ i) :
      RangesAdd.readWord (HistoryReserve.Registered.put m (slot c.d.b os.profile 0) n) i =
      RangesAdd.readWord m i := by
    apply congrArg (BitVec.ofNat 64)
    apply HistoryReserve.Registered.readAgree (w := 8)
    intro j hj
    apply HistoryReserve.Registered.putOther
    change ¬ (_ ≤ _ ∧ i+j < (slot c.d.b os.profile 0).toNat+8)
    omega
  unfold RangesAdd.requestAt
  rw [keep _ _ _ (by omega),keep _ _ _ (by omega),keep _ _ _ (by omega)]
  rfl

end Quic.StreamLoss.X86_64
