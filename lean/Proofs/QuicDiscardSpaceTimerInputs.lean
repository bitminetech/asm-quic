import Proofs.QuicDiscardSpaceTimerFields

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.SetLossTimer.RFC9002 (inputsAt)
open Quic.SetLossTimer (spaceBase spaceLossOffset spaceFlightOffset spaceSentOffset)
open Quic.HeapAlloc.Registered (offset_nat)
set_option maxHeartbeats 800000
set_option maxRecDepth 18000

variable {p : Buffers} {pr : Profile} {mem : Bytes}

theorem match_public (read ref : Address → Address) (conn : Address) (c : Nat)
    (now : Address) (clock : read now = ref 208)
    (field : ∀ i : Nat, i ∈ publicSlots →
      read (conn + BitVec.ofNat 64 i) = ref (BitVec.ofNat 64 c + BitVec.ofNat 64 i)) :
    inputsAt read conn now = inputsAt ref (BitVec.ofNat 64 c) 208 := by
  have spaceWords (space : SetLossTimer.Space) :
      SetLossTimer.SpaceRecovery.mk
        (read (spaceBase conn space + spaceLossOffset))
        (read (spaceBase conn space + spaceFlightOffset))
        (read (spaceBase conn space + spaceSentOffset)) =
      SetLossTimer.SpaceRecovery.mk
        (ref (spaceBase (BitVec.ofNat 64 c) space + spaceLossOffset))
        (ref (spaceBase (BitVec.ofNat 64 c) space + spaceFlightOffset))
        (ref (spaceBase (BitVec.ofNat 64 c) space + spaceSentOffset)) := by
    cases space <;> simp only [spaceBase,BitVec.add_assoc] <;> congr 1
    · exact field 400 (by decide)
    · exact field 832 (by decide)
    · exact field 408 (by decide)
    · exact field 896 (by decide)
    · exact field 1328 (by decide)
    · exact field 904 (by decide)
    · exact field 1392 (by decide)
    · exact field 1824 (by decide)
    · exact field 1400 (by decide)
  unfold inputsAt SetLossTimer.recovery
  congr 1
  · congr 1
    · exact funext spaceWords
    · exact field 8 (by decide)
    · exact field 16 (by decide)
    · exact field 72 (by decide)
    · exact field 2272 (by decide)
    · exact field 2280 (by decide)
    · exact field 2096 (by decide)
    · exact field 2296 (by decide)
  · exact field 2352 (by decide)
  · exact field 2360 (by decide)
  · simp only [spaceBase,BitVec.add_assoc]
    exact field 856 (by decide)

theorem timer_inputs (a : Input mem p) (g : Geometry pr p) (m : Bytes)
    (read : Address → Address)
    (atField : ∀ v i, Field p v i → read v = RangesAdd.readWord m i) :
    inputsAt read (ptrConn mem p) (p.state + 208) = timerInput m (connIndex mem p) := by
  let c := connIndex mem p
  let conn := ptrConn mem p
  let ref := fun w : Address => BitVec.ofNat 64 (DropSpaceRecords.readWord m w.toNat)
  have words (i : Nat) :
      RangesAdd.readWord m i = BitVec.ofNat 64 (DropSpaceRecords.readWord m i) := by
    rw [← BitVec.setWidth_eq (RangesAdd.readWord m i),← BitVec.ofNat_toNat,StreamAdvance.wordNat]
    rfl
  have clock : read (p.state + 208) = ref 208 := (atField _ _ a.clock).trans (words 208)
  have field (i : Nat) (fit : i+8 ≤ 2520) (al : i%8=0) :
      read (conn + BitVec.ofNat 64 i) = ref (BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
    have room := (full a).2
    have valid : p.state.toNat + p.extent ≤ 2^64 := g.stateValid
    have bound : c+i < 2^64 := by unfold c; omega
    unfold ref
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
    exact (atField _ _ (a.connField i fit al)).trans (words _)
  exact match_public read ref conn c (p.state + 208) clock fun i h =>
    field i (public_slot_bounds h).1 (public_slot_bounds h).2

end Quic.DiscardSpace.Registered
