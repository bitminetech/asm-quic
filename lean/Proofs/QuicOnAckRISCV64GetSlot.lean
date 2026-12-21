import Proofs.QuicOnAckRISCV64RecordPointer
import Proofs.QuicOnAckRingView

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)

-- Normalizing the count-dependent branch for this naming check exceeds the linter budget.
set_option linter.constructorNameAsVariable false
variable {ring : Ring} {i count : Nat}

def retireSlotLog (α : Type) (a : Invocation) :=
  ((retireGuardLog a.b).map Observation.step ++
    ((retireArgsLog a.b).map Observation.step ++ recordRoute α a .retire)) ++
    (retirePointerLog a.b).map Observation.step

theorem retireSlot (e : Loaded l a) (img : RecordImage a) (rest : Children RAMMachine)
    (h : Indexed (origin := origin) l a q k m u z (BitVec.ofNat 64 i) s 274) (view : RingView a.b u ring count) (ok : i < count) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a rest))
      (retireSlotLog rest.Log a) s t ∧
      Indexed (origin := origin) l a q k m u z (BitVec.ofNat 64 (i+1)) t 306 ∧ HasWord t 10 (slotPtr a.b ring i) := by
  obtain ⟨t,guard,ready⟩ := retireGuard e h (v := ringCount a.b u) rfl
  rw [view.size,view.index (Nat.le_of_lt ok),if_neg (Nat.not_le.mpr ok)] at ready
  obtain ⟨scan,word⟩ := view.lookup e.geometry ok
  obtain ⟨w,path,act,bank,pos,batch,sel⟩ := retireArgs e img rest ready scan
  rw [word] at bank
  obtain ⟨v,post,step,ptr⟩ := retirePointer e act bank pos batch sel
  rw [RingView.next] at step
  exact ⟨v,.append (.append (.block guard (retireGuardScope e)) path)
    (.block post (retirePointerScope e)),step,ptr⟩

theorem retireStop (e : Loaded l a)
    (h : Indexed (origin := origin) l a q k m u z (BitVec.ofNat 64 count) s 274) (view : RingView a.b u ring count) :
    ∃ t, Path engine .linuxRV a.b (retireGuardLog a.b) s t ∧ Sweep (origin := origin) l a q k m u z t 456 := by
  obtain ⟨t,guard,ready⟩ := retireGuard e h (v := ringCount a.b u) rfl
  rw [view.size,view.index (Nat.le_refl _),if_pos (Nat.le_refl _)] at ready
  exact ⟨t,guard,ready⟩

def growthSlotLog (α : Type) (a : Invocation) :=
  ((growthGuardLog a.b).map Observation.step ++
    ((growthArgsLog a.b).map Observation.step ++ recordRoute α a .growth)) ++
    (growthPointerLog a.b).map Observation.step

theorem growthSlot (e : Loaded l a) (img : RecordImage a) (rest : Children RAMMachine)
    (h : Indexed (origin := origin) l a q k m u z (BitVec.ofNat 64 i) s 544) (view : RingView a.b u ring count) (ok : i < count) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a rest))
      (growthSlotLog rest.Log a) s t ∧
      Indexed (origin := origin) l a q k m u z (BitVec.ofNat 64 (i+1)) t 576 ∧ HasWord t 10 (slotPtr a.b ring i) := by
  obtain ⟨t,guard,ready⟩ := growthGuard e h (v := ringCount a.b u) rfl
  rw [view.size,view.index (Nat.le_of_lt ok),if_neg (Nat.not_le.mpr ok)] at ready
  obtain ⟨scan,word⟩ := view.lookup e.geometry ok
  obtain ⟨w,path,act,bank,pos,batch,sel⟩ := growthArgs e img rest ready scan
  rw [word] at bank
  obtain ⟨v,post,step,ptr⟩ := growthPointer e act bank pos batch sel
  rw [RingView.next] at step
  exact ⟨v,.append (.append (.block guard (growthGuardScope e)) path)
    (.block post (growthPointerScope e)),step,ptr⟩

theorem growthStop (e : Loaded l a)
    (h : Indexed (origin := origin) l a q k m u z (BitVec.ofNat 64 count) s 544) (view : RingView a.b u ring count) :
    ∃ t, Path engine .linuxRV a.b (growthGuardLog a.b) s t ∧ Sweep (origin := origin) l a q k m u z t 638 := by
  obtain ⟨t,guard,ready⟩ := growthGuard e h (v := ringCount a.b u) rfl
  rw [view.size,view.index (Nat.le_refl _),if_pos (Nat.le_refl _)] at ready
  exact ⟨t,guard,ready⟩

end Quic.OnAck.RISCV64
