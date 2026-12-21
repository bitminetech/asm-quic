import Proofs.QuicOnAckARM64RecordPointer
import Proofs.QuicOnAckRingView

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)

-- Normalizing the count-dependent branch for this naming check exceeds the linter budget.
set_option linter.constructorNameAsVariable false
variable {ring : Ring} {i count : Nat}

def retireSlotLog (α : Type) (a : Invocation os) :=
  ((retireGuardLog a.b).map Observation.step ++
    ((retireArgsLog os.profile a.b).map Observation.step ++ recordRoute α a .retire)) ++
    (retirePointerLog os.profile a.b).map Observation.step

theorem retireSlot (e : Loaded l a) (img : RecordImage a) (rest : Children Arm64.State)
    (h : Indexed a q k m u z (BitVec.ofNat 64 i) s 324) (view : RingView a.b u ring count) (ok : i < count) :
    ∃ t, Route engine os.profile a.b (spaceChildren a (recordChildren a rest))
      (retireSlotLog rest.Log a) s t ∧
      Indexed a q k m u z (BitVec.ofNat 64 (i+1)) t 372 ∧ reg t 0 = (slotPtr a.b ring i) := by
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
    (h : Indexed a q k m u z (BitVec.ofNat 64 count) s 324) (view : RingView a.b u ring count) :
    ∃ t, Path engine os.profile a.b (retireGuardLog a.b) s t ∧ Sweep a q k m u z t 536 := by
  obtain ⟨t,guard,ready⟩ := retireGuard e h (v := ringCount a.b u) rfl
  rw [view.size,view.index (Nat.le_refl _),if_pos (Nat.le_refl _)] at ready
  exact ⟨t,guard,ready⟩

def growthSlotLog (α : Type) (a : Invocation os) :=
  ((growthGuardLog a.b).map Observation.step ++
    ((growthArgsLog os.profile a.b).map Observation.step ++ recordRoute α a .growth)) ++
    (growthPointerLog os.profile a.b).map Observation.step

theorem growthSlot (e : Loaded l a) (img : RecordImage a) (rest : Children Arm64.State)
    (h : Indexed a q k m u z (BitVec.ofNat 64 i) s 644) (view : RingView a.b u ring count) (ok : i < count) :
    ∃ t, Route engine os.profile a.b (spaceChildren a (recordChildren a rest))
      (growthSlotLog rest.Log a) s t ∧
      Indexed a q k m u z (BitVec.ofNat 64 (i+1)) t 692 ∧ reg t 0 = (slotPtr a.b ring i) := by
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
    (h : Indexed a q k m u z (BitVec.ofNat 64 count) s 644) (view : RingView a.b u ring count) :
    ∃ t, Path engine os.profile a.b (growthGuardLog a.b) s t ∧ Sweep a q k m u z t 748 := by
  obtain ⟨t,guard,ready⟩ := growthGuard e h (v := ringCount a.b u) rfl
  rw [view.size,view.index (Nat.le_refl _),if_pos (Nat.le_refl _)] at ready
  exact ⟨t,guard,ready⟩

end Quic.OnAck.ARM64
