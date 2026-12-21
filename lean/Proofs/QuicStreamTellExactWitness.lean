import Proofs.QuicStreamTellExample

import Proofs.QuicStreamTellOpenMode

namespace Quic.StreamTell.Registered.Example.Exact

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

/-- OPEN and FIN use every unreserved byte and retire the stream. -/
def imageBytes (v : Bool) (i : Nat) : UInt8 :=
  if 968 ≤ i ∧ i < 1480 then 255 else
  if 4024 ≤ i ∧ i < 4032 then 255 else
  if 4032 ≤ i ∧ i < 4040 then (if v then 4 else 0) else
  if i = 4040 then (if v then 24 else 47) else
  if i = 4048 then (if v then 67 else 66) else
  if i = 0 then 64 else
  if i = 1 then 32 else
  if i = 912 then 200 else
  if i = 913 then 5 else
  if i = 920 then 1 else
  if i = 928 then 160 else
  if i = 929 then 15 else
  if i = 936 then 1 else
  if i = 945 then 32 else
  if i = 952 then 64 else
  if i = 960 then 64 else
  if i = 1484 then 1 else
  if i = 4004 then 1 else
  if i = 8192 then 6 else
  if i = 0x3000 then 200 else
  if i = 0x3001 then 5 else
  if i = 0x3008 then 160 else
  if i = 0x3009 then 15 else
  if i = 0x3010 then 40 else
  if i = 0x4000 then 128 else
  if i = 0x4008 then 24 else 0

def memory (v : Bool) : Bytes := fun j => imageBytes v (j - 0x1000000)

theorem emptyHeads (v : Bool) (order : Nat) (h : order < 64) :
    readLE (imageBytes v) (headField order) 8 = noBlock := by
  have eq : readLE (fun _ => 255) 0 8 = noBlock := by decide +kernel
  refine Eq.trans (Quic.StreamDropRx.readLE_agree ?_) eq
  intro i hi
  unfold imageBytes headField
  rw [if_pos (by omega)]

def heap (v : Bool) : Heap (imageBytes v) 8256 where
  start := 8192
  top := 6
  blocks := [⟨0,6,false⟩]
  freeList := fun _ => []
  sizeWord := by cases v <;> decide +kernel
  startWord := by cases v <;> decide +kernel
  size := by cases v <;> decide +kernel
  minimum := by decide
  maximum := by decide
  startAligned := by decide
  containsHeap := by decide
  uniqueBlock := by decide
  complete := by
    intro i hi
    refine ⟨⟨0,6,false⟩,by simp,⟨Nat.zero_le _,hi⟩,?_⟩
    intro b hb _
    exact List.mem_singleton.mp hb
  headers := by
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨by decide,by decide,by decide,by decide,by cases v <;> decide +kernel,by cases v <;> decide +kernel⟩
  used := by cases v <;> decide +kernel
  listed := by intro order; simp
  heads := emptyHeads v
  links := by simp

theorem arena (p : Profile) (v : Bool) :
    localBytes (layout p) (memory v) = imageBytes v := by
  funext j
  change imageBytes v (0x1000000+j-0x1000000) = _
  rw [Nat.add_sub_cancel_left]

theorem ready (v : Bool) : StreamFree.Input ⟨1,1,0,0,[],[]⟩ (heap v) [] [] := by
  cases v <;> refine ⟨⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,
    ?_,.cons ?_ ?_ ?_ ?_ (.nil ?_)⟩,
    ⟨?_,?_,by simp,by simp⟩,⟨?_,?_,by simp,by simp⟩,?_⟩ <;> decide +kernel

theorem valid (p : Profile) (v : Bool) :
    Valid (readRequest (layout p) (memory v)) (readState (layout p) (memory v) []) := by
  change Valid (readRequest (layout .linuxRV) _) (readState (layout .linuxRV) _ [])
  refine ⟨?_,?_,?_,?_,?_,?_,?_,True.intro,(fun _ h => nomatch h),?_⟩
  case refine_7 => unfold StreamCredit.valid StreamCredit.validCredit;cases v <;> decide +kernel
  all_goals cases v <;> decide +kernel

noncomputable def inputs (p : Profile) (v : Bool) : Inputs (layout p) (memory v) [] [] := by
  have existsHeap : ∃ h : Heap (localBytes (layout p) (memory v)) (layout p).extent,
      StreamFree.Input (layout p).layout h [] [] := by
    rw [arena]
    exact ⟨heap v,ready v⟩
  refine ⟨Classical.choose existsHeap, Classical.choose_spec existsHeap,?_,?_,?_,?_,
    valid p v,by simp,by simp⟩ <;> dsimp only [layout] <;> cases v <;> decide +kernel

def retires (v : Bool) (q : Request) (s : State) : Prop :=
  room q s = 64 ∧ (reference q s).actions = [.opened q.connection q.tag, .fin] ∧
      (reference q s).count = 64 ∧ (reference q s).freed = true ∧
      (reference q s).peerDone = (if v then 0 else 1)

theorem witness (p : Profile) (v : Bool) :
    Nonempty (Inputs (layout p) (memory v) [] []) ∧
    retires v (readRequest (layout p) (memory v)) (readState (layout p) (memory v) []) := by
  refine ⟨⟨inputs p v⟩,?_⟩
  change retires v (readRequest (layout .linuxRV) _) (readState (layout .linuxRV) _ [])
  unfold retires
  cases v <;> decide +kernel

end Quic.StreamTell.Registered.Example.Exact
