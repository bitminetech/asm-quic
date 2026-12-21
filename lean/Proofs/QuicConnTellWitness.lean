import Proofs.QuicConnTellExample

namespace Quic.ConnTell.Registered.Example

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

/-- One live local stream awaiting assignment. Its connection and both
    queues are quiescent. The sole allocation is unrelated to the stream. -/
structure Sample where
  phase : UInt8
  flags : UInt8
  role : UInt8
  tag : UInt8
  reserve : UInt8

inductive Case where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11

def Case.data : Case → Sample
  | .c0 => ⟨2,2,0,24,0⟩
  | .c1 => ⟨2,2,0,47,0⟩
  | .c2 => ⟨2,2,0,24,1⟩
  | .c3 => ⟨2,2,0,47,1⟩
  | .c4 => ⟨2,1,0,24,0⟩
  | .c5 => ⟨2,1,0,47,0⟩
  | .c6 => ⟨3,4,1,24,0⟩
  | .c7 => ⟨3,4,1,47,0⟩
  | .c8 => ⟨3,5,0,24,168⟩
  | .c9 => ⟨3,5,0,47,168⟩
  | .c10 => ⟨3,4,0,24,168⟩
  | .c11 => ⟨3,4,0,47,168⟩

def imageBytes (v : Case) (i : Nat) : UInt8 :=
  if 968 ≤ i ∧ i < 1480 then 255 else
  if 4024 ≤ i ∧ i < 4040 then 255 else
  if i = 4040 then (v.data.tag) else
  if i = 4048 then 2 else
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
  if i = 1488 then v.data.phase else
  if i = 1496 then v.data.role else
  if i = 1504 then v.data.tag else
  if i = 1552 then v.data.flags else
  if i = 0x5000 then v.data.reserve else
  if i = 1484 then 1 else
  if i = 4004 then 1 else
  if i = 8192 then 6 else
  if i = 0x3000 then 200 else
  if i = 0x3001 then 5 else
  if i = 0x3008 then 160 else
  if i = 0x3009 then 15 else
  if i = 0x4000 then 240 else
  if i = 0x4008 then 24 else 0

def memory (v : Case) : Bytes := fun j => imageBytes v (j - 0x1000000)

theorem emptyHeads (v : Case) (order : Nat) (h : order < 64) :
    readLE (imageBytes v) (headField order) 8 = noBlock := by
  have eq : readLE (fun _ => 255) 0 8 = noBlock := by decide +kernel
  refine Eq.trans (Quic.StreamDropRx.readLE_agree ?_) eq
  intro i hi
  unfold imageBytes headField
  rw [if_pos (by omega)]

def heap (v : Case) : Heap (imageBytes v) 8256 where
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

theorem arena (p : Profile) (v : Case) :
    localBytes (layout p) (memory v) = imageBytes v := by
  funext j
  change imageBytes v (0x1000000+j-0x1000000) = _
  rw [Nat.add_sub_cancel_left]

theorem ready (v : Case) : StreamFree.Input ⟨1,1,0,0,[],[]⟩ (heap v) [] [] := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,
    ?_,.cons ?_ ?_ ?_ ?_ (.nil ?_)⟩,
    ⟨?_,?_,by simp,by simp⟩,⟨?_,?_,by simp,by simp⟩,?_⟩ <;> cases v <;> decide +kernel

def stream (v : Case) := readStream ⟨1,1,0⟩ (imageBytes v) 0 []

theorem valid (p : Profile) (v : Case) :
    Valid (readRequest (layout p) (memory v)) (readCursor (layout p) (memory v)) [stream v] := by
  change Valid (readRequest (layout .linuxRV) (memory v)) (readCursor (layout .linuxRV) (memory v)) [stream v]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_9 =>
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    refine ⟨?_,?_,True.intro,fun y h => nomatch h⟩
    · cases v <;> decide +kernel
    · unfold StreamCredit.validCredit;cases v <;> decide +kernel
  case refine_7 => unfold StreamCredit.validCredit;cases v <;> decide +kernel
  all_goals cases v <;> decide +kernel

theorem pending (v : Case) : Pending ⟨1,1,0⟩ (heap v) (fun _ => []) [] [stream v] := by
  obtain ⟨directory,send,receive,_⟩ := ready v
  refine ⟨directory.bounds,directory.header,directory.unique,directory.links,?_,?_⟩
  · exact List.nodup_nil
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨rfl,send,receive,(fun y h => nomatch h),(fun y h => nomatch h)⟩

theorem inputs (p : Profile) (v : Case) :
    Nonempty (Inputs (layout p) (memory v) [stream v] (fun _ => [])) := by
  have heapExists : ∃ h : Heap (localBytes (layout p) (memory v)) (layout p).extent,
      Pending (layout p).layout h (fun _ => []) [] [stream v] := by
    rw [arena]
    exact ⟨heap v,pending v⟩
  obtain ⟨h,l⟩ := heapExists
  refine ⟨⟨h,l,?_,?_,?_,?_,valid p v⟩⟩
  case refine_4 =>
    change (readRequest (layout .linuxRV) (memory v)).key.length ≤ 128
    cases v <;> decide +kernel
  all_goals dsimp only [layout] <;> cases v <;> decide +kernel

end Quic.ConnTell.Registered.Example
