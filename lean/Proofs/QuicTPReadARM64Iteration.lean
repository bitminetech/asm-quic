import Proofs.QuicTPReadARM64Option
import Proofs.QuicTPReadIteration

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


variable {q q' : Pending} {y : Wire} {d : Invocation os} {k : Load os.profile}

def peerContext (a : Invocation os) := context (view (bytes a.initial.mem) a.b.connection)

def AfterField (a : Invocation os) (s : Arm64.State) (xs : Wire) :
    Option Pending → Prop
  | none => AtError a s
  | some next => LoopAt a s 92 (cursorAt a.b xs) xs next

def Iterates (a d : Invocation os) (rest : Children Arm64.State)
    (handles : Pending → Nat → Prop) (rate : Nat) : Prop :=
  ∀ {s t cur wire y q q' key v w xs ys},
    LoopAt a s 92 cur wire q → LoopAt d t 92 cur y q' →
    erase q = erase q' → PublicWire (peerContext a) (peerContext d) wire y →
    field wire = some (key,v,xs) → field y = some (key,w,ys) →
    v.length = w.length → publicValue (peerContext a) key v = publicValue (peerContext d) key w →
    handles q key →
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log)), ∃ u u',
      Route engine os.profile a.b (decodedChildren a rest) log s u ∧
      Route engine os.profile d.b (decodedChildren d rest) log t u' ∧
      AfterField a u xs (accept (peerContext a) q key v) ∧
      AfterField d u' ys (accept (peerContext d) q' key w) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤ rate * (v.length + 2)

theorem simpleSteps (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children Arm64.State) (layout : a.b = d.b) (ctx : PublicContext (peerContext a) (peerContext d)) :
    Iterates a d rest simple 158 := by
  intro s t cur wire y q q' key v val xs ys left right start pub ok ok' sz _ kind
  have fieldEq := fieldLog_public rest.Log os.profile a.b cur pub ok
  by_cases unknown : 16 < key
  · obtain ⟨u,r,h,_,bound⟩ := skipExtension e z rest left ok unknown
    obtain ⟨u',r',h',_⟩ := skipExtension f w rest right ok' unknown
    have eq : skipLog rest.Log os.profile a.b cur wire = skipLog rest.Log os.profile d.b cur y := by
      rw [skipLog,skipLog,fieldEq,layout]
    rw [← eq] at r'
    rw [skipped _ _ _ _ unknown,skipped _ _ _ _ unknown]
    exact ⟨_,_,_,r,r',h,h',fun charge => by have := bound charge;omega⟩
  have known : key ≤ 16 := by omega
  have seen := erased_seen start
  by_cases duplicate : key ∈ q.seen
  · have dup : key ∈ q'.seen := by rw [← seen];exact duplicate
    obtain ⟨u,r,h,bound⟩ := repeatedField e z rest left ok known duplicate
    obtain ⟨u',r',h',_⟩ := repeatedField f w rest right ok' known dup
    have eq : repeatedLog rest.Log os.profile a.b cur wire = repeatedLog rest.Log os.profile d.b cur y := by
      rw [repeatedLog,repeatedLog,fieldEq,layout]
    rw [← eq] at r'
    rw [rejected_duplicate _ _ _ _ known duplicate,rejected_duplicate _ _ _ _ known dup]
    exact ⟨_,_,_,r,r',h,h',fun charge => by have := bound charge;omega⟩
  have option : key = 12 ∨ key = 13 := by
    rcases kind with big|⟨_,mem⟩|small
    · contradiction
    · contradiction
    · exact small
  have fresh : key ∉ q'.seen := by rw [← seen];exact duplicate
  obtain ⟨u,r,h,bound⟩ := optionField e z rest left ok option duplicate
  obtain ⟨u',r',h',_⟩ := optionField f w rest right ok' option fresh
  have eq : optionLog rest.Log os.profile a.b cur wire key (optionOK (peerContext a) key v) =
      optionLog rest.Log os.profile d.b cur y key (optionOK (peerContext d) key val) := by
    rw [optionLog,optionLog,knownLog,knownLog,fieldEq,layout,optionPublic ctx sz]
  unfold peerContext at eq
  rw [← eq] at r'
  rw [optionAccept option duplicate,optionAccept option fresh]
  refine ⟨_,_,_,r,r',?_,?_,fun charge => by have := bound charge;omega⟩
  · unfold peerContext
    split
    · rename_i pass;rw [if_pos pass] at h;exact h
    · rename_i bad;rw [if_neg bad] at h;exact h
  · unfold peerContext
    split
    · rename_i pass;rw [if_pos pass] at h';exact h'
    · rename_i bad;rw [if_neg bad] at h';exact h'

end Quic.TPRead.ARM64
