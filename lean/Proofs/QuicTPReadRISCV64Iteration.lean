import Proofs.QuicTPReadRISCV64Option
import Proofs.QuicTPReadIteration

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


variable {q q' : Pending} {y : Wire} {d : Invocation} {k : Load .linuxRV}

def peerContext (a : Invocation) := context (view (bytes a a.initial) a.b.connection)

def AfterField (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (xs : Wire) :
    Option Pending → Prop
  | none => AtError l a s
  | some next => LoopAt l a s 66 (cursorAt a.b xs) xs next

def Iterates (l k : Load .linuxRV) (a d : Invocation) (rest : Children RAMMachine)
    (handles : Pending → Nat → Prop) (rate : Nat) : Prop :=
  ∀ {s t cur wire y q q' key v w xs ys},
    LoopAt l a s 66 cur wire q → LoopAt k d t 66 cur y q' →
    erase q = erase q' → PublicWire (peerContext a) (peerContext d) wire y →
    field wire = some (key,v,xs) → field y = some (key,w,ys) →
    v.length = w.length → publicValue (peerContext a) key v = publicValue (peerContext d) key w →
    handles q key →
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log)), ∃ u u',
      Route engine .linuxRV a.b (decodedChildren a rest) log s u ∧
      Route engine .linuxRV d.b (decodedChildren d rest) log t u' ∧
      AfterField l a u xs (accept (peerContext a) q key v) ∧
      AfterField k d u' ys (accept (peerContext d) q' key w) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤ rate * (v.length + 2)

theorem simpleSteps (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children RAMMachine) (layout : a.b = d.b) (ctx : PublicContext (peerContext a) (peerContext d)) :
    Iterates l k a d rest simple 158 := by
  intro s t cur wire y q q' key v val xs ys left right start pub ok ok' sz _ kind
  have fieldEq := fieldLog_public rest.Log a.b cur pub ok
  by_cases unknown : 16 < key
  · obtain ⟨u,r,h,_,bound⟩ := skipExtension e z rest left ok unknown
    obtain ⟨u',r',h',_⟩ := skipExtension f w rest right ok' unknown
    have eq : skipLog rest.Log a.b cur wire = skipLog rest.Log d.b cur y := by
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
    have eq : repeatedLog rest.Log a.b cur wire = repeatedLog rest.Log d.b cur y := by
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
  have eq : optionLog rest.Log a.b cur wire key (optionOK (peerContext a) key v) =
      optionLog rest.Log d.b cur y key (optionOK (peerContext d) key val) := by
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

end Quic.TPRead.RISCV64
