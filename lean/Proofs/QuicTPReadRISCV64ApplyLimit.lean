import Proofs.QuicTPReadRISCV64Bounds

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


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def effectLog (b : Buffers) (key : Nat) (n : Varint) : List Event :=
  match key with
  | 1 => writeLog .idle b
  | 3 => udpBoundLog b ++ if n.val < 1200 then [] else writeLog .udp b
  | 4 => writeLog .maxData b
  | 5 => writeLog .localStream b
  | 6 => writeLog .remoteStream b
  | 8 => streamsBoundLog b ++ if 2^60 < n.val then [] else writeLog .streams b
  | 9 => uniStreamsBoundLog b ++ if 2^60 < n.val then [] else skipUniLog b
  | 10 => exponentBoundLog b ++ if 20 < n.val then [] else writeLog .exponent b
  | 11 => delayBoundLog b ++ if 16384 ≤ n.val then [] else scaleDelayLog b ++ writeLog .delay b
  | 14 => cidLimitBoundLog b ++ if n.val < 2 then [] else writeLog .cidLimit b
  | _ => []

theorem effectLength (b : Buffers) (key : Nat) (n : Varint) (kind : IntegerID key) :
    (effectLog b key n).length ≤ 6 := by
  rcases kind.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp [effectLog,writeLog]
  · by_cases reject : n.val < 1200
    · simp [effectLog,reject,udpBoundLog]
    · simp [effectLog,reject,udpBoundLog,writeLog]
  · simp [effectLog,writeLog]
  · simp [effectLog,writeLog]
  · simp [effectLog,writeLog]
  · simp [effectLog]
  · by_cases reject : 2^60 < n.val
    · simp [effectLog,reject,streamsBoundLog]
    · simp [effectLog,reject,streamsBoundLog,writeLog]
  · by_cases reject : 2^60 < n.val
    · simp [effectLog,reject,uniStreamsBoundLog]
    · simp [effectLog,reject,uniStreamsBoundLog,skipUniLog]
  · by_cases reject : 20 < n.val
    · simp [effectLog,reject,exponentBoundLog]
    · simp [effectLog,reject,exponentBoundLog,writeLog]
  · by_cases reject : 16384 ≤ n.val
    · simp [effectLog,reject,delayBoundLog]
    · simp [effectLog,reject,delayBoundLog,scaleDelayLog,writeLog]
  · by_cases reject : n.val < 2
    · simp [effectLog,reject,cidLimitBoundLog]
    · simp [effectLog,reject,cidLimitBoundLog,writeLog]

def Applied (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (cur last : Address)
    (wire : Wire) (q : Pending) : Option Limits → Prop
  | none => AtError l a t
  | some limits => LoopAt l a t 872 cur wire {q with limits} ∧ HasWord t 24 last

theorem applyLimit (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s (destination key tests) cur wire q)
    (data : Scalar a s key last n) (kind : IntegerID key) :
    ∃ t, Route engine .linuxRV a.b c ((effectLog a.b key n).map Observation.step) s t ∧
      Applied l a t cur last wire q (integer q.limits key n.val) := by
  have fit : n.val < 2^64 := by have bound : n.val < 2^62 := n.isLt;omega
  have next := data.args.finish
  have val := data.value
  rcases kind.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨t,path,finish,kept⟩ := storeLimit .idle e c h next val fit
    exact ⟨t,path,finish,kept⟩
  · change LoopAt l a s 412 cur wire q at h
    obtain ⟨u,r,start,ptr,word⟩ := checkUdpBound e c h next val
    by_cases bad : n.val < 1200
    · rw [if_pos bad] at start
      have reject : ¬ (n.val ≥ 1200) := by omega
      simp only [effectLog,if_pos bad,List.append_nil,integer,if_neg reject,Applied]
      exact ⟨u,r,⟨_,_,_,start⟩⟩
    · rw [if_neg bad] at start
      have pass : n.val ≥ 1200 := by omega
      obtain ⟨t,path,finish,kept⟩ := storeLimit .udp e c start ptr word fit
      simp only [effectLog,if_neg bad,List.map_append,integer,if_pos pass,Applied]
      exact ⟨t,r.append path,finish,kept⟩
  · obtain ⟨t,path,finish,kept⟩ := storeLimit .maxData e c h next val fit
    exact ⟨t,path,finish,kept⟩
  · obtain ⟨t,path,finish,kept⟩ := storeLimit .localStream e c h next val fit
    exact ⟨t,path,finish,kept⟩
  · obtain ⟨t,path,finish,kept⟩ := storeLimit .remoteStream e c h next val fit
    exact ⟨t,path,finish,kept⟩
  · exact ⟨s,.block (.nil s) Scoped.empty,h,next⟩
  · change LoopAt l a s 460 cur wire q at h
    obtain ⟨u,r,start,ptr,word⟩ := checkStreamsBound e c h next val
    by_cases bad : 2^60 < n.val
    · rw [if_pos bad] at start
      have reject : ¬ (n.val ≤ 2^60) := by omega
      simp only [effectLog,if_pos bad,List.append_nil,integer,if_neg reject,Applied]
      exact ⟨u,r,⟨_,_,_,start⟩⟩
    · rw [if_neg bad] at start
      have pass : n.val ≤ 2^60 := by omega
      obtain ⟨t,path,finish,kept⟩ := storeLimit .streams e c start ptr word fit
      simp only [effectLog,if_neg bad,List.map_append,integer,if_pos pass,Applied]
      exact ⟨t,r.append path,finish,kept⟩
  · change LoopAt l a s 478 cur wire q at h
    obtain ⟨u,r,start,ptr,word⟩ := checkUniStreamsBound e c h next val
    by_cases bad : 2^60 < n.val
    · rw [if_pos bad] at start
      have reject : ¬ (n.val ≤ 2^60) := by omega
      simp only [effectLog,if_pos bad,List.append_nil,integer,if_neg reject,Applied]
      exact ⟨u,r,⟨_,_,_,start⟩⟩
    · rw [if_neg bad] at start
      have pass : n.val ≤ 2^60 := by omega
      obtain ⟨t,path,finish,kept⟩ := skipUni e c start ptr
      simp only [effectLog,if_neg bad,List.map_append,integer,if_pos pass,Applied]
      exact ⟨t,r.append path,finish,kept⟩
  · change LoopAt l a s 494 cur wire q at h
    obtain ⟨u,r,start,ptr,word⟩ := checkExponentBound e c h next val
    by_cases bad : 20 < n.val
    · rw [if_pos bad] at start
      have reject : ¬ (n.val ≤ 20) := by omega
      simp only [effectLog,if_pos bad,List.append_nil,integer,if_neg reject,Applied]
      exact ⟨u,r,⟨_,_,_,start⟩⟩
    · rw [if_neg bad] at start
      have pass : n.val ≤ 20 := by omega
      obtain ⟨t,path,finish,kept⟩ := storeLimit .exponent e c start ptr word fit
      simp only [effectLog,if_neg bad,List.map_append,integer,if_pos pass,Applied]
      exact ⟨t,r.append path,finish,kept⟩
  · change LoopAt l a s 510 cur wire q at h
    obtain ⟨u,r,start,ptr,word⟩ := checkDelayBound e c h next val
    by_cases bad : 16384 ≤ n.val
    · rw [if_pos bad] at start
      have reject : ¬ (n.val < 16384) := by omega
      simp only [effectLog,if_pos bad,List.append_nil,integer,if_neg reject,Applied]
      exact ⟨u,r,⟨_,_,_,start⟩⟩
    · rw [if_neg bad] at start
      have pass : n.val < 16384 := by omega
      obtain ⟨v,r₁,k,addr,scaled⟩ := scaleDelay e c start ptr word
      obtain ⟨t,path,finish,kept⟩ := storeLimit .delay e c k addr scaled (by omega)
      simp only [effectLog,if_neg bad,List.map_append,integer,if_pos pass,Applied]
      exact ⟨t,r.append (r₁.append path),finish,kept⟩
  · change LoopAt l a s 534 cur wire q at h
    obtain ⟨u,r,start,ptr,word⟩ := checkCidLimitBound e c h next val
    by_cases bad : n.val < 2
    · rw [if_pos bad] at start
      have reject : ¬ (2 ≤ n.val) := by omega
      simp only [effectLog,if_pos bad,List.append_nil,integer,if_neg reject,Applied]
      exact ⟨u,r,⟨_,_,_,start⟩⟩
    · rw [if_neg bad] at start
      have pass : 2 ≤ n.val := by omega
      obtain ⟨t,path,finish,kept⟩ := storeLimit .cidLimit e c start ptr word fit
      simp only [effectLog,if_neg bad,List.map_append,integer,if_pos pass,Applied]
      exact ⟨t,r.append path,finish,kept⟩

end Quic.TPRead.RISCV64
