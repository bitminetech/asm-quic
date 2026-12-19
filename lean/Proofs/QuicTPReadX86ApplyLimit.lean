import Proofs.QuicTPReadX86Bounds

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def effectLog (p : Profile) (b : Buffers) (key : Nat) (n : Varint) : List Event :=
  match key with
  | 1 => writeLog .idle p b
  | 3 => udpBoundLog b ++ if n.val < 1200 then [] else writeLog .udp p b
  | 4 => writeLog .maxData p b
  | 5 => writeLog .localStream p b
  | 6 => writeLog .remoteStream p b
  | 8 => streamsBoundLog b ++ if 2^60 < n.val then [] else writeLog .streams p b
  | 9 => uniStreamsBoundLog b ++ if 2^60 < n.val then [] else skipUniLog b
  | 10 => exponentBoundLog b ++ if 20 < n.val then [] else writeLog .exponent p b
  | 11 => delayBoundLog b ++ if 16384 ≤ n.val then [] else scaleDelayLog b ++ writeLog .delay p b
  | 14 => cidLimitBoundLog b ++ if n.val < 2 then [] else writeLog .cidLimit p b
  | _ => []

theorem effectLength (p : Profile) (b : Buffers) (key : Nat) (n : Varint) (kind : IntegerID key) :
    (effectLog p b key n).length ≤ 6 := by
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

def Applied (a : Invocation os) (t : Cpu) (cur last : Address)
    (wire : Wire) (q : Pending) : Option Limits → Prop
  | none => AtError a t
  | some limits => LoopAt a t 1308 cur wire {q with limits} ∧ wordAt (bytes t.mem) (cell os.profile a.b 24) = last

theorem applyLimit (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s (destination key tests) cur wire q)
    (data : Scalar a s key last n) (kind : IntegerID key) :
    ∃ t, Route engine os.profile a.b c ((effectLog os.profile a.b key n).map Observation.step) s t ∧
      Applied a t cur last wire q (integer q.limits key n.val) := by
  have fit : n.val < 2^64 := by have bound : n.val < 2^62 := n.isLt;omega
  have next := data.args.finish
  have val := data.value
  rcases kind.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨t,path,finish,kept⟩ := storeLimit .idle e c h next val fit
    exact ⟨t,path,finish,kept⟩
  · change LoopAt a s 661 cur wire q at h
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
  · change LoopAt a s 734 cur wire q at h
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
  · change LoopAt a s 768 cur wire q at h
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
  · change LoopAt a s 798 cur wire q at h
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
  · change LoopAt a s 823 cur wire q at h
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
  · change LoopAt a s 862 cur wire q at h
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

end Quic.TPRead.X86_64
