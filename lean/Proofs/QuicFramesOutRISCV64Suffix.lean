import Proofs.QuicFramesOutRISCV64ZeroBytes
import Proofs.QuicFramesOutWord

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

open Quic.StreamFrame.Registered (ByteWrite Placed)

def closeBody (b : Buffers) := [closeTag b] ++ VarField.error.encoded b

def suffixLog (b : Buffers) (n : Nat) :=
  (firstZeroLog b n ++ suffixTestLog b) ++
    (if b.flags &&& 1024 = 0 then extraZeroLog b (n+1) else [])

theorem suffix (e : Loaded l a) (c : Children RAMMachine)
    (h : Active l a s 358 0)
    (dest : HasWord s 10 (a.b.atByte (closeBody a.b).length))
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (body : Placed (bytes a a.initial) m (a.b.atByte 0) (closeBody a.b))
    (normal : regular a.b) (room : 24 ≤ 1184 - a.b.start) :
    ∃ t, Route engine .linuxRV a.b c ((suffixLog a.b (closeBody a.b).length).map Observation.step) s t ∧
      Emitted l a t 384 := by
  have g := e.geometry
  let n := (closeBody a.b).length
  have bound : n ≤ 9 := by
    have := VarField.error.small a.b
    simp only [n,closeBody,List.length_append,List.length_singleton]
    omega
  have first : a.b.start+n < 1184 := by omega
  obtain ⟨u,path,go,wrote⟩ := firstZero e h dest first
  obtain ⟨m₁,placed,b₁⟩ := bank.placed g first wrote.single
  have part : Placed (bytes a a.initial) m₁ (a.b.atByte 0) (closeBody a.b ++ [0]) := by
    refine placedAppend g body ?_ ?_
    · rw [Nat.zero_add];exact placed
    · change a.b.start + 0 + (n+1) ≤ 1184;omega
  have len : (closeBody a.b ++ [0]).length = n+1 := List.length_append
  have hit := (flagRange g).1
  have fit := subvalid g.state hit
  have same := sameWord g.state hit (fun v live => g.outsideWire
    (show a.b.start + 0 + (closeBody a.b ++ [0]).length ≤ 1184 by rw [len];omega)
    part v (g.stateWire v live))
  have data : guardWord a.b u a = a.b.flags.toBitVec :=
    (mappedWord fit rfl).trans ((b₁.arenaWord g hit).trans (same.trans ((mappedWord fit rfl).symm.trans e.fields.controls)))
  obtain ⟨v,test,mem,branch⟩ := suffixTest e go data
  have bv : Installed .linuxRV a.b m₁ (bytes a v) (dataSlots a) := by
    rw [bytes_mem_congr (a := a) mem];exact b₁
  have r : Route engine .linuxRV a.b c (((firstZeroLog a.b n ++ suffixTestLog a.b)).map Observation.step) s v :=
    .block (path.append test) ((firstZeroScope e first).append (suffixTestScope e))
  have eq : a.b.flags.toBitVec &&& 1024 = 0 ↔ a.b.flags &&& 1024 = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  rw [suffixLog]
  by_cases flag : a.b.flags &&& 1024 = 0
  · rw [if_neg (show ¬ a.b.flags.toBitVec &&& 1024 ≠ 0 from fun ne => ne (eq.mpr flag))] at branch
    have fit₂ : a.b.start + (n+1) < 1184 := by omega
    obtain ⟨t,step,act,w⟩ := extraZero e branch fit₂
    obtain ⟨m₂,endByte,b₂⟩ := bv.placed g fit₂ w.single
    have all : Placed (bytes a a.initial) m₂ (a.b.atByte 0) ((closeBody a.b ++ [0]) ++ [0]) := by
      refine placedAppend g part ?_ ?_
      · rw [Nat.zero_add,len];exact endByte
      · rw [len,List.length_singleton];omega
    rw [if_pos flag,List.map_append]
    refine ⟨t,.append r (.block step (extraZeroScope e fit₂)),?_⟩
    rw [Emitted,normalWire normal,closeEnd,if_pos flag]
    change Active l a t 384 (closeBody a.b ++ [0,0]).length ∧
      a.b.start + (closeBody a.b ++ [0,0]).length ≤ 1184 ∧ _
    rw [List.length_append]
    refine ⟨act,?_,m₂,b₂,?_⟩
    · change a.b.start + (n+2) ≤ 1184;omega
    · rw [List.append_assoc] at all;exact all
  · rw [if_pos (mt eq.mp flag)] at branch
    rw [if_neg flag,List.append_nil]
    refine ⟨v,r,?_⟩
    rw [Emitted,normalWire normal,closeEnd,if_neg flag]
    change Active l a v 384 (closeBody a.b ++ [0]).length ∧
      a.b.start + (closeBody a.b ++ [0]).length ≤ 1184 ∧ _
    rw [len]
    exact ⟨branch,by omega,m₁,bv,part⟩

end Quic.FramesOut.RISCV64
