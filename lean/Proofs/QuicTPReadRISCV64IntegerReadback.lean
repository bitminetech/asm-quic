import Proofs.QuicTPReadRISCV64IntegerError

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

def valueLog (α : Type) (b : Buffers) (cur : Address) (v : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  let first := if v = [] then
      ((integerMovesLog b).map Observation.step ++ (testLog .integer b).map Observation.step) ++
        (zeroIntegerLog b).map Observation.step
    else if (Varint.decodeList v).toOption = none then
      (integerInputLog α b cur v ++ (integerStatusLog b).map Observation.step) ++
        (zeroIntegerLog b).map Observation.step
    else integerInputLog α b cur v ++ (recoverLog .integer b).map Observation.step
  first ++ (exactLog b).map Observation.step

def ValueAt (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (cur last : Address)
    (wire : Wire) (q : Pending) (key : Nat) : Option Varint → Prop
  | none => AtError l a t
  | some n => LoopAt l a t 396 cur wire q ∧ IntegerArgs a t key last ∧
      HasWord t 11 (BitVec.ofNat 64 n.val)

theorem integerReadback (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 312 cur wire q) (args : IntegerArgs a s key last)
    (seg : Segment a.b (bytes a a.initial) cur last v) (nz : last ≠ 0) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (valueLog rest.Log a.b cur v) s t ∧
      ValueAt l a t cur last wire q key (integerValue v) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (valueLog rest.Log a.b cur v) ≤ 140 := by
  let c := decodedChildren a rest
  have length : (exactLog a.b).length = 1 := rfl
  have zeroLen : (zeroIntegerLog a.b).length = 2 := rfl
  have badPtr : (0 : Address) ≠ last := Ne.symm nz
  by_cases empty : v = []
  · subst v
    obtain ⟨u,path,start,info,src,stop⟩ := integerStart e c h args
    have current : Segment a.b (bytes a u) cur last [] :=
      ⟨seg.lower,seg.upper,seg.size,by simp⟩
    obtain ⟨test,pc⟩ := testRange .integer e c current start.pc src stop
    let next := jumpStep l.actualEntry 316 u (address l.actualEntry 388)
    have ready : LoopAt l a next 388 cur wire q :=
      start.jump (show At (a := a) l next 388 from pc)
    have data : IntegerArgs a next key last := ⟨info.tag.jump,info.finish.jump⟩
    obtain ⟨w,r₁,check,keep,pos,val⟩ := zeroInteger e c ready data
    obtain ⟨t,r₂,endPC,_⟩ := checkEnd e c check keep pos val
    rw [if_pos badPtr] at endPC
    simp only [valueLog,if_true]
    refine ⟨t,((path.append test).append r₁).append r₂,?_,?_⟩
    · change AtError l a t
      exact ⟨_,_,_,endPC⟩
    · intro charge
      rw [costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,costSteps]
      have first : (integerMovesLog a.b).length = 2 := rfl
      have second : (testLog .integer a.b).length = 1 := rfl
      omega
  obtain ⟨u,path,start,status,info,⟨m,reply⟩,bound⟩ := readInteger e z rest h args seg empty
  cases dec : (Varint.decodeList v).toOption with
  | none =>
    rw [(badTag dec).1] at status
    obtain ⟨w,r₁,ready,data⟩ := integerStatus e c start status info
    obtain ⟨w',r₂,check,keep,pos,val⟩ := zeroInteger e c ready data
    obtain ⟨t,r₃,endPC,_⟩ := checkEnd e c check keep pos val
    rw [if_pos badPtr] at endPC
    simp only [valueLog,if_neg empty,dec,if_true]
    refine ⟨t,((path.append r₁).append r₂).append r₃,?_,?_⟩
    · rw [integerValue,dec]
      change AtError l a t
      exact ⟨_,_,_,endPC⟩
    · intro charge
      rw [costAppend,costAppend,costAppend,costSteps,costSteps,costSteps]
      have statusLen : (integerStatusLog a.b).length = 1 := rfl
      have := bound charge
      omega
  | some pair =>
    obtain ⟨num,tail⟩ := pair
    obtain ⟨w,r₁,check,pos,val,same,kept⟩ := recover .integer e c start status reply dec
    have keep : IntegerArgs a w key last := by
      exact ⟨kept _ _ (by decide) (by decide) (by decide) info.tag,
        kept _ _ (by decide) (by decide) (by decide) info.finish⟩
    obtain ⟨t,r₂,endPC,final,word⟩ := checkEnd e c check keep pos val
    simp only [valueLog,if_neg empty,dec,reduceCtorEq,if_false]
    refine ⟨t,(path.append r₁).append r₂,?_,?_⟩
    · rw [integerDecoded dec]
      by_cases done : tail = []
      · rw [if_pos done]
        have hit : ¬ (cur + BitVec.ofNat 64 (Quic.TPRead.width v) ≠ last) :=
          fun miss => miss ((seg.exactWidth dec).mpr done)
        rw [if_neg hit] at endPC
        exact ⟨endPC,final,word⟩
      · rw [if_neg done]
        rw [if_pos (mt (seg.exactWidth dec).mp done)] at endPC
        exact ⟨_,_,_,endPC⟩
    · intro charge
      rw [costAppend,costAppend,costSteps,costSteps]
      have recoverLen : (recoverLog .integer a.b).length = 6 := rfl
      have := bound charge
      omega

end Quic.TPRead.RISCV64
