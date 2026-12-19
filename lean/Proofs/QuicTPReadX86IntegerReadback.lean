import Proofs.QuicTPReadX86IntegerError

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

def valueLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (v : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  let first := if v = [] then
      ((integerMovesLog p b).map Observation.step ++ (testLog .integer b).map Observation.step) ++
        (zeroIntegerLog b).map Observation.step
    else if (Varint.decodeList v).toOption = none then
      (integerInputLog α p b cur v ++ (integerStatusLog p b).map Observation.step) ++
        (zeroIntegerLog b).map Observation.step
    else integerInputLog α p b cur v ++ (recoverLog .integer p b).map Observation.step
  first ++ (exactLog p b).map Observation.step

def ValueAt (a : Invocation os) (t : Cpu) (cur last : Address)
    (wire : Wire) (q : Pending) (key : Nat) : Option Varint → Prop
  | none => AtError a t
  | some n => LoopAt a t 635 cur wire q ∧ IntegerArgs a t key last ∧
      t.regs.rdx = (BitVec.ofNat 64 n.val)

theorem integerReadback (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 504 cur wire q) (args : IntegerArgs a s key last)
    (seg : Segment a.b (bytes a.initial.mem) cur last v) (nz : last ≠ 0) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (valueLog rest.Log os.profile a.b cur v) s t ∧
      ValueAt a t cur last wire q key (integerValue v) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (valueLog rest.Log os.profile a.b cur v) ≤ 140 := by
  let c := decodedChildren a rest
  have length : (exactLog os.profile a.b).length = 2 := rfl
  have zeroLen : (zeroIntegerLog a.b).length = 2 := rfl
  have badPtr : (0 : Address) ≠ last := Ne.symm nz
  by_cases empty : v = []
  · subst v
    obtain ⟨u,path,start,info,src,stop⟩ := integerStart e c h args
    have current : Segment a.b (bytes u.mem) cur last [] :=
      ⟨seg.lower,seg.upper,seg.size,by simp⟩
    have test := testRange .integer e c current start.frame start.live start.pc src stop
    let next := {read0 u with rip := a.b.entry + 620}
    have ready : LoopAt a next 620 cur wire q :=
      ⟨start.frame.sameMem rfl,start.live,rfl,start.sp,start.conn,start.cursor,start.stop,
        start.stage,start.df,start.ambient,start.mem⟩
    have data : IntegerArgs a next key last := ⟨info.tag,info.finish⟩
    obtain ⟨w,r₁,check,keep,pos,val⟩ := zeroInteger e c ready data
    obtain ⟨t,r₂,endPC,_⟩ := checkEnd e c check keep pos val
    rw [if_pos badPtr] at endPC
    simp only [valueLog,if_true]
    refine ⟨t,((path.append test).append r₁).append r₂,?_,?_⟩
    · change AtError a t
      exact ⟨_,_,_,endPC⟩
    · intro charge
      rw [costAppend,costAppend,costAppend,costSteps,costSteps,costSteps,costSteps]
      have first : (integerMovesLog os.profile a.b).length = 2 := rfl
      have second : (testLog .integer a.b).length = 2 := rfl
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
      change AtError a t
      exact ⟨_,_,_,endPC⟩
    · intro charge
      rw [costAppend,costAppend,costAppend,costSteps,costSteps,costSteps]
      have statusLen : (integerStatusLog os.profile a.b).length = 4 := rfl
      have := bound charge
      omega
  | some pair =>
    obtain ⟨num,tail⟩ := pair
    obtain ⟨w,r₁,check,pos,val,same⟩ := recover .integer e c start status reply dec
    have keep : IntegerArgs a w key last := by
      constructor
      · rw [same];exact info.tag
      · rw [same];exact info.finish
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
      have recoverLen : (recoverLog .integer os.profile a.b).length = 8 := rfl
      have := bound charge
      omega

end Quic.TPRead.X86_64
