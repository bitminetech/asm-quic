import Proofs.QuicTPReadARM64SizeError
import Proofs.QuicTPReadBadSize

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

open EthLib.Networking.Quic (Varint)
variable {q : Pending} {tail : Wire} {id : Varint}

def shortSizeLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire tail : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  (if tail.length = 0 then
    sizeInputLog α p b cur wire ++ (testLog .size b).map Observation.step
   else
    sizeLog α p b cur wire tail ++ (sizeStatusLog b).map Observation.step) ++
  (absentSizeLog b).map Observation.step

theorem shortSize_public (α : Type) (p : Profile) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y : Wire} (pub : PublicWire ctx ctx' wire y)
    (ok : (Varint.decodeList wire).toOption = some (id,tail))
    (bad : (Varint.decodeList tail).toOption = none) :
    ∃ ys, (Varint.decodeList y).toOption = some (id,ys) ∧
      (Varint.decodeList ys).toOption = none ∧
      shortSizeLog α p b cur wire tail = shortSizeLog α p b cur y ys := by
  obtain ⟨ys,right,invalid,span,wid⟩ := size_missing pub ok bad
  refine ⟨ys,right,invalid,?_⟩
  simp only [shortSizeLog,sizeLog,sizeInputLog,acceptedTagLog_public α p b cur pub,span,
    windowLog_public α .size p b (cur + BitVec.ofNat 64 (Quic.TPRead.width y)) tail ys span wid,(tag_args pub).2]

theorem shortSize (e : Loaded l a) (z : DecoderGrant a) (rest : Children Arm64.State)
    (h : LoopAt a s 92 cur wire q)
    (ok : (Varint.decodeList wire).toOption = some (id,tail))
    (bad : (Varint.decodeList tail).toOption = none) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (shortSizeLog rest.Log os.profile a.b cur wire tail) s t ∧
      LoopAt a t 1204 cur wire q ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (shortSizeLog rest.Log os.profile a.b cur wire tail) ≤ 281 := by
  let c := decodedChildren a rest
  have suffixLen : (absentSizeLog a.b).length = 3 := rfl
  by_cases empty : tail = []
  · subst tail
    obtain ⟨u,path,start,src,stop,_,remaining,bound⟩ := sizeInput e z rest h ok
    have test := testRange .size e c remaining.segment start.frame start.live start.pc src stop
    have ready : LoopAt a {read0 u with pc := a.b.entry + 320} 320 cur wire q :=
      ⟨start.frame,start.live,rfl,start.sp,start.conn,start.cursor,start.stop,
        start.seen,start.ambient,start.mem⟩
    obtain ⟨t,r,finish⟩ := absentSize e c ready
    simp only [shortSizeLog,List.length_nil,if_true]
    refine ⟨t,(path.append test).append r,finish,?_⟩
    intro charge
    rw [costAppend,costAppend,costSteps,costSteps]
    have prefixLen : (testLog .size a.b).length = 2 := rfl
    have := bound charge
    omega
  · obtain ⟨u,r,start,status,_,_,bound⟩ := readSize e z rest h ok empty
    rw [(badTag bad).1] at status
    obtain ⟨v,path,ready⟩ := sizeStatus e c start status
    obtain ⟨t,fail,finish⟩ := absentSize e c ready
    simp only [shortSizeLog,if_neg (show tail.length ≠ 0 by simpa using empty)]
    refine ⟨t,(r.append path).append fail,finish,?_⟩
    intro charge
    rw [costAppend,costAppend,costSteps,costSteps]
    have prefixLen : (sizeStatusLog a.b).length = 1 := rfl
    have := bound charge
    omega

end Quic.TPRead.ARM64
