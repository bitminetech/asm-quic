import Proofs.QuicTPReadRISCV64SizeError
import Proofs.QuicTPReadBadSize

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
variable {q : Pending} {tail : Wire} {id : Varint}

def shortSizeLog (α : Type) (b : Buffers) (cur : Address) (wire tail : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  (if tail.length = 0 then
    sizeInputLog α b cur wire ++ (testLog .size b).map Observation.step
   else
    sizeLog α b cur wire tail ++ (sizeStatusLog b).map Observation.step) ++
  (absentSizeLog b).map Observation.step

theorem shortSize_public (α : Type) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y : Wire} (pub : PublicWire ctx ctx' wire y)
    (ok : (Varint.decodeList wire).toOption = some (id,tail))
    (bad : (Varint.decodeList tail).toOption = none) :
    ∃ ys, (Varint.decodeList y).toOption = some (id,ys) ∧
      (Varint.decodeList ys).toOption = none ∧
      shortSizeLog α b cur wire tail = shortSizeLog α b cur y ys := by
  obtain ⟨ys,right,invalid,span,wid⟩ := size_missing pub ok bad
  refine ⟨ys,right,invalid,?_⟩
  simp only [shortSizeLog,sizeLog,sizeInputLog,acceptedTagLog_public α b cur pub,span,
    windowLog_public α .size b (cur + BitVec.ofNat 64 (Quic.TPRead.width y)) tail ys span wid,(tag_args pub).2]

theorem shortSize (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q)
    (ok : (Varint.decodeList wire).toOption = some (id,tail))
    (bad : (Varint.decodeList tail).toOption = none) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (shortSizeLog rest.Log a.b cur wire tail) s t ∧
      LoopAt l a t 1054 cur wire q ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (shortSizeLog rest.Log a.b cur wire tail) ≤ 281 := by
  let c := decodedChildren a rest
  have suffixLen : (absentSizeLog a.b).length = 3 := rfl
  by_cases empty : tail = []
  · subst tail
    obtain ⟨u,path,start,src,stop,_,remaining,bound⟩ := sizeInput e z rest h ok
    obtain ⟨test,pc⟩ := testRange .size e c remaining.segment start.pc src stop
    have ready : LoopAt l a _ 230 cur wire q := start.jump
      (show At (a := a) l (jumpStep l.actualEntry 158 u (address l.actualEntry 230)) 230 from pc)
    obtain ⟨t,r,finish⟩ := absentSize e c ready
    simp only [shortSizeLog,List.length_nil,if_true]
    refine ⟨t,(path.append test).append r,finish,?_⟩
    intro charge
    rw [costAppend,costAppend,costSteps,costSteps]
    have prefixLen : (testLog .size a.b).length = 1 := rfl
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

end Quic.TPRead.RISCV64
