import Proofs.QuicTPReadRISCV64ResumeLoop
import Proofs.QuicTPReadExtension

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
variable {q : Pending} {v xs : Wire} {key : Nat}

def fieldLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  checkedLog α b cur wire (afterID wire) ++ (payloadLog b).map Observation.step

theorem fieldLog_public (α : Type) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y : Wire} (pub : PublicWire ctx ctx' wire y)
    (ok : field wire = some (key,v,xs)) :
    fieldLog α b cur wire = fieldLog α b cur y := by
  obtain ⟨id,tail,_,_,tag,_⟩ := field_parts ok
  obtain ⟨ys,right,_⟩ := length_args pub tag
  rw [fieldLog,fieldLog,identified tag,identified right,checkedLog_public α b cur pub tag right]

theorem completeField (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q) (ok : field wire = some (key,v,xs)) :
    ∃ t first body id n, Route engine .linuxRV a.b (decodedChildren a rest)
        (fieldLog rest.Log a.b cur wire) s t ∧
      LoopAt l a t (if 16 < key then 872 else 260) first body q ∧
      Payload a t first id n ∧ id.val = key ∧ n.val = v.length ∧
      v = body.take n.val ∧ xs = body.drop n.val ∧
      Span a.b (bytes a a.initial) cur first (first + BitVec.ofNat 64 n.val) wire v xs key ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (fieldLog rest.Log a.b cur wire) ≤ 294 := by
  obtain ⟨id,tail,n,body,tag,len,fit,keyEq,sizeEq,valueEq,restEq⟩ := field_parts ok
  obtain ⟨u,path,start,src,num,stored,_,bound⟩ := checkHeader e z rest h tag len
  rw [if_neg (Nat.not_lt.mpr fit)] at start
  have header := h.mem.unread.header tag len
  obtain ⟨t,r,finish,payload⟩ := setupPayload e (decodedChildren a rest) start
    header.remaining src num stored
  rw [keyEq] at finish
  have span := header.span fit
  rw [valueEq,restEq,keyEq] at span
  rw [fieldLog,identified tag]
  refine ⟨t,_,body,id,n,path.append r,finish,payload,keyEq,sizeEq,
    valueEq.symm,restEq.symm,span,?_⟩
  intro charge
  rw [costAppend,costSteps]
  have length : (payloadLog a.b).length = 4 := rfl
  have := bound charge
  omega

def skipLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  fieldLog α b cur wire ++ (resumeLoopLog b).map Observation.step

theorem skipExtension (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q) (ok : field wire = some (key,v,xs)) (unknown : 16 < key) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (skipLog rest.Log a.b cur wire) s t ∧
      LoopAt l a t 66 (cursorAt a.b xs) xs q ∧ cur.toNat < (cursorAt a.b xs).toNat ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (skipLog rest.Log a.b cur wire) ≤ 296 := by
  obtain ⟨u,first,body,id,n,path,start,payload,_,_,_,_,span,bound⟩ := completeField e z rest h ok
  rw [if_pos unknown] at start
  obtain ⟨t,r,finish⟩ := resumeLoop e (decodedChildren a rest) start payload.finish span.remaining
  have progress := span.positive.1
  rw [span.remaining.address] at finish progress
  refine ⟨_,path.append r,finish,progress,?_⟩
  intro charge
  rw [skipLog,costAppend,costSteps]
  have length : (resumeLoopLog a.b).length = 2 := rfl
  have := bound charge
  omega

end Quic.TPRead.RISCV64
