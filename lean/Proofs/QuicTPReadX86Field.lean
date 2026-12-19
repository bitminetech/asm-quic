import Proofs.QuicTPReadX86ResumeLoop
import Proofs.QuicTPReadExtension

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
variable {q : Pending} {v xs : Wire} {key : Nat}

def fieldLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  checkedLog α p b cur wire (afterID wire) ++ (payloadLog p b).map Observation.step

theorem fieldLog_public (α : Type) (p : Profile) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y : Wire} (pub : PublicWire ctx ctx' wire y)
    (ok : field wire = some (key,v,xs)) :
    fieldLog α p b cur wire = fieldLog α p b cur y := by
  obtain ⟨id,tail,_,_,tag,_⟩ := field_parts ok
  obtain ⟨ys,right,_⟩ := length_args pub tag
  rw [fieldLog,fieldLog,identified tag,identified right,checkedLog_public α p b cur pub tag right]

theorem completeField (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q) (ok : field wire = some (key,v,xs)) :
    ∃ t first body id n, Route engine os.profile a.b (decodedChildren a rest)
        (fieldLog rest.Log os.profile a.b cur wire) s t ∧
      LoopAt a t (if 16 < key then 1308 else 423) first body q ∧
      Payload a t first id n ∧ id.val = key ∧ n.val = v.length ∧
      v = body.take n.val ∧ xs = body.drop n.val ∧
      Span a.b (bytes a.initial.mem) cur first (first + BitVec.ofNat 64 n.val) wire v xs key ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (fieldLog rest.Log os.profile a.b cur wire) ≤ 294 := by
  obtain ⟨id,tail,n,body,tag,len,fit,keyEq,sizeEq,valueEq,restEq⟩ := field_parts ok
  obtain ⟨u,path,start,src,num,spill,stored,_,bound⟩ := checkHeader e z rest h tag len
  rw [if_neg (Nat.not_lt.mpr fit)] at start
  have header := h.mem.unread.header tag len
  obtain ⟨t,r,finish,payload⟩ := setupPayload e (decodedChildren a rest) start
    header.remaining src num spill stored
  rw [keyEq] at finish
  have span := header.span fit
  rw [valueEq,restEq,keyEq] at span
  rw [fieldLog,identified tag]
  refine ⟨t,_,body,id,n,path.append r,finish,payload,keyEq,sizeEq,
    valueEq.symm,restEq.symm,span,?_⟩
  intro charge
  rw [costAppend,costSteps]
  have length : (payloadLog os.profile a.b).length = 6 := rfl
  have := bound charge
  omega

def skipLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  fieldLog α p b cur wire ++ (resumeLoopLog p b).map Observation.step

theorem skipExtension (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q) (ok : field wire = some (key,v,xs)) (unknown : 16 < key) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
        (skipLog rest.Log os.profile a.b cur wire) s t ∧
      LoopAt a t 108 (cursorAt a.b xs) xs q ∧ cur.toNat < (cursorAt a.b xs).toNat ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (skipLog rest.Log os.profile a.b cur wire) ≤ 296 := by
  obtain ⟨u,first,body,id,n,path,start,payload,_,_,_,_,span,bound⟩ := completeField e z rest h ok
  rw [if_pos unknown] at start
  obtain ⟨t,r,finish⟩ := resumeLoop e (decodedChildren a rest) start payload.finish span.remaining
  have progress := span.positive.1
  rw [span.remaining.address] at finish progress
  refine ⟨_,path.append r,finish,progress,?_⟩
  intro charge
  rw [skipLog,costAppend,costSteps]
  have length : (resumeLoopLog os.profile a.b).length = 2 := rfl
  have := bound charge
  omega

end Quic.TPRead.X86_64
