import Proofs.QuicTPReadRISCV64SizeStart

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

def sizeInputLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  acceptedTagLog α b cur wire ++ (sizeMoves b).map Observation.step

theorem sizeInput (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q)
    (ok : (Varint.decodeList wire).toOption = some (id,tail)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (sizeInputLog rest.Log a.b cur wire) s t ∧
      LoopAt l a t 158 cur wire q ∧
      HasWord t 10 (cur + BitVec.ofNat 64 (Quic.TPRead.width wire)) ∧ HasWord t 11 a.b.stop ∧
      HasWord t 22 (BitVec.ofNat 64 id.val) ∧
      Remaining a.b (bytes a t) (cur + BitVec.ofNat 64 (Quic.TPRead.width wire)) tail ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (sizeInputLog rest.Log a.b cur wire) ≤ 145 := by
  obtain ⟨u,next,r,start,src,tag,eq,_,nz,_,bound⟩ := acceptedTag e z rest h ok
  rw [eq] at src nz
  obtain ⟨t,path,finish,source,stop,store,_⟩ :=
    sizeStart e (decodedChildren a rest) start src tag nz
  have adv : advance wire = some (id.val,tail) := by rw [advance_eq,ok];rfl
  refine ⟨t,r.append path,finish,source,stop,store,
    ((finish.mem.current e.geometry).decode adv).2.2,?_⟩
  intro charge
  rw [sizeInputLog,costAppend,costSteps]
  have len : (sizeMoves a.b).length = 3 := rfl
  have := bound charge
  omega

def sizeLog (α : Type) (b : Buffers) (cur : Address) (wire tail : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  sizeInputLog α b cur wire ++
    windowLog α .size b (cur + BitVec.ofNat 64 (Quic.TPRead.width wire)) tail

theorem sizeLog_public (α : Type) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y : Wire} (pub : PublicWire ctx ctx' wire y)
    (ok : (Varint.decodeList wire).toOption = some (id,tail)) :
    ∃ ys, (Varint.decodeList y).toOption = some (id,ys) ∧ tail.length = ys.length ∧
      sizeLog α b cur wire tail = sizeLog α b cur y ys := by
  obtain ⟨ys,right,span,_,wid⟩ := length_args pub ok
  refine ⟨ys,right,span,?_⟩
  rw [sizeLog,sizeLog,sizeInputLog,sizeInputLog,acceptedTagLog_public α b cur pub,
    windowLog_public α .size b _ tail ys span wid,(tag_args pub).2]

theorem readSize (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q)
    (ok : (Varint.decodeList wire).toOption = some (id,tail)) (ne : tail ≠ []) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
        (sizeLog rest.Log a.b cur wire tail) s t ∧
      LoopAt l a t 218 cur wire q ∧ HasWord t 10 (decodedStatus tail) ∧
      HasWord t 22 (BitVec.ofNat 64 id.val) ∧
      (∃ m, Reply .linuxRV a.b m (bytes a t)
        (cur + BitVec.ofNat 64 (Quic.TPRead.width wire)) a.b.stop tail) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (sizeLog rest.Log a.b cur wire tail) ≤ 273 := by
  obtain ⟨u,r,start,src,stop,tag,remaining,bound⟩ := sizeInput e z rest h ok
  obtain ⟨t,path,back,limit⟩ := decodeWindow .size e z rest remaining.segment ne
    start.pc start.sp src stop
  refine ⟨t,r.append path,start.back e back,back.status,?_,⟨_,back.reply⟩,?_⟩
  · exact back.kept.word (by decide) tag
  · intro charge
    rw [sizeLog,costAppend]
    have := bound charge
    have := limit charge
    omega

end Quic.TPRead.RISCV64
