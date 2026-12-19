import Proofs.QuicTPReadRISCV64IntegerReadback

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

theorem integerHandler (kind : IntegerID key) : handler key = 312 := by
  have scalar := kind.scalar
  simp at scalar
  simp [handler,Selector.key,scalar]

def integerLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire)
    (key : Nat) (v xs : Wire) : List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  knownLog α b cur wire key ++
    valueLog α b (cursorAt b xs - BitVec.ofNat 64 v.length) v

theorem integerLog_public (α : Type) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y ys : Wire} (pub : PublicWire ctx ctx' wire y)
    (ok : field wire = some (key,v,xs)) (tail : PublicWire ctx ctx' xs ys) :
    integerLog α b cur wire key v xs = integerLog α b cur y key v ys := by
  rw [integerLog,integerLog,knownLog,knownLog,fieldLog_public α b cur pub ok,
    cursorAt,cursorAt,tail.size]

theorem integerField (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q) (ok : field wire = some (key,v,xs))
    (kind : IntegerID key) (fresh : key ∉ q.seen) :
    ∃ t first body, Route engine .linuxRV a.b (decodedChildren a rest)
        (integerLog rest.Log a.b cur wire key v xs) s t ∧
      ValueAt l a t first (cursorAt a.b xs) body {q with seen := key :: q.seen} key (integerValue v) ∧
      Remaining a.b (bytes a a.initial) (cursorAt a.b xs) xs ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (integerLog rest.Log a.b cur wire key v xs) ≤ 451 := by
  obtain ⟨u,first,body,id,n,path,mark,args,eq,len,_,_,span,bound⟩ :=
    freshField e z rest h ok kind.known fresh
  rw [integerHandler kind] at mark
  have keep := mark.note kind.known fresh (by have := kind.scalar;simp at this;omega)
  have info := args.integerArgs
  rw [eq] at info
  obtain ⟨t,r,done,limit⟩ := integerReadback e z rest keep info span.payload span.lastNonzero
  have start : cursorAt a.b xs - BitVec.ofNat 64 v.length = first := by
    rw [← span.remaining.address,← len,BitVec.add_sub_cancel]
  have remaining := span.remaining
  rw [span.remaining.address] at done remaining
  rw [integerLog,start]
  refine ⟨t,first,body,path.append r,done,remaining,?_⟩
  intro charge
  rw [costAppend]
  have := bound charge
  have := limit charge
  omega

end Quic.TPRead.RISCV64
