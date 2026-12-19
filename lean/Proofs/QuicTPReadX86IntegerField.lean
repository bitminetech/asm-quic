import Proofs.QuicTPReadX86IntegerReadback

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

theorem integerHandler (kind : IntegerID key) : handler key = 504 := by
  have scalar := kind.scalar
  simp at scalar
  simp [handler,Selector.key,scalar]

def integerLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire)
    (key : Nat) (v xs : Wire) : List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  knownLog α p b cur wire key ++
    valueLog α p b (cursorAt b xs - BitVec.ofNat 64 v.length) v

theorem integerLog_public (α : Type) (p : Profile) (b : Buffers) (cur : Address)
    {ctx ctx' : Context} {y ys : Wire} (pub : PublicWire ctx ctx' wire y)
    (ok : field wire = some (key,v,xs)) (tail : PublicWire ctx ctx' xs ys) :
    integerLog α p b cur wire key v xs = integerLog α p b cur y key v ys := by
  rw [integerLog,integerLog,knownLog,knownLog,fieldLog_public α p b cur pub ok,
    cursorAt,cursorAt,tail.size]

theorem integerField (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q) (ok : field wire = some (key,v,xs))
    (kind : IntegerID key) (fresh : key ∉ q.seen) :
    ∃ t first body, Route engine os.profile a.b (decodedChildren a rest)
        (integerLog rest.Log os.profile a.b cur wire key v xs) s t ∧
      ValueAt a t first (cursorAt a.b xs) body {q with seen := key :: q.seen} key (integerValue v) ∧
      Remaining a.b (bytes a.initial.mem) (cursorAt a.b xs) xs ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (integerLog rest.Log os.profile a.b cur wire key v xs) ≤ 451 := by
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

end Quic.TPRead.X86_64
