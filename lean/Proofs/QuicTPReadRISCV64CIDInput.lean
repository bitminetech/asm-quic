import Proofs.QuicTPReadRISCV64StageCID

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

variable {j : Identity}

structure CIDInput (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (j : Identity)
    (cur last : Address) (wire v : Wire) (q : Pending) : Prop where
  atPass : LoopAt l a t (passSite j) cur wire q
  slot : HasWord t 10 (a.b.slot .linuxRV)
  finish : HasWord t 24 last
  count : HasWord t 23 (BitVec.ofNat 64 v.length)
  data : Stores (fun v => mappedBytes (mapping a t) v 1) (a.b.slot .linuxRV) v

def cidInputLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire)
    (j : Identity) (c : Context) (v xs : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  identityGuardLog α b cur wire j c ++
    if j.allowed c = true ∧ v.length ≤ 20 then
      (stageCIDLog j b (cursorAt b xs - BitVec.ofNat 64 v.length) v.length).map Observation.step
    else []

theorem cidInputLog_public (α : Type) (b : Buffers) (cur : Address)
    {c d : Context} {y w ys : Wire} (ctx : PublicContext c d) (pub : PublicWire c d wire y)
    (ok : field wire = some (j.key,v,xs)) (sz : v.length = w.length)
    (tail : PublicWire c d xs ys) :
    cidInputLog α b cur wire j c v xs = cidInputLog α b cur y j d w ys := by
  have eq : j.allowed c = j.allowed d := by cases j <;> simp [Identity.allowed,ctx.server,ctx.retried]
  rw [cidInputLog,cidInputLog,identityGuardLog_public α b cur ctx pub ok,eq,sz,cursorAt,cursorAt,tail.size]

theorem cidInput (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q) (ok : field wire = some (j.key,v,xs))
    (fresh : j.key ∉ q.seen) :
    ∃ t first body, Route engine .linuxRV a.b (decodedChildren a rest)
        (cidInputLog rest.Log a.b cur wire j (peerContext a) v xs) s t ∧
      (if j.allowed (peerContext a) = true ∧ v.length ≤ 20 then
        CIDInput l a t j first (cursorAt a.b xs) body v {q with seen := j.key :: q.seen}
       else AtError l a t) ∧
      Remaining a.b (bytes a a.initial) (cursorAt a.b xs) xs ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (cidInputLog rest.Log a.b cur wire j (peerContext a) v xs) ≤ 425 := by
  obtain ⟨u,first,body,path,check,span,bound⟩ := guardField e z rest h ok fresh
  have start : cursorAt a.b xs - BitVec.ofNat 64 v.length = first := by
    rw [span.payload.exclusive,relativeAddress,BitVec.add_sub_cancel]
  by_cases pass : j.allowed (peerContext a) = true ∧ v.length ≤ 20
  · rw [if_pos pass] at check
    obtain ⟨ready,finish,len⟩ := check
    obtain ⟨t,run,atPass,slot,stop,count,data⟩ :=
      stageCID e (decodedChildren a rest) ready span.payload pass.2 len finish
    simp only [cidInputLog,if_pos pass,start]
    refine ⟨t,first,body,path.append run,⟨atPass,slot,stop,count,data⟩,span.remaining,?_⟩
    intro charge
    rw [costAppend,costSteps]
    have := bound charge
    have := stageCIDCost j a.b first v
    omega
  · rw [if_neg pass] at check
    simp only [cidInputLog,if_neg pass,List.append_nil]
    exact ⟨u,first,body,path,check,span.remaining,fun charge => Nat.le_trans (bound charge) (by decide)⟩

end Quic.TPRead.RISCV64
