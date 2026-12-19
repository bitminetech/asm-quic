import Proofs.QuicTPReadX86StageCID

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

variable {j : Identity}

structure CIDInput (a : Invocation os) (t : Cpu) (j : Identity)
    (cur last : Address) (wire v : Wire) (q : Pending) : Prop where
  atPass : LoopAt a t (passSite j) cur wire q
  slot : t.regs.rdi = a.b.slot os.profile
  finish : wordAt (bytes t.mem) (cell os.profile a.b 24) = last
  count : wordAt (bytes t.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 v.length
  data : Stores t.mem.read (a.b.slot os.profile) v

def cidInputLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire)
    (j : Identity) (c : Context) (v xs : Wire) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  identityGuardLog α p b cur wire j c ++
    if j.allowed c = true ∧ v.length ≤ 20 then
      (stageCIDLog j p b (cursorAt b xs - BitVec.ofNat 64 v.length) v.length).map Observation.step
    else []

theorem cidInputLog_public (α : Type) (p : Profile) (b : Buffers) (cur : Address)
    {c d : Context} {y w ys : Wire} (ctx : PublicContext c d) (pub : PublicWire c d wire y)
    (ok : field wire = some (j.key,v,xs)) (sz : v.length = w.length)
    (tail : PublicWire c d xs ys) :
    cidInputLog α p b cur wire j c v xs = cidInputLog α p b cur y j d w ys := by
  have eq : j.allowed c = j.allowed d := by cases j <;> simp [Identity.allowed,ctx.server,ctx.retried]
  rw [cidInputLog,cidInputLog,identityGuardLog_public α p b cur ctx pub ok,eq,sz,cursorAt,cursorAt,tail.size]

theorem cidInput (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q) (ok : field wire = some (j.key,v,xs))
    (fresh : j.key ∉ q.seen) :
    ∃ t first body, Route engine os.profile a.b (decodedChildren a rest)
        (cidInputLog rest.Log os.profile a.b cur wire j (peerContext a) v xs) s t ∧
      (if j.allowed (peerContext a) = true ∧ v.length ≤ 20 then
        CIDInput a t j first (cursorAt a.b xs) body v {q with seen := j.key :: q.seen}
       else AtError a t) ∧
      Remaining a.b (bytes a.initial.mem) (cursorAt a.b xs) xs ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (cidInputLog rest.Log os.profile a.b cur wire j (peerContext a) v xs) ≤ 425 := by
  obtain ⟨u,first,body,path,check,span,bound⟩ := guardField e z rest h ok fresh
  have start : cursorAt a.b xs - BitVec.ofNat 64 v.length = first := by
    rw [span.payload.exclusive,relativeAddress,BitVec.add_sub_cancel]
  by_cases pass : j.allowed (peerContext a) = true ∧ v.length ≤ 20
  · rw [if_pos pass] at check
    obtain ⟨ready,finish,len,stored⟩ := check
    obtain ⟨t,run,atPass,slot,stop,count,data⟩ :=
      stageCID e (decodedChildren a rest) ready span.payload pass.2 len finish stored
    simp only [cidInputLog,if_pos pass,start]
    refine ⟨t,first,body,path.append run,⟨atPass,slot,stop,count,data⟩,span.remaining,?_⟩
    intro charge
    rw [costAppend,costSteps]
    have := bound charge
    have := stageCIDCost j os.profile a.b first v
    omega
  · rw [if_neg pass] at check
    simp only [cidInputLog,if_neg pass,List.append_nil]
    exact ⟨u,first,body,path,check,span.remaining,fun charge => Nat.le_trans (bound charge) (by decide)⟩

end Quic.TPRead.X86_64
