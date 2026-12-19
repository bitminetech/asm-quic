import Proofs.QuicTPReadX86Eligibility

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

def identityGuardLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire)
    (j : Identity) (c : Context) : List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  knownLog α p b cur wire j.key ++ (eligibilityLog b j c.server).map Observation.step ++
    if j.allowed c then (identitySizeLog p b j).map Observation.step else []

theorem identityGuardLog_public (α : Type) (p : Profile) (b : Buffers) (cur : Address)
    {c d : Context} {y : Wire} (ctx : PublicContext c d) (pub : PublicWire c d wire y)
    (ok : field wire = some (j.key,v,xs)) :
    identityGuardLog α p b cur wire j c = identityGuardLog α p b cur y j d := by
  have eq : j.allowed c = j.allowed d := by cases j <;> simp [Identity.allowed,ctx.server,ctx.retried]
  rw [identityGuardLog,identityGuardLog,knownLog,knownLog,fieldLog_public α p b cur pub ok,eq,ctx.server]

theorem guardCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (cur : Address)
    (wire : Wire) (j : Identity) (c : Context)
    (bound : cost (decoderCharge charge) (knownLog α p b cur wire j.key) ≤ 311) :
    cost (decoderCharge charge) (identityGuardLog α p b cur wire j c) ≤ 321 := by
  have roles : (eligibilityLog b j c.server).length ≤ 7 := by
    cases j <;> cases c.server <;> simp [eligibilityLog,originalRoleLog,retryRoleLog,retryFlagLog]
  have lengths : (identitySizeLog p b j).length ≤ 3 := by cases j <;> simp [identitySizeLog,originalSizeLog,initialSizeLog,retrySizeLog]
  rw [identityGuardLog,costAppend,costAppend,costSteps]
  split
  · rw [costSteps];omega
  · change _ + 0 ≤ _
    omega

theorem guardField (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q) (ok : field wire = some (j.key,v,xs))
    (fresh : j.key ∉ q.seen) :
    ∃ t first body, Route engine os.profile a.b (decodedChildren a rest)
        (identityGuardLog rest.Log os.profile a.b cur wire j (peerContext a)) s t ∧
      (if j.allowed (peerContext a) = true ∧ v.length ≤ 20 then
        LoopAt a t (prepareSite j) first body {q with seen := j.key :: q.seen} ∧
        wordAt (bytes t.mem) (cell os.profile a.b 24) = (cursorAt a.b xs) ∧
        t.regs.r8 = BitVec.ofNat 64 v.length ∧
        wordAt (bytes t.mem) (cell os.profile a.b 16) = BitVec.ofNat 64 v.length
       else AtError a t) ∧
      Span a.b (bytes a.initial.mem) cur first (cursorAt a.b xs) wire v xs j.key ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (identityGuardLog rest.Log os.profile a.b cur wire j (peerContext a)) ≤ 321 := by
  obtain ⟨u,first,body,id,n,path,mark,args,_,len,_,_,span,bound⟩ :=
    freshField e z rest h ok j.known fresh
  have stop := span.remaining.address
  rw [stop] at span
  have budget := fun charge => guardCost charge os.profile a.b cur wire j (peerContext a) (bound charge)
  obtain ⟨w,r,check,data⟩ := eligibility e (decodedChildren a rest) mark args fresh
  by_cases allow : j.allowed (peerContext a) = true
  · rw [if_pos allow] at check
    obtain ⟨t,r',done,last,size⟩ := sizeGuard e (decodedChildren a rest) check data
    refine ⟨t,first,body,?_,?_,span,budget⟩
    · rw [identityGuardLog,if_pos allow];exact (path.append r).append r'
    · rw [stop] at last
      rw [len] at size done
      by_cases fits : v.length ≤ 20
      · rw [if_neg (Nat.not_lt.mpr fits)] at done
        rw [if_pos ⟨allow,fits⟩]
        exact ⟨done,last,size⟩
      · rw [if_pos (Nat.lt_of_not_ge fits)] at done
        rw [if_neg (fun p => fits p.2)]
        exact ⟨_,_,_,done⟩
  · rw [if_neg allow] at check
    refine ⟨w,first,body,?_,?_,span,budget⟩
    · rw [identityGuardLog,if_neg allow,List.append_nil];exact path.append r
    · rw [if_neg (fun p => allow p.1)]
      exact ⟨_,_,_,check⟩

end Quic.TPRead.X86_64
