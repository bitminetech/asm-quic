import Proofs.QuicTPReadRISCV64Eligibility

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

def identityGuardLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire)
    (j : Identity) (c : Context) : List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  knownLog α b cur wire j.key ++ (eligibilityLog b j c.server).map Observation.step ++
    if j.allowed c then (identitySizeLog b j).map Observation.step else []

theorem identityGuardLog_public (α : Type) (b : Buffers) (cur : Address)
    {c d : Context} {y : Wire} (ctx : PublicContext c d) (pub : PublicWire c d wire y)
    (ok : field wire = some (j.key,v,xs)) :
    identityGuardLog α b cur wire j c = identityGuardLog α b cur y j d := by
  have eq : j.allowed c = j.allowed d := by cases j <;> simp [Identity.allowed,ctx.server,ctx.retried]
  rw [identityGuardLog,identityGuardLog,knownLog,knownLog,fieldLog_public α b cur pub ok,eq,ctx.server]

theorem guardCost {α : Type} (charge : α → Nat) (b : Buffers) (cur : Address)
    (wire : Wire) (j : Identity) (c : Context)
    (bound : cost (decoderCharge charge) (knownLog α b cur wire j.key) ≤ 311) :
    cost (decoderCharge charge) (identityGuardLog α b cur wire j c) ≤ 321 := by
  have roles : (eligibilityLog b j c.server).length ≤ 7 := by
    cases j <;> cases c.server <;> simp [eligibilityLog,originalRoleLog,retryRoleLog,retryFlagLog]
  have lengths : (identitySizeLog b j).length ≤ 3 := by cases j <;> simp [identitySizeLog,originalSizeLog,initialSizeLog,retrySizeLog]
  rw [identityGuardLog,costAppend,costAppend,costSteps]
  split
  · rw [costSteps];omega
  · change _ + 0 ≤ _
    omega

theorem guardField (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q) (ok : field wire = some (j.key,v,xs))
    (fresh : j.key ∉ q.seen) :
    ∃ t first body, Route engine .linuxRV a.b (decodedChildren a rest)
        (identityGuardLog rest.Log a.b cur wire j (peerContext a)) s t ∧
      (if j.allowed (peerContext a) = true ∧ v.length ≤ 20 then
        LoopAt l a t (prepareSite j) first body {q with seen := j.key :: q.seen} ∧
        HasWord t 24 (cursorAt a.b xs) ∧
        HasWord t 23 (BitVec.ofNat 64 v.length)
       else AtError l a t) ∧
      Span a.b (bytes a a.initial) cur first (cursorAt a.b xs) wire v xs j.key ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (identityGuardLog rest.Log a.b cur wire j (peerContext a)) ≤ 321 := by
  obtain ⟨u,first,body,id,n,path,mark,args,_,len,_,_,span,bound⟩ :=
    freshField e z rest h ok j.known fresh
  have stop := span.remaining.address
  rw [stop] at span
  have budget := fun charge => guardCost charge a.b cur wire j (peerContext a) (bound charge)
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

end Quic.TPRead.RISCV64
