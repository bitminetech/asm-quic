import Proofs.QuicTPReadRISCV64TokenSize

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

def tokenGuardLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire)
    (c : Context) : List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  knownLog α b cur wire 2 ++ (tokenRoleLog b).map Observation.step ++
    if c.server = false then (tokenSizeLog b).map Observation.step else []

theorem tokenGuardLog_public (α : Type) (b : Buffers) (cur : Address)
    {c d : Context} {y : Wire} (ctx : PublicContext c d) (pub : PublicWire c d wire y)
    (ok : field wire = some (2,v,xs)) :
    tokenGuardLog α b cur wire c = tokenGuardLog α b cur y d := by
  rw [tokenGuardLog,tokenGuardLog,knownLog,knownLog,fieldLog_public α b cur pub ok,ctx.server]

theorem tokenGuard (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q) (ok : field wire = some (2,v,xs))
    (fresh : 2 ∉ q.seen) :
    ∃ t first body, Route engine .linuxRV a.b (decodedChildren a rest)
        (tokenGuardLog rest.Log a.b cur wire (peerContext a)) s t ∧
      (if (peerContext a).server = false ∧ v.length = 16 then
        MarkedAt l a t 630 first body q 2 ∧
        HasWord t 24 (cursorAt a.b xs)
       else AtError l a t) ∧
      Span a.b (bytes a a.initial) cur first (cursorAt a.b xs) wire v xs 2 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (tokenGuardLog rest.Log a.b cur wire (peerContext a)) ≤ 315 := by
  obtain ⟨u,first,body,id,n,path,mark,args,_,len,_,_,span,bound⟩ :=
    freshField e z rest h ok (by decide) fresh
  have stop := span.remaining.address
  rw [stop] at span
  have budget (charge : rest.Log → Nat) : cost (decoderCharge charge)
      (tokenGuardLog rest.Log a.b cur wire (peerContext a)) ≤ 315 := by
    have bd := bound charge
    rw [tokenGuardLog,costAppend,costAppend,costSteps]
    have nr : (tokenRoleLog a.b).length = 2 := rfl
    have ns : (tokenSizeLog a.b).length = 2 := rfl
    split
    · rw [costSteps];omega
    · change _ + 0 ≤ _
      omega
  obtain ⟨w,r,check,data⟩ := tokenRoleCheck e (decodedChildren a rest) mark args
  change MarkedAt l a w (if (peerContext a).server = false then 624 else 1054) first body q 2 at check
  by_cases allow : (peerContext a).server = false
  · rw [if_pos allow] at check
    obtain ⟨t,r',done,last⟩ := tokenSizeCheck e (decodedChildren a rest) check data
    refine ⟨t,first,body,?_,?_,span,budget⟩
    · rw [tokenGuardLog,if_pos allow];exact (path.append r).append r'
    · rw [stop] at last
      rw [len] at done
      simp only [allow,true_and]
      by_cases fits : v.length = 16
      · simp only [ne_eq,fits,not_true_eq_false,if_false] at done
        rw [if_pos (fits)]
        exact ⟨done,last⟩
      · rw [if_pos fits] at done
        rw [if_neg (fits)]
        exact done.tokenError fresh
  · rw [if_neg allow] at check
    refine ⟨w,first,body,?_,?_,span,budget⟩
    · rw [tokenGuardLog,if_neg allow,List.append_nil];exact path.append r
    · simp only [allow,Bool.true_eq_false,false_and,if_false]
      exact check.tokenError fresh

end Quic.TPRead.RISCV64
