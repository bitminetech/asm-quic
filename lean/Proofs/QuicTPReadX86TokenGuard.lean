import Proofs.QuicTPReadX86TokenSize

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

def tokenGuardLog (α : Type) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire)
    (c : Context) : List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  knownLog α p b cur wire 2 ++ (tokenRoleLog b).map Observation.step ++
    if c.server = false then (tokenSizeLog p b).map Observation.step else []

theorem tokenGuardLog_public (α : Type) (p : Profile) (b : Buffers) (cur : Address)
    {c d : Context} {y : Wire} (ctx : PublicContext c d) (pub : PublicWire c d wire y)
    (ok : field wire = some (2,v,xs)) :
    tokenGuardLog α p b cur wire c = tokenGuardLog α p b cur y d := by
  rw [tokenGuardLog,tokenGuardLog,knownLog,knownLog,fieldLog_public α p b cur pub ok,ctx.server]

theorem tokenGuard (e : Loaded l a) (z : DecoderGrant a) (rest : Children Cpu)
    (h : LoopAt a s 108 cur wire q) (ok : field wire = some (2,v,xs))
    (fresh : 2 ∉ q.seen) :
    ∃ t first body, Route engine os.profile a.b (decodedChildren a rest)
        (tokenGuardLog rest.Log os.profile a.b cur wire (peerContext a)) s t ∧
      (if (peerContext a).server = false ∧ v.length = 16 then
        MarkedAt a t 988 first body q 2 ∧
        wordAt (bytes t.mem) (cell os.profile a.b 24) = (cursorAt a.b xs)
       else AtError a t) ∧
      Span a.b (bytes a.initial.mem) cur first (cursorAt a.b xs) wire v xs 2 ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (tokenGuardLog rest.Log os.profile a.b cur wire (peerContext a)) ≤ 315 := by
  obtain ⟨u,first,body,id,n,path,mark,args,_,len,_,_,span,bound⟩ :=
    freshField e z rest h ok (by decide) fresh
  have stop := span.remaining.address
  rw [stop] at span
  have budget (charge : rest.Log → Nat) : cost (decoderCharge charge)
      (tokenGuardLog rest.Log os.profile a.b cur wire (peerContext a)) ≤ 315 := by
    have bd := bound charge
    rw [tokenGuardLog,costAppend,costAppend,costSteps]
    have nr : (tokenRoleLog a.b).length = 2 := rfl
    have ns : (tokenSizeLog os.profile a.b).length = 2 := rfl
    split
    · rw [costSteps];omega
    · change _ + 0 ≤ _
      omega
  obtain ⟨w,r,check,data⟩ := tokenRoleCheck e (decodedChildren a rest) mark args
  change MarkedAt a w (if (peerContext a).server = false then 976 else 1441) first body q 2 at check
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

end Quic.TPRead.X86_64
