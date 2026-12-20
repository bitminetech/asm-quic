import Proofs.QuicOnClientHelloMatchCharge
import Proofs.QuicOnClientHelloARM64InnerOffers
import Proofs.QuicOnClientHelloARM64MatchTest

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

open Quic.Put24.Contract (Profile)

def matcherChildren (a : Invocation os) (rest : Children Arm64.State) :=
  decodedChildren a (Octet.decodedChildren a (protocolChildren a (signatureChildren a rest)))

def matcherCallLog (p : Profile) (b : Buffers) (payload : Wire) (α : Type) :
    Matcher → List (Observation (MatchLog α))
  | .signature =>
    (checkSigLog b).map Observation.step ++
      [.nested .signature (.inr (.inr (.inr (.inl (signatureLog p b payload)))))] ++
      (signatureTestLog p b).map Observation.step ++
      (if SigalgsOk.offersP256 payload then (signatureMarkLog b).map Observation.step else [])
  | .alpn =>
    (checkLog b).map Observation.step ++
      [.nested .alpn (.inr (.inr (.inl (alpnLog p b payload))))] ++
      (alpnTestLog p b).map Observation.step ++
      (if AlpnLibp2p.offersLibp2p payload then (alpnMarkLog b).map Observation.step else [])

def matcherLog (k : Matcher) (p : Profile) (b : Buffers) (cur : Address) (payload : Wire)
    (α : Type) : List (Observation (MatchLog α)) :=
  (scratchLog k p b cur payload.length).map Observation.step ++
    if payload.length ≤ 4080 then matcherCallLog p b payload α k else []

theorem matcherCallCost {α : Type} (k : Matcher) (p : Profile) (b : Buffers)
    (payload : Wire) (count : α → Nat) :
    cost (matchCharge count) (matcherCallLog p b payload α k) ≤ 16*payload.length + 48 := by
  have hs := signatureBound b p payload
  have ha := protocolBound b p payload
  cases k <;> simp only [matcherCallLog,costAppend,costSteps,costNested,matchCharge,
    wordCharge,octetCharge,protocolCharge,signatureCharge] <;>
    split <;> simp only [costSteps,checkSigLog,checkLog,signatureTestLog,alpnTestLog,
      signatureMarkLog,alpnMarkLog,List.length_cons,List.length_nil,
      show ∀ f : MatchLog α → Nat, cost f [] = 0 from fun _ => rfl] <;> omega

theorem matcherCost {α : Type} (k : Matcher) (p : Profile) (b : Buffers) (cur : Address)
    (payload : Wire) (count : α → Nat) :
    cost (matchCharge count) (matcherLog k p b cur payload α) ≤ 23*payload.length + 144 := by
  have := scratchCost k p b cur payload.length
  rw [matcherLog,costAppend,costSteps]
  split
  · have := matcherCallCost k p b payload count
    omega
  · rw [show cost (matchCharge count) [] = 0 from rfl]
    omega

theorem runMatcherCall (k : Matcher) (e : Loaded l a) (z : ProtocolImage a) (y : SignatureImage a)
    (rest : Children Arm64.State) (h : Staged k a s cur payload xs q mark) :
    ∃ t, Route engine os.profile a.b (matcherChildren a rest) (matcherCallLog os.profile a.b payload rest.Log k) s t ∧
      LoopAt a t 660 (endOf cur payload) xs (k.update q payload) mark := by
  cases k with
  | signature =>
    obtain ⟨u,call,loop,val⟩ := checkSignature e y rest h
    obtain ⟨v,read,next⟩ := signatureTest e (matcherChildren a rest) loop val
    rw [matcherCallLog,Matcher.update,Matcher.accepts]
    cases eq : SigalgsOk.offersP256 payload
    · rw [eq,if_neg (by decide)] at next
      simp only [Bool.false_eq_true,if_false,List.append_nil]
      exact ⟨v,call.append read,next⟩
    · rw [eq,if_pos rfl] at next
      simp only [if_true]
      obtain ⟨t,mark,done⟩ := signatureMark e (matcherChildren a rest) next
      exact ⟨t,(call.append read).append mark,done⟩
  | alpn =>
    obtain ⟨u,call,loop,val⟩ := checkALPN e z (signatureChildren a rest) h
    obtain ⟨v,read,next⟩ := alpnTest e (matcherChildren a rest) loop val
    rw [matcherCallLog,Matcher.update,Matcher.accepts]
    cases eq : AlpnLibp2p.offersLibp2p payload
    · rw [eq,if_neg (by decide)] at next
      simp only [Bool.false_eq_true,if_false,List.append_nil]
      exact ⟨v,call.append read,next⟩
    · rw [eq,if_pos rfl] at next
      simp only [if_true]
      obtain ⟨t,mark,done⟩ := alpnMark e (matcherChildren a rest) next
      exact ⟨t,(call.append read).append mark,done⟩

theorem processMatcher (k : Matcher) (e : Loaded l a) (z : ProtocolImage a) (y : SignatureImage a)
    (rest : Children Arm64.State) (off : Nat)
    (h : PayloadAt a s (handlerOffset k.tag) cur payload xs q mark k.tag) :
    ∃ t, Route engine os.profile a.b (matcherChildren a rest) (matcherLog k os.profile a.b cur payload rest.Log) s t ∧
      Inner.Offered a t (endOf cur payload) xs mark (offer q k.tag off payload) := by
  obtain ⟨u,run,ready⟩ := stageMatcher k e (matcherChildren a rest) h
  rw [Matcher.reference,matcherLog]
  by_cases fit : payload.length ≤ 4080
  · rw [if_pos fit] at ready
    rw [if_pos fit,if_pos fit]
    obtain ⟨t,tail,done⟩ := runMatcherCall k e z y rest ready
    exact ⟨t,run.append tail,done⟩
  · rw [if_neg fit] at ready
    rw [if_neg fit,if_neg fit,List.append_nil]
    exact ⟨u,run,ready⟩

end Quic.OnClientHello.ARM64
