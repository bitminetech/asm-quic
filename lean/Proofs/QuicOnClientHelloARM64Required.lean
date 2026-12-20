import Proofs.QuicOnClientHelloRequired
import Proofs.QuicOnClientHelloARM64ChoiceFlags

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
open Quic.TPRead (Context)

def requiredLog (p : Profile) (b : Buffers) (q : Offers) : List Event :=
  tls13GateLog b ++
  if q.tls13 then cipherGateLog b ++
    if q.cipher then signatureGateLog b ++
      if q.signature then alpnGateLog b ++
        if q.alpn then paramsGateLog b ++
          if q.params.isSome then [] else missingRejectLog p b
        else alpnRejectLog p b
      else handshakeRejectLog p b
    else handshakeRejectLog p b
  else versionRejectLog p b

theorem requiredPublic {c d : Context} {q t : Offers} (same : PublicOffers c d q t)
    (p : Profile) (b : Buffers) : requiredLog p b q = requiredLog p b t := by
  have seen := (publicFields same).1
  cases same
  simp only [requiredLog,seen]

theorem requiredCost (p : Profile) (b : Buffers) (q : Offers) :
    (requiredLog p b q).length ≤ 96 := by
  unfold requiredLog
  repeat' first | split | exact Nat.le_of_ble_eq_true rfl

def Tested (a : Invocation os) (t : Arm64.State) (q : Offers) (mark : Address) :
    Except Nat Wire → Prop
  | .error code => Rejected a t code
  | .ok data => FlagsAt a t 1888 q mark ∧ q.params = some data

theorem requiredRun (e : Loaded l a) (c : Children Arm64.State)
    (h : ScanAt a s 1868 q mark) :
    ∃ t, Route engine os.profile a.b c ((requiredLog os.profile a.b q).map Observation.step) s t ∧
      Tested a t q mark (required q) := by
  rw [requiredLog,required,List.map_append]
  have g0 : FlagsAt a s 1868 q mark := ⟨h⟩
  obtain ⟨u1,r1,g1⟩ := tls13Gate e c g0
  by_cases yes1 : q.tls13 = true
  case neg =>
    rw [if_neg yes1] at g1
    rw [if_neg yes1,if_neg yes1]
    obtain ⟨t,err,done⟩ := versionReject e c g1.scan.exit g1.scan.outside
    exact ⟨t,(r1.append err),done⟩
  rw [if_pos yes1] at g1
  rw [if_pos yes1,if_pos yes1,List.map_append]
  obtain ⟨u2,r2,g2⟩ := cipherGate e c g1
  by_cases yes2 : q.cipher = true
  case neg =>
    rw [if_neg yes2] at g2
    rw [if_neg yes2,if_neg yes2]
    obtain ⟨t,err,done⟩ := handshakeReject e c g2.scan.exit g2.scan.outside
    exact ⟨t,(r1.append (r2.append err)),done⟩
  rw [if_pos yes2] at g2
  rw [if_pos yes2,if_pos yes2,List.map_append]
  obtain ⟨u3,r3,g3⟩ := signatureGate e c g2
  by_cases yes3 : q.signature = true
  case neg =>
    rw [if_neg yes3] at g3
    rw [if_neg yes3,if_neg yes3]
    obtain ⟨t,err,done⟩ := handshakeReject e c g3.scan.exit g3.scan.outside
    exact ⟨t,(r1.append (r2.append (r3.append err))),done⟩
  rw [if_pos yes3] at g3
  rw [if_pos yes3,if_pos yes3,List.map_append]
  obtain ⟨u4,r4,g4⟩ := alpnGate e c g3
  by_cases yes4 : q.alpn = true
  case neg =>
    rw [if_neg yes4] at g4
    rw [if_neg yes4,if_neg yes4]
    obtain ⟨t,err,done⟩ := alpnReject e c g4.scan.exit g4.scan.outside
    exact ⟨t,(r1.append (r2.append (r3.append (r4.append err)))),done⟩
  rw [if_pos yes4] at g4
  rw [if_pos yes4,if_pos yes4,List.map_append]
  obtain ⟨u5,r5,g5⟩ := paramsGate e c g4
  cases eq : q.params with
  | none =>
    rw [eq,if_neg (by decide)] at g5
    rw [if_neg (by decide)]
    obtain ⟨t,err,done⟩ := missingReject e c g5.scan.exit g5.scan.outside
    exact ⟨t,(r1.append (r2.append (r3.append (r4.append (r5.append err))))),done⟩
  | some data =>
    rw [eq,if_pos (show (some data).isSome = true from rfl)] at g5
    rw [if_pos (show (some data).isSome = true from rfl),List.map_nil,List.append_nil]
    exact ⟨u5,(r1.append (r2.append (r3.append (r4.append r5)))),g5,eq⟩

end Quic.OnClientHello.ARM64
