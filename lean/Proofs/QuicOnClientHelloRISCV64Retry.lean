import Proofs.QuicOnClientHelloRISCV64CandidateBits

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

open Quic.Put24.Contract (Profile)

def retryLog (_p : Profile) (b : Buffers) (sent : Bool) (q : Offers) :=
  retryTestLog b ++
  if sent then illegalRejectLog b
  else seedLog b ++ x25519GateLog b ++
    if q.x25519 then []
    else fallbackLog b ++ p256GateLog b ++
      if q.p256 then [] else handshakeRejectLog b

theorem retryCost (p : Profile) (b : Buffers) (sent : Bool) (q : Offers) :
    (retryLog p b sent q).length ≤ 96 := by
  unfold retryLog
  repeat' first | split | exact Nat.le_of_ble_eq_true rfl

theorem retryRun (e : Loaded l a) (c : Children RAMMachine)
    (h : FlagsAt l a s 1364 q mark)
    (none : q.share = Option.none) (params : q.params = some payload) :
    ∃ t, Route engine .linuxRV a.b c
      ((retryLog .linuxRV a.b (sentRetry a.b (bytes a a.initial)) q).map Observation.step) s t ∧
      GroupResult l a t mark payload (selectGroup (sentRetry a.b (bytes a a.initial)) q) := by
  obtain ⟨u,r0,g0⟩ := retryTest e c h
  rw [retryLog,List.map_append,selectGroup,none]
  by_cases sent : sentRetry a.b (bytes a a.initial) = true
  · rw [if_pos sent] at g0
    simp only [sent,if_true]
    obtain ⟨t,err,done⟩ := illegalReject e c g0.scan.exit g0.scan.outside
    exact ⟨t,r0.append err,done⟩
  rw [if_neg sent] at g0
  simp only [if_neg sent,List.map_append]
  obtain ⟨v,r1,g1⟩ := seed e c g0 none params
  obtain ⟨w,r2,g2⟩ := x25519Gate e c g1
  by_cases first : q.x25519 = true
  · rw [if_pos first] at g2
    simp only [if_pos first,List.map_nil,List.append_nil]
    exact ⟨w,r0.append (r1.append r2),g2.selected⟩
  rw [if_neg first] at g2
  simp only [if_neg first,List.map_append]
  obtain ⟨y,r3,g3⟩ := fallback e c g2
  obtain ⟨z,r4,g4⟩ := p256Gate e c g3
  by_cases second : q.p256 = true
  · rw [if_pos second] at g4
    simp only [if_pos second,List.map_nil,List.append_nil]
    exact ⟨z,r0.append (r1.append (r2.append (r3.append r4))),g4.selected⟩
  rw [if_neg second] at g4
  simp only [if_neg second]
  obtain ⟨t,err,done⟩ := handshakeReject e c g4.exit g4.outside
  exact ⟨t,r0.append (r1.append (r2.append (r3.append (r4.append err)))),done⟩

end Quic.OnClientHello.RISCV64
