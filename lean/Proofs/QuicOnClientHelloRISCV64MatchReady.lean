import Proofs.QuicOnClientHelloRISCV64MatchStage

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
open Quic.OnEE (malformed)

def preparePC : Matcher → Nat
  | .signature => 1172
  | .alpn => 1238

def sizeLog (k : Matcher) (b : Buffers) :=
  match k with
  | .signature => Sig.matchSizeLog b
  | .alpn => Alpn.matchSizeLog b

def copySetupLog (k : Matcher) (p : Profile) (b : Buffers) :=
  match k with
  | .signature => Sig.prepareCopyLog b
  | .alpn => Alpn.prepareCopyLog b

theorem testLength (k : Matcher) (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s (handlerOffset k.tag) cur payload xs q mark k.tag) :
    ∃ t, Route engine .linuxRV a.b c ((sizeLog k a.b).map Observation.step) s t ∧
      SizedAt l a t (if 4080 < payload.length then 1412 else preparePC k) cur payload xs q mark := by
  cases k with
  | signature => exact Sig.matchSize e c h
  | alpn => exact Alpn.matchSize e c h

theorem prepareCopy (k : Matcher) (e : Loaded l a) (c : Children RAMMachine)
    (h : SizedAt l a s (preparePC k) cur payload xs q mark) (fit : payload.length ≤ 4080) :
    ∃ t, Route engine .linuxRV a.b c ((copySetupLog k .linuxRV a.b).map Observation.step) s t ∧
      CopyAt k l a t cur payload xs q mark 0 := by
  cases k with
  | signature => exact Sig.prepareCopy e c h fit
  | alpn => exact Alpn.prepareCopy e c h fit

def scratchLog (k : Matcher) (p : Profile) (b : Buffers) (cur : Address) (n : Nat) :=
  sizeLog k b ++ if n ≤ 4080 then copySetupLog k p b ++ stageLog k b cur n
    else decodeRejectLog b

theorem scratchCost (k : Matcher) (p : Profile) (b : Buffers) (cur : Address) (n : Nat) :
    (scratchLog k p b cur n).length ≤ 7*n + 96 := by
  unfold scratchLog
  split
  · rw [List.length_append,List.length_append,stageCost]
    have small : (sizeLog k b).length ≤ 6 ∧ (copySetupLog k p b).length ≤ 7 := by
      cases k <;> exact ⟨Nat.le_of_ble_eq_true rfl,Nat.le_of_ble_eq_true rfl⟩
    omega
  · refine Nat.le_trans ?_ (show 96 ≤ 7*n + 96 by omega)
    cases k <;> exact Nat.le_of_ble_eq_true rfl

theorem stageMatcher (k : Matcher) (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s (handlerOffset k.tag) cur payload xs q mark k.tag) :
    ∃ t, Route engine .linuxRV a.b c
      ((scratchLog k .linuxRV a.b cur payload.length).map Observation.step) s t ∧
      (if payload.length ≤ 4080 then Staged k l a t cur payload xs q mark
       else Rejected a t malformed) := by
  obtain ⟨u,pre,ready⟩ := testLength k e c h
  rw [scratchLog,List.map_append]
  by_cases fit : payload.length ≤ 4080
  · rw [if_neg (Nat.not_lt.mpr fit)] at ready
    simp only [if_pos fit,List.map_append]
    obtain ⟨v,prep,start⟩ := prepareCopy k e c ready fit
    obtain ⟨t,run,done⟩ := copyAll k e c start
    exact ⟨t,pre.append (prep.append run),done⟩
  · rw [if_pos (Nat.lt_of_not_ge fit)] at ready
    simp only [if_neg fit]
    obtain ⟨t,err,done⟩ := decodeReject e c ready.loop.scan.exit ready.loop.scan.outside
    exact ⟨t,pre.append err,done⟩

end Quic.OnClientHello.RISCV64
