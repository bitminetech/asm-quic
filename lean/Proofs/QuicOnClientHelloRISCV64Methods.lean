import Proofs.QuicOnClientHelloCompression
import Proofs.QuicOnClientHelloRISCV64MethodCompare
import Proofs.QuicOnClientHelloRISCV64MethodGuard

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
open Quic.OnEE (word_read)

variable {cur mask : Address} {xs : Wire}

abbrev PrefixLog (α : Type) :=
  List (Observation (Sum (List Rd16.TraceEvent) (Sum (List Rd8.TraceEvent) α)))

def compressionLog (b : Buffers) (cur : Address) (α : Type) (xs : Wire) : PrefixLog α :=
  let beginLog := (methodsLog b).map Observation.step
  match OnClientHello.byte xs with
  | none => beginLog
  | some (n,ys) =>
    let countLog := beginLog ++ Octet.fieldLog .methods b cur α ++ (oneMethodLog b).map Observation.step
    if n = 1 then
      let checkLog := countLog ++ (methodLog b).map Observation.step
      match OnClientHello.byte ys with
      | none => checkLog
      | some _ => checkLog ++ Octet.fieldLog .method b (cur+1) α ++ (nullMethodLog b).map Observation.step
    else countLog

structure PrefixFailure (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (code : Nat) : Prop where
  known : code = 306 ∨ code = 303
  exit : ExitAt l a t (if code = 306 then 1412 else 1418)
  outside : ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
    bytes a t v.toNat = bytes a a.initial v.toNat

def CompressionResult (l : Load .linuxRV) (a : Invocation) (t : RAMMachine)
    (cur mask : Address) : Except Nat Wire → Prop
  | .error code => PrefixFailure l a t code
  | .ok ys => PrefixAt l a t (cur+1+1) mask ys 392

theorem checkCompression (e : Loaded l a) (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    (h : SuiteAt l a s cur cur [] xs mask 300) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (compressionLog a.b cur rest.Log xs) s t ∧
      CompressionResult l a t cur mask (compression xs) := by
  let c := decodedChildren a (Octet.decodedChildren a rest)
  obtain ⟨u,first,check⟩ := guardMethods e c h
  cases len : OnClientHello.byte xs with
  | none =>
    rw [if_pos (noByte len)] at check
    have fail : compression xs = .error 306 := by rw [noByte len];rfl
    simp only [compressionLog,len,fail,CompressionResult]
    exact ⟨u,first,Or.inl rfl,check.exit,check.outside⟩
  | some pair =>
    obtain ⟨count,ys⟩ := pair
    rw [if_neg (hasByte len)] at check
    obtain ⟨v,rd1,length,val⟩ := prefixByte .methods e y rest check len
    obtain ⟨_,_,_,small⟩ := byte_read len
    obtain ⟨w,cmp1,test⟩ := checkOneMethod e c length val small
    have pre := (first.append rd1).append cmp1
    by_cases one : count = 1
    · subst count
      rw [if_pos rfl] at test
      obtain ⟨r,guard,ready⟩ := guardMethod e c test
      have start := pre.append guard
      cases meth : OnClientHello.byte ys with
      | none =>
        rw [if_pos (noByte meth)] at ready
        have fail := missingMethod len meth
        simp only [compressionLog,len,meth,fail,CompressionResult]
        exact ⟨r,start,Or.inl rfl,ready.exit,ready.outside⟩
      | some pair =>
        obtain ⟨code,zs⟩ := pair
        rw [if_neg (hasByte meth)] at ready
        obtain ⟨q,rd2,method,val2⟩ := prefixByte .method e y rest ready meth
        obtain ⟨_,_,_,small2⟩ := byte_read meth
        obtain ⟨t,cmp2,done⟩ := checkNullMethod e c method val2 small2
        have run := (start.append rd2).append cmp2
        by_cases null : code = 0
        · subst code
          rw [if_pos rfl] at done
          simp only [compressionLog,len,meth,goodCompression len meth,CompressionResult]
          exact ⟨t,run,done⟩
        · rw [if_neg null] at done
          have fail := invalidMethod len meth null
          simp only [compressionLog,len,meth,fail,CompressionResult]
          exact ⟨t,run,Or.inr rfl,done.exit,done.outside⟩
    · rw [if_neg one] at test
      have fail := invalidCount len one
      simp only [compressionLog,len,if_neg one,fail,CompressionResult]
      exact ⟨w,pre,Or.inr rfl,test.exit,test.outside⟩

end Quic.OnClientHello.RISCV64
