import Proofs.QuicOnClientHelloCompression
import Proofs.QuicOnClientHelloARM64MethodCompare
import Proofs.QuicOnClientHelloARM64MethodGuard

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
open Quic.OnEE (word_read)

open Arm64

variable {cur mask : Address} {xs : Wire}

abbrev PrefixLog (α : Type) :=
  List (Observation (Sum (List Rd16.TraceEvent) (Sum (List Rd8.TraceEvent) α)))

def compressionLog (p : Profile) (b : Buffers) (cur : Address) (α : Type) (xs : Wire) : PrefixLog α :=
  let beginLog := (methodsLog b).map Observation.step
  match OnClientHello.byte xs with
  | none => beginLog
  | some (n,ys) =>
    let countLog := beginLog ++ Octet.fieldLog .methods p b cur α ++ (oneMethodLog b).map Observation.step
    if n = 1 then
      let checkLog := countLog ++ (methodLog b).map Observation.step
      match OnClientHello.byte ys with
      | none => checkLog
      | some _ => checkLog ++ Octet.fieldLog .method p b (cur+1) α ++ (nullMethodLog b).map Observation.step
    else countLog

structure PrefixFailure (a : Invocation os) (t : Arm64.State) (code : Nat) : Prop where
  known : code = 306 ∨ code = 303
  exit : ExitAt a t (if code = 306 then 1972 else 1980)
  outside : ∀ v : Address, ¬ (a.b.scratch os.profile).Contains v →
    bytes t.mem v.toNat = bytes a.initial.mem v.toNat

def CompressionResult (a : Invocation os) (t : Arm64.State)
    (cur mask : Address) : Except Nat Wire → Prop
  | .error code => PrefixFailure a t code
  | .ok ys => PrefixAt a t (cur+1+1) mask ys 564

theorem checkCompression (e : Loaded l a) (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    (h : SuiteAt a s cur cur [] xs mask 420) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (compressionLog os.profile a.b cur rest.Log xs) s t ∧
      CompressionResult a t cur mask (compression xs) := by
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

end Quic.OnClientHello.ARM64
