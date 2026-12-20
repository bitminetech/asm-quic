import Proofs.QuicOnClientHelloAddressing
import Expected.QuicOnClientHelloExecution

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.TPRead (Wire Context)

def suiteCode (hi lo : UInt8) : Nat := EthLib.Base.ByteOrder.ofBE [hi,lo]

theorem suiteCodeBound (hi lo : UInt8) : suiteCode hi lo < 65536 := by
  simpa [suiteCode] using EthLib.Base.ByteOrder.ofBE_lt [hi,lo]

theorem pairsCons (hi lo : UInt8) (xs : Wire) :
    pairs (hi::lo::xs) = (pairs xs).map (suiteCode hi lo :: ·) := by
  cases h : pairs xs <;> simp [pairs,h,Rd16.reference,suiteCode]

def markCipher (mask : Address) (code : Nat) :=
  if code = 4865 then mask ||| 2 else mask

def cipherMask (mask : Address) (offers : List Nat) :=
  if offers.contains 4865 then mask ||| 2 else mask

theorem cipherCons (mask : Address) (v : Nat) (vs : List Nat) :
    cipherMask mask (v::vs) = cipherMask (markCipher mask v) vs := by
  by_cases same : v = 4865
  · subst v
    simp [cipherMask,markCipher,BitVec.or_assoc]
  · have ne : 4865 ≠ v := Ne.symm same
    simp [cipherMask,markCipher,same,ne]

theorem oddSuiteList {wire xs ys body : Wire} {n : Nat}
    (field : OnEE.word wire = some (771,xs)) (sid : byte (xs.drop 32) = some (0,ys))
    (size : OnEE.word ys = some (n,body)) (fit : n ≤ body.length)
    (bad : pairs (body.take n) = none) (ctx : Context) (retry : Bool) (prior : OnClientHello.State) :
    reference ctx retry prior wire = (306,prior) := by
  simp [reference,prepare,parse,decode,field,sid,size,Nat.not_lt.mpr fit,bad,
    Bind.bind,Except.bind,OnEE.malformed]
  rfl

open Quic.HeapFree.Registered (Event)

def wordCharge {α : Type} (rest : α → Nat) : Sum (List Rd16.TraceEvent) α → Nat
  | .inl es => es.length
  | .inr log => rest log

theorem costAppend {α : Type} (count : α → Nat) (l r : List (Observation α)) :
    cost count (l ++ r) = cost count l + cost count r := by
  simp only [cost,List.map_append,List.sum_append]

theorem costSteps {α : Type} (count : α → Nat) (es : List Event) :
    cost count (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem costNested {α : Type} (count : α → Nat) (k : Callee) (log : α) :
    cost count [.nested k log] = count log := by simp [cost]

end Quic.OnClientHello.Registered
