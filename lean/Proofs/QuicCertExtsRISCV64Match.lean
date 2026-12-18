import Proofs.QuicCertExtsDirectory
import Proofs.QuicCertExtsRISCV64PairBytes

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def equalStepLog (b : Buffers) :=
  bumpLog b ++ moreBytesLog b

def compareLog (b : Buffers) (d : Target) (old k : Nat) : Key → Key → List Event
  | x::xs,y::ys =>
    let read := pairBytesLog b d old k ++ unequalLog b
    if x = y then (read ++ equalStepLog b) ++ compareLog b d old (k+1) xs ys else read
  | [],_ => duplicateLog b
  | _::_,[] => duplicateLog b

theorem compareBound (b : Buffers) (d : Target) (old k : Nat) (xs ys : Key) :
    (compareLog b d old k xs ys).length ≤ 7*xs.length + 1 := by
  have finish : (duplicateLog b).length = 1 := rfl
  have step : (equalStepLog b).length = 2 := rfl
  have branch : (unequalLog b).length = 1 := rfl
  induction xs generalizing k ys with
  | nil => rw [compareLog,finish];simp
  | cons x xs ih =>
    cases ys with
    | nil => rw [compareLog,finish];omega
    | cons y ys =>
      have size : (pairBytesLog b d old k).length = 4 := rfl
      have tail := ih (k+1) ys
      rw [compareLog,List.length_cons]
      split <;> simp only [List.length_append] <;> omega

def comparePC (xs : Key) := if xs = [] then 300 else 274

theorem compareKeys (e : Loaded load a) {xs ys : Key}
    (c : Comparing a s (comparePC xs) d j old k)
    (lft : Series a.b (original a) (old+k) xs) (rgt : Series a.b (original a) (d.pos+k) ys)
    (len : xs.length = ys.length) (rem : k + xs.length = d.width) (small : d.width ≤ 2048) :
    ∃ t, Runs a (compareLog a.b d old k xs ys) s t ∧
      Scoped .linuxRV a.b (compareLog a.b d old k xs ys) ∧ bytes a t = bytes a s ∧
      (if xs = ys then Live a t 562 else Searching a t 248 d j) := by
  induction xs generalizing k ys s with
  | nil =>
    cases ys with
    | cons => simp at len
    | nil =>
      simp only [comparePC,if_true] at c
      obtain ⟨t,path,eq,h⟩ := duplicate e c.search.lookup.key.measured.ready.active
      simp only [compareLog,if_true]
      exact ⟨t,path,duplicateScope e,eq,h⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [comparePC,List.cons_ne_nil,if_false] at c
      obtain ⟨u,read,first,got⟩ := pairBytes e c lft.head rgt.head
      obtain ⟨v,test,second,next⟩ := unequal e got
      have scope := (pairBytesScope e (d := d) (old := old) (k := k)
        lft.head.fits rgt.head.fits).append (unequalScope e)
      have prefixRun := read.append test
      rw [compareLog]
      by_cases same : x = y
      · subst y
        rw [if_neg (show ¬x ≠ x from fun ne => ne rfl)] at next
        simp only [if_true,List.cons.injEq,true_and]
        simp only [List.length_cons,Nat.succ.injEq] at len rem
        obtain ⟨w,inc,third,step⟩ := bump e next.cmp
        obtain ⟨q,loop,fourth,res⟩ := moreBytes e step (by omega) small
        have pc : (if k+1 < d.width then 274 else 300) = comparePC xs := by
          unfold comparePC
          simp only [←List.length_eq_zero_iff]
          split <;> split <;> omega
        rw [pc] at res
        have left := lft.tail
        have right := rgt.tail
        rw [Nat.add_assoc] at left right
        obtain ⟨t,path,ok,mem,out⟩ := ih res left right len (by omega)
        exact ⟨t,(prefixRun.append (inc.append loop)).append path,
          (scope.append ((bumpScope e).append (moreBytesScope e))).append ok,
          mem.trans (fourth.trans (third.trans (second.trans first))),out⟩
      · rw [if_pos same] at next
        simp only [List.cons.injEq,same,false_and,if_false]
        exact ⟨v,prefixRun,scope,second.trans first,next.cmp.search⟩

end Quic.CertExts.RISCV64
