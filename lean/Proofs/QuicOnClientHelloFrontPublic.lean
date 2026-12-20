import Proofs.QuicOnClientHelloFront

namespace Quic.OnClientHello.Registered
open Quic.TPRead (Wire Context)
open Quic.OnEE (word word_read)

set_option maxHeartbeats 1500000

variable {wire x y suites exts xs ys body : Wire} {c d : Context}
  {path : HeaderPath} {result : HeaderDecision} {n : Nat}

inductive PublicDecision (c d : Context) : HeaderDecision → HeaderDecision → Prop where
  | reject (code : Nat) : PublicDecision c d (.reject code) (.reject code)
  | scan (n : Nat) (values : List Nat) {left right : Wire} (block : PublicBlock c d left right) :
      PublicDecision c d (.scan n values left) (.scan n values right)

theorem prefixOdd (h : Prefix wire n suites exts) (bad : pairs suites = none) :
    Front wire (.odd suites) (.reject 306) := by
  cases h with
  | read field sid size fit _ _ _ => exact .odd field sid size fit bad

theorem sameBlock (c : Context) (xs : Wire) : PublicBlock c c xs xs := by
  cases dec : OnEE.extension xs with
  | none => exact .stop rfl rfl dec dec
  | some fields =>
    obtain ⟨tag,value,tail⟩ := fields
    have shorter := OnEE.extension_size dec
    refine .next dec dec rfl ?_ (sameBlock c tail)
    by_cases tp : tag = 57
    · exact .params tp (TPRead.PublicWire.refl c value)
    · exact .common tp rfl
termination_by xs.length
decreasing_by omega

theorem pairedFront (h : PublicMessage c d x y) :
    ∃ path left right, Front x path left ∧ Front y path right ∧ PublicDecision c d left right := by
  cases h with
  | same ctx bytes =>
    subst d
    subst y
    obtain ⟨path,out,plan⟩ := Front.cover x
    refine ⟨path,out,out,plan,plan,?_⟩
    cases out with
    | reject code => exact .reject code
    | scan n values => exact .scan n values (sameBlock _ _)
  | @body n suites a b left right block =>
    cases parsed : pairs suites with
    | none => exact ⟨_,_,_,prefixOdd left parsed,prefixOdd right parsed,.reject 306⟩
    | some vs => exact ⟨_,_,_,.ready left parsed,.ready right parsed,.scan n vs block⟩

theorem bodySize (field : word wire = some (771,xs))
    (sid : byte (xs.drop 32) = some (0,ys)) (size : word ys = some (n,body)) :
    wire.length = 37 + body.length := by
  obtain ⟨_,_,eq,_⟩ := word_read field
  obtain ⟨_,drop,_⟩ := byte_read sid
  obtain ⟨_,_,rest,_⟩ := word_read size
  have len := congrArg List.length drop
  simp only [eq,rest,List.length_cons,List.length_drop] at len ⊢
  omega

theorem prefixSize (h : Prefix wire n suites exts) :
    suites.length = n ∧ wire.length = 41 + n + exts.length := by
  cases h with
  | @read xs ys n body zs tail exts field sid size fit methods method block =>
    have total := bodySize field sid size
    obtain ⟨_,one,_⟩ := byte_read methods
    obtain ⟨_,two,_⟩ := byte_read method
    have rest := exactWordSpan block
    have len := congrArg List.length one
    simp only [two,List.length_cons,List.length_drop] at len
    rw [List.length_take,Nat.min_eq_left fit]
    omega

def HeaderPath.suiteBytes : HeaderPath → Nat
  | .odd data | .ready data => data.length
  | .methods n _ _ | .block n _ _ => n
  | _ => 0

theorem Front.size (h : Front wire path result) : path.suiteBytes ≤ wire.length := by
  cases h with
  | odd field sid size fit _ =>
    have total := bodySize field sid size
    simp only [HeaderPath.suiteBytes,List.length_take,Nat.min_eq_left fit]
    omega
  | methods field sid size fit _ _ | block field sid size fit _ _ _ =>
    have total := bodySize field sid size
    simp only [HeaderPath.suiteBytes]
    omega
  | ready head _ =>
    obtain ⟨len,total⟩ := prefixSize head
    simp only [HeaderPath.suiteBytes]
    omega
  | _ => exact Nat.zero_le _

theorem Front.scan {values : List Nat} (h : Front wire path (.scan n values exts)) :
    wire.length = 41 + n + exts.length ∧
    parse wire = decode (scan (exts.length/4) (41+n) {cipher := values.contains 4865} exts) := by
  cases h with
  | ready head parsed =>
    refine ⟨(prefixSize head).2,?_⟩
    rw [head.result,parsed]
    rfl

theorem exactWord {tail : Wire} (h : exactList word tail = some exts) :
    word tail = some (exts.length,exts) := by
  cases eq : word tail with
  | none => simp [exactList,eq] at h
  | some fields =>
    obtain ⟨len,rest⟩ := fields
    simp [exactList,eq,guard] at h
    split at h
    · rename_i good
      simp at h
      subst len
      subst rest
      rfl
    · contradiction

def cipherEnd (b : Buffers) (n : Nat) := b.start+2+32+1+2 + BitVec.ofNat 64 n
def blockStart (b : Buffers) (n : Nat) := cipherEnd b n + 1 + 1
def extensionStart (b : Buffers) (n : Nat) := blockStart b n + 2

theorem extensionOffset (b : Buffers) (n : Nat) :
    extensionStart b n = b.start + BitVec.ofNat 64 (41+n) := by
  simp only [extensionStart,blockStart,cipherEnd,BitVec.ofNat_add]
  bv_omega

end Quic.OnClientHello.Registered
