import Proofs.QuicOnClientHelloCompression
import Proofs.QuicOnClientHelloDisclosure

namespace Quic.OnClientHello.Registered
open Quic.TPRead (Wire Context)
open Quic.OnEE (word)

set_option maxHeartbeats 1500000

/-- The trace uses the fields reached before rejection. On a successful
    prefix it uses only the cipher list, whose size is its declared length. -/
inductive HeaderPath where
  | short
  | version
  | random (remaining : Nat)
  | session
  | missingSize
  | overlong
  | odd (suites : Wire)
  | methods (n : Nat) (body : Wire) (code : Nat)
  | block (n : Nat) (body tail : Wire)
  | ready (suites : Wire)

inductive HeaderDecision where
  | reject (code : Nat)
  | scan (n : Nat) (values : List Nat) (exts : Wire)

/-- A partition of all wire inputs, including every truncated header. -/
inductive Front (wire : Wire) : HeaderPath → HeaderDecision → Prop where
  | short (small : wire.length < 2) : Front wire .short (.reject 306)
  | version {v xs} (field : word wire = some (v,xs)) (bad : v ≠ 771) :
      Front wire .version (.reject 303)
  | random {xs} (field : word wire = some (771,xs)) (bad : xs.length ≤ 32) :
      Front wire (.random xs.length) (.reject 306)
  | session {xs n ys} (field : word wire = some (771,xs))
      (sid : byte (xs.drop 32) = some (n,ys)) (bad : n ≠ 0) :
      Front wire .session (.reject 10)
  | missingSize {xs ys} (field : word wire = some (771,xs))
      (sid : byte (xs.drop 32) = some (0,ys)) (bad : ys.length < 2) :
      Front wire .missingSize (.reject 306)
  | overlong {xs ys n body} (field : word wire = some (771,xs))
      (sid : byte (xs.drop 32) = some (0,ys)) (size : word ys = some (n,body))
      (bad : body.length < n) : Front wire .overlong (.reject 306)
  | odd {xs ys n body} (field : word wire = some (771,xs))
      (sid : byte (xs.drop 32) = some (0,ys)) (size : word ys = some (n,body))
      (fit : n ≤ body.length) (bad : pairs (body.take n) = none) :
      Front wire (.odd (body.take n)) (.reject 306)
  | methods {xs ys n body values code} (field : word wire = some (771,xs))
      (sid : byte (xs.drop 32) = some (0,ys)) (size : word ys = some (n,body))
      (fit : n ≤ body.length) (suites : pairs (body.take n) = some values)
      (bad : compression (body.drop n) = .error code) :
      Front wire (.methods n body code) (.reject code)
  | block {xs ys n body values tail} (field : word wire = some (771,xs))
      (sid : byte (xs.drop 32) = some (0,ys)) (size : word ys = some (n,body))
      (fit : n ≤ body.length) (suites : pairs (body.take n) = some values)
      (good : compression (body.drop n) = .ok tail)
      (bad : exactList word tail = none) :
      Front wire (.block n body tail) (.reject 306)
  | ready {n suites exts values} (head : Prefix wire n suites exts)
      (parsed : pairs suites = some values) :
      Front wire (.ready suites) (.scan n values exts)

variable {wire xs ys tail : Wire} {path : HeaderPath} {result : HeaderDecision}

theorem wordShort (h : word xs = none) : xs.length < 2 := by
  match xs with
  | [] | [_] => simp
  | _::_::_ => contradiction

theorem compressionFields (h : compression xs = .ok tail) :
    ∃ ys, byte xs = some (1,ys) ∧ byte ys = some (0,tail) := by
  cases len : byte xs with
  | none =>
    rw [noByte len] at h
    contradiction
  | some pair =>
    obtain ⟨n,zs⟩ := pair
    by_cases one : n = 1
    · subst n
      cases meth : byte zs with
      | none => rw [missingMethod len meth] at h; contradiction
      | some pair =>
        obtain ⟨v,rest⟩ := pair
        by_cases null : v = 0
        · subst v
          rw [goodCompression len meth] at h
          cases h
          exact ⟨zs,rfl,meth⟩
        · rw [invalidMethod len meth null] at h
          contradiction
    · rw [invalidCount len one] at h
      contradiction

theorem Front.cover (wire : Wire) : ∃ path result, Front wire path result := by
  cases field : word wire with
  | none => exact ⟨_,_,.short (wordShort field)⟩
  | some pair =>
    obtain ⟨v,xs⟩ := pair
    by_cases version : v = 771
    case neg => exact ⟨_,_,.version field version⟩
    subst v
    cases sid : byte (xs.drop 32) with
    | none =>
      have size := congrArg List.length (noByte sid)
      simp only [List.length_drop,List.length_nil] at size
      exact ⟨_,_,.random field (by omega)⟩
    | some pair =>
      obtain ⟨k,ys⟩ := pair
      by_cases zero : k = 0
      case neg => exact ⟨_,_,.session field sid zero⟩
      subst k
      cases size : word ys with
      | none => exact ⟨_,_,.missingSize field sid (wordShort size)⟩
      | some pair =>
        obtain ⟨n,body⟩ := pair
        by_cases fit : n ≤ body.length
        · cases suites : pairs (body.take n) with
          | none => exact ⟨_,_,.odd field sid size fit suites⟩
          | some values =>
            cases methods : compression (body.drop n) with
            | error code => exact ⟨_,_,.methods field sid size fit suites methods⟩
            | ok tail =>
              cases block : exactList word tail with
              | none => exact ⟨_,_,.block field sid size fit suites methods block⟩
              | some exts =>
                obtain ⟨_,count,method⟩ := compressionFields methods
                exact ⟨_,_,.ready (.read field sid size fit count method block) suites⟩
        · exact ⟨_,_,.overlong field sid size (Nat.lt_of_not_ge fit)⟩

end Quic.OnClientHello.Registered
