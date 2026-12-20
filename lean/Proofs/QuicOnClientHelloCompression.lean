import Proofs.QuicOnClientHelloCiphers

namespace Quic.OnClientHello.Registered
open Quic.TPRead (Wire Context)

def compression (wire : Wire) : Except Nat Wire := do
  let (methods,zs) ← decode (byte wire)
  if methods ≠ 1 then throw illegal
  let (method,tail) ← decode (byte zs)
  if method ≠ 0 then throw illegal
  return tail

def parseExtensions (n : Nat) (suites : List Nat) (tail : Wire) : Except Nat Offers := do
  let exts ← decode (exactList OnEE.word tail)
  decode (scan (exts.length/4) (41+n) {cipher := suites.contains 0x1301} exts)

theorem parseAfterSuites {wire xs ys body : Wire} {n : Nat} {suites : List Nat}
    (field : OnEE.word wire = some (771,xs)) (sid : byte (xs.drop 32) = some (0,ys))
    (size : OnEE.word ys = some (n,body)) (fit : n ≤ body.length)
    (values : pairs (body.take n) = some suites) :
    parse wire = (compression (body.drop n)).bind (parseExtensions n suites) := by
  simp [parse,compression,decode,field,sid,size,Nat.not_lt.mpr fit,values,
    Bind.bind,Except.bind,parseExtensions]
  cases h : byte (body.drop n) with
  | none => rfl
  | some pair =>
    obtain ⟨m,zs⟩ := pair
    by_cases count : m = 1
    · subst m
      simp [Pure.pure,Except.pure]
      cases h' : byte zs with
      | none => rfl
      | some pair =>
        obtain ⟨v,tail⟩ := pair
        by_cases good : v = 0
        · subst v; rfl
        · simp [good]
    · simp [count]; rfl

theorem goodCompression {xs ys tail : Wire}
    (size : byte xs = some (1,ys)) (method : byte ys = some (0,tail)) :
    compression xs = .ok tail := by
  simp [compression,decode,size,method,Bind.bind,Except.bind]
  rfl

theorem missingMethod {xs ys : Wire} (len : byte xs = some (1,ys))
    (meth : byte ys = none) : compression xs = .error 306 := by
  simp [compression,decode,len,meth,Bind.bind,Except.bind]
  rfl

theorem invalidMethod {xs ys zs : Wire} {code : Nat} (len : byte xs = some (1,ys))
    (meth : byte ys = some (code,zs)) (bad : code ≠ 0) : compression xs = .error 303 := by
  simp [compression,decode,len,meth,bad,Bind.bind,Except.bind]
  rfl

theorem invalidCount {xs ys : Wire} {n : Nat} (len : byte xs = some (n,ys))
    (bad : n ≠ 1) : compression xs = .error 303 := by
  simp [compression,decode,len,bad,Bind.bind,Except.bind]
  rfl

theorem noByte {xs : Wire} (h : byte xs = none) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons => simp [byte,Rd8.reference] at h

theorem hasByte {xs ys : Wire} {n : Nat} (h : byte xs = some (n,ys)) : xs ≠ [] := by
  intro empty
  subst xs
  contradiction

end Quic.OnClientHello.Registered
