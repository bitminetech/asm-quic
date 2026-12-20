import Reference.QuicOnClientHello
import Expected.QuicOnEEPublic

namespace Quic.OnClientHello
open TPRead (Wire Context PublicWire)
open OnEE (word extension Stored)

/-- A well-formed ClientHello prefix. The random field is skipped. -/
inductive Prefix : Wire → Nat → Wire → Wire → Prop where
  | read {wire xs ys n body zs tail exts}
      (legacy : word wire = some (0x0303,xs))
      (sid : byte (xs.drop 32) = some (0,ys))
      (size : word ys = some (n,body)) (enough : n ≤ body.length)
      (methods : byte (body.drop n) = some (1,zs))
      (method : byte zs = some (0,tail))
      (block : exactList word tail = some exts) :
      Prefix wire n (body.take n) exts

/-- Public keys are opaque to the selection loop. Only the group, the
    length and the shape of any incomplete entry affect the path. -/
inductive PublicShares : Wire → Wire → Prop where
  | stop {x y} (size : x.length = y.length) (header : x.take 4 = y.take 4)
      (l : extension x = none) (r : extension y = none) : PublicShares x y
  | next {x y tag u v a b} (l : extension x = some (tag,u,a)) (r : extension y = some (tag,v,b))
      (size : u.length = v.length) (tail : PublicShares a b) : PublicShares x y

inductive PublicValue (c d : Context) (tag : Nat) (x y : Wire) : Prop where
  | common (other : tag ≠ 57) (same : x = y)
  | params (id : tag = 57) (related : PublicWire c d x y)
  | keys {a b} (id : tag = 51) (l : exactList word x = some a) (r : exactList word y = some b)
      (entries : PublicShares a b)
  | ignored (skip : tag ∉ [43,10,51,13,16,57])

inductive PublicBlock (c d : Context) : Wire → Wire → Prop where
  | stop {x y} (size : x.length = y.length) (header : x.take 4 = y.take 4)
      (l : extension x = none) (r : extension y = none) : PublicBlock c d x y
  | next {x y tag u v a b} (l : extension x = some (tag,u,a)) (r : extension y = some (tag,v,b))
      (size : u.length = v.length) (same : PublicValue c d tag u v)
      (tail : PublicBlock c d a b) : PublicBlock c d x y

inductive PublicMessage (c d : Context) (x y : Wire) : Prop where
  | same (ctx : c = d) (bytes : x = y)
  | body {n suites a b} (l : Prefix x n suites a) (r : Prefix y n suites b)
      (block : PublicBlock c d a b)

inductive PublicOffers (c d : Context) : Offers → Offers → Prop where
  | agree (p : Offers) {params} (stored : Stored c d p.params params) :
      PublicOffers c d p {p with params}

inductive Together {α : Type} (rel : α → α → Prop) : Option α → Option α → Prop where
  | none : Together rel none none
  | both {x y} (same : rel x y) : Together rel (some x) (some y)

end Quic.OnClientHello
