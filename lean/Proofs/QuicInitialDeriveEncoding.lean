import Proofs.QuicInitialDeriveProgress

namespace Quic.InitialDerive
open Quic.HkdfExtract (Addr within atByte plus Stack)
open Quic.ExpandLabel (Reader Span collect collect_eq collect_size collect_split pack)
open Crypto.HMACSHA256 (EncodedByteList)
variable {lo a b : Addr} {size n k : Nat} {p : Args} {m t : Reader}
  {mem : Arm64.Memory} {xs : List UInt8}

theorem saltBytes (bytes : collect m a 60 = literals) : collect m a 20 = salt := by
  have part : literals.take 20 = salt := by decide
  rw [show 60 = 20+40 by decide,collect_split] at bytes
  rw [← part,← bytes,List.take_left' (collect_size m a 20)]

structure Header (word : Addr → Addr) (a : Addr) (n : Nat) : Prop where
  cap : word a = 48
  offset : word (atByte a 8) = 24
  length : word (atByte a 16) = BitVec.ofNat 64 n

structure Staged (word : Addr → Addr) (read : Reader) (a : Addr) (xs : List UInt8) : Prop where
  header : Header word a xs.length
  bytes : collect read (atByte a 24) xs.length = xs

variable {word next : Addr → Addr}

theorem Header.keep (h : Header word a n) (eq : ∀ i < 3, next (atByte a (8*i)) = word (atByte a (8*i))) :
    Header next a n := by
  have zero := eq 0 (by decide)
  simp [atByte] at zero
  exact ⟨zero.trans h.cap,(eq 1 (by decide)).trans h.offset,(eq 2 (by decide)).trans h.length⟩

theorem Staged.keep (h : Staged word m a xs)
    (eq : ∀ i < 3, next (atByte a (8*i)) = word (atByte a (8*i)))
    (body : ∀ i < xs.length, t (atByte a (24+i)) = m (atByte a (24+i))) :
    Staged next t a xs :=
  ⟨h.header.keep eq,(collect_eq (fun i hi => by rw [plus];exact body i hi)).trans h.bytes⟩

theorem Staged.encoded (h : Staged mem.read64 mem.read8 a xs) :
    EncodedByteList mem a (block xs) :=
  pack (k:=48) h.header.cap h.header.offset h.header.length h.bytes

theorem Staged.fromCopy (h : Header word a n)
    (copy : ∀ i < n, t (atByte a (24+i)) = m (atByte b i))
    (src : collect m b n = xs) : Staged word t a xs := by
  have len : xs.length = n := by rw [← src,collect_size]
  constructor
  · rw [len];exact h
  · rw [len]
    refine (collect_eq ?_).trans src
    intro i hi
    rw [plus]
    exact copy i hi

theorem copiedID (h : Header word a n) (g : Buffers lo size p) (hn : n ≤ 20)
    (off : ∀ b, ¬within lo size b → t b = m b)
    (copy : ∀ i < n, t (atByte a (24+i)) = t (atByte (atByte p.cid 8) i)) :
    Staged word t a (input p n m) :=
  Staged.fromCopy h copy (collect_eq (fun _ hi => off _ ((g.id hn).away hi)))

theorem extracted (value : ∀ i : Fin 32, (initial xs)[i.val]? =
    some (UInt8.ofBitVec (m (atByte a i.val)))) : collect m a 32 = initial xs := by
  apply List.ext_getElem
  · rw [collect_size,initialSize]
  intro i hi hj
  have bound := hi
  rw [collect_size] at bound
  have eq := value ⟨i,bound⟩
  change (initial xs)[i]? = _ at eq
  rw [getElem?_pos (initial xs) i hj] at eq
  simpa only [collect,List.getElem_map,List.getElem_range] using (Option.some.inj eq).symm

#print axioms Staged.encoded
#print axioms extracted

end Quic.InitialDerive
