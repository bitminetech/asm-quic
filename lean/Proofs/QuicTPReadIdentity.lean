import Proofs.QuicTPReadGate
import Proofs.QuicTPReadOperands
import Expected.QuicTPReadPublic

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)
open Quic.Equal (address ByteMemory)

inductive Identity where
  | original | initial | retry
  deriving DecidableEq

set_option maxHeartbeats 500000

namespace Identity

def key : Identity → Nat
  | .original => 0
  | .initial => 15
  | .retry => 16

def offset : Identity → Nat
  | .original => 232
  | .initial => 264
  | .retry => 296

def allowed (j : Identity) (c : Context) : Bool :=
  match j with
  | .original => !c.server
  | .initial => true
  | .retry => !c.server && c.retried

def expected (j : Identity) (c : Context) : Wire :=
  match j with
  | .original => c.original
  | .initial => c.initial
  | .retry => c.retry

variable (j : Identity)

theorem known : j.key ≤ 16 := by cases j <;> decide
theorem other : j.key ≠ 2 := by cases j <;> decide
theorem aligned : j.offset % 8 = 0 := by cases j <;> decide
theorem fits : j.offset + 8 + CidPut.wireLimit ≤ extent := by cases j <;> decide

theorem acceptance (c : Context) (q : Pending) (v : Wire) (fresh : j.key ∉ q.seen) :
    accept c q j.key v =
      if j.allowed c && matchesID (j.expected c) v then
        some {q with seen := j.key :: q.seen} else none := by
  cases j <;> simp only [key,allowed,expected] at *
  all_goals
    cases role : c.server <;> cases flag : c.retried <;>
      simp [accept,guard,fresh,role,flag] <;> split <;> simp_all

theorem sameComparison {c d : Context} {v w : Wire} (h : PublicContext c d)
    (same : publicValue c j.key v = publicValue d j.key w) :
    j.allowed c = j.allowed d ∧ (j.expected c).length = (j.expected d).length ∧
    matchesID (j.expected c) v = matchesID (j.expected d) w := by
  cases j <;> exact ⟨by simp [allowed,h.server,h.retried],
    by first | exact h.original | exact h.initial | exact h.retry,congrArg Prod.fst same⟩

theorem stored {m : Bytes} (valid : Valid m) (ok : j.allowed (context m) = true) :
    (j.expected (context m)).length = readLE m j.offset 8 ∧
    readLE m j.offset 8 ≤ CidPut.wireLimit ∧
    j.expected (context m) = octets m (j.offset+8) (readLE m j.offset 8) := by
  have le : readLE m j.offset 8 ≤ CidPut.wireLimit := by
    cases j with
    | initial => exact valid.initial
    | original => exact valid.original (by simpa [allowed] using ok)
    | retry =>
      simp [allowed] at ok
      exact valid.retry ok.1 ok.2
  have eq : j.expected (context m) = cid m j.offset := by cases j <;> simp only [expected,context,offset]
  rw [eq,cid,Nat.min_eq_right le]
  exact ⟨by simp [octets],le,rfl⟩

end Identity

variable {p : Profile} {b : Buffers} {m t : Bytes} {cur : Address} {wire : Wire}
    {q : Pending} {slots : List (Nat × Address)} {j : Identity}

theorem LoopMemory.identityRecord (h : LoopMemory p b m t cur wire q slots)
    (g : Geometry p b) (valid : Valid (view m b.connection))
    (ok : j.allowed (context (view m b.connection)) = true)
    {mem : ByteMemory} (atByte : ∀ a, mem a = (t a.toNat).toBitVec) :
    let v := j.expected (context (view m b.connection))
    let base := address b.connection j.offset
    wordAt t base = BitVec.ofNat 64 v.length ∧ v.length ≤ CidPut.wireLimit ∧
      Stores mem (address base CidIs.payloadOffset) v := by
  obtain ⟨len,bound,eq⟩ := j.stored valid ok
  have fit := j.fits
  dsimp only
  refine ⟨(h.connectionWord g (d := j.offset) (by omega)).trans (by rw [len]),len ▸ bound,?_⟩
  rw [eq]
  intro i hi
  simp only [octets,List.length_map,List.length_range] at hi
  have within : j.offset + 8 + i < extent := by omega
  have room : b.connection.toNat + extent ≤ 2^64 := g.record
  have pos : address (address (address b.connection j.offset) CidIs.payloadOffset) i =
      address b.connection (j.offset+8+i) := by
    simp only [address,CidIs.payloadOffset,BitVec.ofNat_add,BitVec.add_assoc]
  have add : (address b.connection (j.offset+8+i)).toNat = b.connection.toNat + (j.offset+8+i) :=
    Quic.Copy.address_toNat _ _ (by omega)
  rw [pos,atByte,add]
  change (view t b.connection (j.offset+8+i)).toBitVec = _
  rw [h.record g _ within]
  simp [octets]

end Quic.TPRead.Registered
