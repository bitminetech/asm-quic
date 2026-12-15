import Expected.QuicStreamAdvanceLinked

namespace Quic.StreamAdvance.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile LoadPreserved ExternalAction)
open Quic.HeapFree.Registered (Event inside)

structure Buffers where
  entry : Address
  heapEntry : Address
  state : Address
  offset : Address
  sp : Address
  ret : Address
  extent : Nat
  deriving DecidableEq

def Buffers.stateRegion (p : Buffers) : Region := ⟨p.state, p.extent⟩
def Buffers.offsetRegion (p : Buffers) : Region := ⟨p.offset, 8⟩

/-- Includes the nested return slot on x86-64. The entry return slot, when
    present, remains readable and protected. -/
def stackWritable (_ : Profile) : Nat := 48

def Buffers.stackBase (p : Buffers) (profile : Profile) : Address :=
  p.sp - BitVec.ofNat 64 (stackWritable profile)

def Buffers.stackWrite (p : Buffers) (profile : Profile) : Region :=
  ⟨p.stackBase profile, stackWritable profile⟩

def Buffers.stackRead (p : Buffers) (profile : Profile) : Region :=
  ⟨p.stackBase profile, stackWritable profile + profile.stack⟩

def heapText : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 208
  | .linuxRV => 196
  | _ => 240

def Buffers.code (p : Buffers) (profile : Profile) : Region :=
  ⟨p.entry, (fetchImage profile).length⟩

def Buffers.callee (p : Buffers) (profile : Profile) : Region :=
  ⟨p.heapEntry, heapText profile⟩

def removeText : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 73
  | .linuxRV => 68
  | _ => 84

def Buffers.rangesPC (p : Buffers) (profile : Profile) : Address :=
  p.entry + ((linkMap profile).rangesEntry - (linkMap profile).entry)

def Buffers.removal (p : Buffers) (profile : Profile) : Region :=
  ⟨p.rangesPC profile, removeText profile⟩

structure Geometry (profile : Profile) (p : Buffers) : Prop where
  aligned : p.state.toNat % 8 = 0 ∧ p.offset.toNat % 8 = 0
  stackNonWrapping : stackWritable profile ≤ p.sp.toNat
  stateValid : p.stateRegion.Valid
  offsetValid : p.offsetRegion.Valid
  stackValid : (p.stackRead profile).Valid
  codeValid : (p.code profile).Valid
  heapCodeValid : (p.callee profile).Valid
  removeValid : (p.removal profile).Valid
  separateRemove : ∀ r ∈ [p.stateRegion, p.offsetRegion, p.stackRead profile, p.code profile,
    p.callee profile], r.Disjoint (p.removal profile)
  removeReturn : ¬ (p.removal profile).Contains p.ret
  argumentsApart : p.stateRegion.Disjoint p.offsetRegion
  stateApart : ∀ r ∈ [p.stackRead profile, p.code profile, p.callee profile], p.stateRegion.Disjoint r
  offsetApart : ∀ r ∈ [p.stackRead profile, p.code profile, p.callee profile], p.offsetRegion.Disjoint r
  stackApart : ∀ r ∈ [p.code profile, p.callee profile], (p.stackRead profile).Disjoint r
  codeApart : (p.code profile).Disjoint (p.callee profile)
  returnSeparate : ∀ r ∈ [p.stateRegion, p.stackRead profile, p.code profile, p.callee profile],
    ¬ r.Contains p.ret

def stateBytes (mem : Bytes) (p : Buffers) : Bytes := fun a => mem (p.state.toNat + a)

def offsetWord (mem : Bytes) (p : Buffers) : Nat := readLE mem p.offset.toNat 8

def callerBinding {profile : Profile} (l : Load profile) (p : Buffers)
    (read : Address → BitVec 8) : Prop :=
  l.linkedEntry = (linkMap profile).entry ∧
  ∃ pair ∈ (linkMap profile).incoming,
    let edge := pair.2
    let r : Region := ⟨l.actualCall, (edge.call ++ edge.next).length⟩
    l.linkedCall = edge.site ∧ r.Valid ∧
    p.stateRegion.Disjoint r ∧ (p.stackRead profile).Disjoint r ∧
    readsImage read l.actualCall (edge.call ++ edge.next)

structure Input (mem : Bytes) (p : Buffers) where
  heap : Heap (stateBytes mem p) p.extent
  offsets : List Nat
  queue : Queue heap (offsetWord mem p) offsets
  ackCount : RangesRemove.count (stateBytes mem p) (ranges (offsetWord mem p)) ≤ 6

/-- Addresses, public ACK and chunk boundaries, the FIN acknowledgment
    and allocator topology determine control flow and accessed addresses.
    Payloads, key material and other stream flags remain private. -/
structure Public where
  buffers : Buffers
  stream : Nat
  offsets : List Nat
  sizes : List Nat
  base : Nat
  written : Nat
  ack : BitVec 64
  intervals : List RangesAdd.Interval
  fin : Bool
  heapStart : Nat
  heapTop : Nat
  topology : Block → Prop
  lists : Nat → List Nat

def publicKey {mem : Bytes} {p : Buffers} (a : Input mem p) : Public :=
  let m := stateBytes mem p
  let s := offsetWord mem p
  ⟨p, s, a.offsets, a.offsets.map (chunkSize m), readLE m (baseField s) 8,
    readLE m (writtenField s) 8, frontier s m, pending s m, finSeen s m,
    a.heap.start, a.heap.top, (· ∈ a.heap.blocks), a.heap.freeList⟩

def untouched (profile : Profile) (p : Buffers) (v : Address) : Prop :=
  ¬ p.stateRegion.Contains v ∧ ¬ (p.stackWrite profile).Contains v

def eventAllowed (profile : Profile) (p : Buffers) (e : Event) : Prop :=
  (inside (p.code profile) e.pc e.width ∨ inside (p.callee profile) e.pc e.width ∨
    inside (p.removal profile) e.pc e.width) ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) =>
    inside p.stateRegion a n ∨ inside p.offsetRegion a n ∨ inside (p.stackRead profile) a n
  | (.write, a, n) => inside p.stateRegion a n ∨ inside (p.stackWrite profile) a n

end Quic.StreamAdvance.Registered
