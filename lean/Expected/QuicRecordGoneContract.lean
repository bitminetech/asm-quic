import Expected.QuicRecordGoneArtifact
import Reference.QuicRecordGoneProgress
import Expected.QuicRefAckedContract
import Reference.QuicConnAt
import Expected.QuicRefStreamContract
import Expected.QuicStreamLostBaseline

namespace Quic.RecordGone.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)

structure Buffers where
  entry : Address
  state : Address
  request : Address
  sp : Address
  ret : Address
  extent : Nat
  deriving DecidableEq

def Buffers.ram (p : Buffers) : Region := ⟨p.state,p.extent⟩
def Buffers.input (p : Buffers) : Region := ⟨p.request,24⟩
def Buffers.code (p : Buffers) (pr : Profile) : Region := ⟨p.entry,(fetchImage pr).length⟩

def ownSize : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 120
  | .linuxRV => 144
  | _ => 128

/-- A nested call uses the frame immediately below the wrapper's locals.
    The x86 return slot is part of the child's stack allowance. -/
def totalSize (pr : Profile) := ownSize pr + (pr.stack + RefAcked.Registered.totalSize pr)
def Buffers.frameBase (p : Buffers) (pr : Profile) := p.sp - BitVec.ofNat 64 (ownSize pr)
def Buffers.frame (p : Buffers) (pr : Profile) : Region := ⟨p.frameBase pr,ownSize pr⟩
def Buffers.childSP (p : Buffers) (pr : Profile) :=
  p.frameBase pr - BitVec.ofNat 64 pr.stack
def Buffers.stackWrite (p : Buffers) (pr : Profile) : Region :=
  ⟨p.sp - BitVec.ofNat 64 (totalSize pr),totalSize pr⟩
def Buffers.stackRead (p : Buffers) (pr : Profile) : Region :=
  ⟨(p.stackWrite pr).base,totalSize pr + pr.stack⟩

def localStart : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 32
  | .linuxRV => 112
  | _ => 96

def Buffers.arg (p : Buffers) (pr : Profile) :=
  p.frameBase pr + BitVec.ofNat 64 (localStart pr)

def stateBytes (mem : Bytes) (p : Buffers) : Bytes := fun i => mem (p.state.toNat+i)
open Quic.RangesAdd (readWord)

def requestBytes (mem : Bytes) (p : Buffers) : Bytes := fun i => mem (p.request.toNat+i)

structure FrameData (p : Buffers) (m : Bytes) (f : FrameCall) where
  layout : RefStream.Layout p.state (BitVec.ofNat 64 f.reference)
    (readWord m 928) (readWord m 936)
  extent : layout.stateSize = p.extent
  heap : Heap m p.extent
  boundary : layout.heapOffset = heap.start
  slot : Nat
  index : slot < layout.connectionCount
  connection : f.connection = ConnAt.slotOffset ConnAt.tableOffset slot
  offsets : List Nat
  queue : f.acknowledged = true → ∀ q, RefAcked.action m f.reference = .stream q →
    StreamAdvance.Queue heap q.stream offsets
  valid : f.acknowledged = true → ∀ q, RefAcked.action m f.reference = .stream q →
    StreamAcked.Permitted m q
  losses : f.acknowledged = false → ∀ off q, RefLost.action m f.lost = .stream off q →
    RangesRemove.count m (off+128) ≤ 4 ∧ RangesAdd.wellFormed (RangesAdd.active m (off+128))

/-- The caller supplies the live node invariants for the frame list in
    reference order. These concern only portable data, independent of ISA
    registers, stack contents, linked code and successful execution. -/
structure Input (mem : Bytes) (p : Buffers) where
  valid : Entry (stateBytes mem p) (requestBytes mem p) p.extent
  frame : ∀ {i freed m f}, Progress p.extent (stateBytes mem p) (requestBytes mem p) i freed m →
    (frameCalls (stateBytes mem p) (request (requestBytes mem p)))[i]? = some f →
    FrameData p m f

structure Geometry (pr : Profile) (p : Buffers) : Prop where
  aligned : p.state.toNat % 8 = 0 ∧ p.request.toNat % 8 = 0
  space : totalSize pr ≤ p.sp.toNat
  stateValid : p.ram.Valid
  inputValid : p.input.Valid
  stackValid : (p.stackRead pr).Valid
  codeValid : (p.code pr).Valid
  argumentsApart : p.ram.Disjoint p.input
  stateApart : p.ram.Disjoint (p.stackRead pr)
  inputApart : p.input.Disjoint (p.stackRead pr)
  codeApart : ∀ r ∈ [p.ram,p.input,p.stackRead pr], r.Disjoint (p.code pr)
  returns : ¬ (p.code pr).Contains p.ret

def callerBinding {pr : Profile} (l : Load pr) (p : Buffers)
    (read : Address → BitVec 8) : Prop :=
  let b := linkMap pr
  l.linkedEntry = b.entry ∧ (∃ site ∈ b.incoming, l.linkedCall = site.2.site ∧
    ∀ op ∈ site.1 ++ [(site.2.site,site.2.call ++ site.2.next)],
      let pc := op.1 + l.slide
      let r : Region := ⟨pc,op.2.length⟩
      r.Valid ∧ p.ram.Disjoint r ∧ p.input.Disjoint r ∧ (p.stackRead pr).Disjoint r ∧
      readsImage read pc op.2)

def untouched (pr : Profile) (p : Buffers) (v : Address) :=
  ¬ p.ram.Contains v ∧ ¬ (p.stackWrite pr).Contains v

def allowed (pr : Profile) (p : Buffers) (e : Event) :=
  inside (p.code pr) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead pr) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite pr) a n

end Quic.RecordGone.Registered
