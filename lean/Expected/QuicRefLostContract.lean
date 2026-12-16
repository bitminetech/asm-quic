import Expected.QuicRefLostLinked
import Reference.QuicConnAt
import Expected.QuicRefStreamContract
import Expected.QuicStreamLostBaseline

namespace Quic.RefLost.Registered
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
def Buffers.code (p : Buffers) (pr : Profile) : Region := ⟨p.entry,(image pr).length⟩

def ownSize : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 72
  | .linuxRV => 112
  | _ => 96

/-- A nested call uses the frame immediately below the wrapper's locals.
    The x86 return slot is part of the child's stack allowance. -/
def totalSize (pr : Profile) := ownSize pr + StreamLoss.Registered.stackLimit pr
def Buffers.frameBase (p : Buffers) (pr : Profile) := p.sp - BitVec.ofNat 64 (ownSize pr)
def Buffers.frame (p : Buffers) (pr : Profile) : Region := ⟨p.frameBase pr,ownSize pr⟩
def Buffers.childSP (p : Buffers) (pr : Profile) :=
  p.frameBase pr - BitVec.ofNat 64 pr.stack
def Buffers.stackWrite (p : Buffers) (pr : Profile) : Region :=
  ⟨p.sp - BitVec.ofNat 64 (totalSize pr),totalSize pr⟩
def Buffers.stackRead (p : Buffers) (pr : Profile) : Region :=
  ⟨(p.stackWrite pr).base,totalSize pr + pr.stack⟩

def localStart : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 0
  | .linuxRV => 80
  | _ => 64

def Buffers.arg (p : Buffers) (pr : Profile) :=
  p.frameBase pr + BitVec.ofNat 64 (localStart pr)

def stateBytes (mem : Bytes) (p : Buffers) : Bytes := fun i => mem (p.state.toNat+i)
open Quic.RangesAdd (readWord)

def refOffset (mem : Bytes) (p : Buffers) := readWord mem p.request.toNat

def request (mem : Bytes) (p : Buffers) := requestAt mem p.request.toNat

/-- The frame and the connection have independent extents. No lookup
    success, active space or ordering between CRYPTO cursors is assumed. -/
structure Input (mem : Bytes) (p : Buffers) where
  layout : RefStream.Layout p.state (refOffset mem p)
    (readWord (stateBytes mem p) 928) (readWord (stateBytes mem p) 936)
  extent : layout.stateSize = p.extent
  /-- A live node's ST_SIZE records its independently established extent. -/
  sizeWord : readLE (stateBytes mem p) 0 8 = p.extent
  slot : Nat
  index : slot < layout.connectionCount
  conn : (request mem p).conn.toNat = ConnAt.slotOffset ConnAt.tableOffset slot
  space : (request mem p).space.toNat < 3
  valid : ∀ off q, action (stateBytes mem p) (request mem p) = .stream off q →
    RangesRemove.count (stateBytes mem p) (off+128) ≤ 4 ∧
    RangesAdd.wellFormed (RangesAdd.active (stateBytes mem p) (off+128))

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
  l.linkedEntry = b.entry ∧ l.linkedCall = b.caller.site ∧
    ∀ op ∈ b.setup ++ [(b.caller.site,b.caller.call ++ b.caller.next)],
      let pc := op.1 + l.slide
      let r : Region := ⟨pc,op.2.length⟩
      r.Valid ∧ p.ram.Disjoint r ∧ p.input.Disjoint r ∧ (p.stackRead pr).Disjoint r ∧
      readsImage read pc op.2

def untouched (pr : Profile) (p : Buffers) (v : Address) :=
  ¬ p.ram.Contains v ∧ ¬ (p.stackWrite pr).Contains v

def allowed (pr : Profile) (p : Buffers) (e : Event) :=
  inside (p.code pr) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside p.ram a n ∨ inside p.input a n ∨ inside (p.stackRead pr) a n
  | (.write, a, n) => inside p.ram a n ∨ inside (p.stackWrite pr) a n

end Quic.RefLost.Registered
