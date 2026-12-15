import Expected.QuicStreamDropWindow
import Expected.QuicStreamResetLocalLinked
import Expected.QuicStreamDropModel

namespace Quic.StreamResetLocal.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)

namespace D
export Quic.StreamDrop.Registered (Buffers Geometry Links Room receiveBuffers Setup callerBinding
  releaseLoad Resolved Dispatch Window stateBytes offsetWord Input publicKey Public inScope untouched)
end D

structure Buffers where
  entry : Address
  dropEntry : Address
  heapEntry : Address
  state : Address
  offset : Address
  error : Address
  sp : Address
  ret : Address
  extent : Nat
  deriving DecidableEq

def Buffers.stateRegion (p : Buffers) : Region := ⟨p.state,p.extent⟩
def Buffers.offsetRegion (p : Buffers) : Region := ⟨p.offset,8⟩
def Buffers.errorRegion (p : Buffers) : Region := ⟨p.error,8⟩
def Buffers.frame (p : Buffers) : Address := p.sp - 16
def Buffers.stackWrite (p : Buffers) : Region := ⟨p.frame,16⟩
def Buffers.stackRead (p : Buffers) (profile : Profile) : Region := ⟨p.frame,16 + profile.stack⟩
def Buffers.code (p : Buffers) (profile : Profile) : Region := ⟨p.entry,(image profile).length⟩

def resume : Profile → Address
  | .linuxArm | .windowsArm | .macosArm => 72
  | .linuxRV => 64
  | _ => 62

def distance : Profile → Address
  | .linuxArm | .windowsArm | .macosArm => 112
  | .linuxRV => 128
  | _ => 96

def Buffers.drop (p : Buffers) (profile : Profile) : D.Buffers :=
  ⟨p.dropEntry,p.heapEntry,p.state,p.offset,p.frame,p.entry + resume profile,p.extent⟩

def Buffers.receiver (p : Buffers) (profile : Profile) :=
  D.receiveBuffers profile (p.drop profile)

def allowed (p : Buffers) (v : Address) := p.stateRegion.Contains v ∨ p.stackWrite.Contains v

def untouched (profile : Profile) (p : Buffers) (v : Address) :=
  ¬ p.stackWrite.Contains v ∧ D.untouched profile (p.drop profile) v

def images (profile : Profile) (p : Buffers) :=
  [(p.drop profile).code profile,(p.receiver profile).code profile,(p.drop profile).callee profile]

structure Geometry (profile : Profile) (p : Buffers) : Prop where
  child : D.Geometry profile (p.drop profile)
  room : D.Room profile (p.drop profile)
  nonWrapping : 16 ≤ p.sp.toNat
  stackValid : (p.stackRead profile).Valid
  codeValid : (p.code profile).Valid
  errorValid : p.errorRegion.Valid
  errorAligned : p.error.toNat % 8 = 0
  stateApart : ∀ r ∈ [p.errorRegion,p.stackRead profile,p.code profile], p.stateRegion.Disjoint r
  offsetApart : ∀ r ∈ [p.stackRead profile,p.code profile], p.offsetRegion.Disjoint r
  errorApart : ∀ r ∈ [p.stackRead profile,(p.drop profile).stackRead profile,
    (p.receiver profile).stackRead profile,p.code profile] ++ images profile p, p.errorRegion.Disjoint r
  outerStack : ∀ r ∈ [(p.drop profile).stackWrite profile,(p.receiver profile).stackWrite profile,
    p.code profile] ++ images profile p, (p.stackRead profile).Disjoint r
  outerCode : ∀ r ∈ [(p.drop profile).stackRead profile,(p.receiver profile).stackRead profile] ++
    images profile p, (p.code profile).Disjoint r
  ret : ∀ r ∈ [p.code profile,p.stateRegion,p.stackRead profile,
    (p.drop profile).stackRead profile,(p.receiver profile).stackRead profile] ++ images profile p,
    ¬ r.Contains p.ret

def callerBinding {profile : Profile} (l : Load profile) (p : Buffers)
    (read : Address → BitVec 8) : Prop :=
  l.linkedEntry = (linkMap profile).entry ∧
  ∃ pair ∈ (linkMap profile).incoming, l.linkedCall = pair.2.site ∧
    ∀ op ∈ pair.1 ++ [(pair.2.site,pair.2.call ++ pair.2.next)],
      let pc := op.1 + l.slide
      let r : Region := ⟨pc,op.2.length⟩
      r.Valid ∧ p.stateRegion.Disjoint r ∧ (p.stackRead profile).Disjoint r ∧
      ((p.drop profile).stackRead profile).Disjoint r ∧
      ((p.receiver profile).stackRead profile).Disjoint r ∧ readsImage read pc op.2

structure Links {profile : Profile} (l child heap : Load profile) (p : Buffers) : Prop where
  same : child.slide = l.slide
  dest : child.linkedEntry = (linkMap profile).dropEntry
  branch : child.linkedCall = (linkMap profile).cleanup.site
  linked : D.releaseLoad child heap
  parent : p.entry = l.actualEntry
  drop : p.dropEntry = child.actualEntry
  release : p.heapEntry = heap.actualEntry

def arena (mem : Bytes) (p : Buffers) : Bytes := fun i => mem (p.state.toNat + i)
def streamOf (mem : Bytes) (p : Buffers) := readLE mem p.offset.toNat 8
def errorOf (mem : Bytes) (p : Buffers) := readLE mem p.error.toNat 8

structure Input (mem : Bytes) (p : Buffers) where
  heap : Heap (arena mem p) p.extent
  tx : List Nat
  rx : List Nat
  slot : StreamDrop.StreamSlot heap (streamOf mem p)
  send : StreamDrop.Chain heap (streamOf mem p) tx
  pending : StreamDropRx.Chain heap (streamOf mem p) rx
  exclusive : (tx ++ rx).Nodup

def eventAllowed (profile : Profile) (p : Buffers) (e : Event) : Prop :=
  inside (p.code profile) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) =>
    inside p.stateRegion a n ∨ inside p.offsetRegion a n ∨ inside p.errorRegion a n ∨
    inside (p.stackRead profile) a n
  | (.write, a, n) => inside p.stateRegion a n ∨ inside p.stackWrite a n

end Quic.StreamResetLocal.Registered
