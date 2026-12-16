import Expected.QuicHandshakeCompleteImages

namespace Quic.HandshakeComplete.Registered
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
def Buffers.input (p : Buffers) : Region := ⟨p.request,8⟩
def Buffers.code (p : Buffers) (pr : Profile) : Region := ⟨p.entry,(fetchImage pr).length⟩

def ownSize : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 56
  | .linuxRV => 128
  | _ => 112

/-- A nested call uses the frame immediately below the wrapper's locals.
    The x86 return slot is part of the child's stack allowance. -/
def totalSize (pr : Profile) := ownSize pr + 256
def Buffers.frameBase (p : Buffers) (pr : Profile) := p.sp - BitVec.ofNat 64 (ownSize pr)
def Buffers.frame (p : Buffers) (pr : Profile) : Region := ⟨p.frameBase pr,ownSize pr⟩
def Buffers.childSP (p : Buffers) (pr : Profile) :=
  p.frameBase pr - BitVec.ofNat 64 pr.stack
def Buffers.stackWrite (p : Buffers) (pr : Profile) : Region :=
  ⟨p.sp - BitVec.ofNat 64 (totalSize pr),totalSize pr⟩
def Buffers.stackRead (p : Buffers) (pr : Profile) : Region :=
  ⟨(p.stackWrite pr).base,totalSize pr + pr.stack⟩

/-- Start of the temporary argument or output in the current frame. -/
def localStart : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 0
  | .linuxRV => 112
  | _ => 96

def Buffers.arg (p : Buffers) (pr : Profile) :=
  p.frameBase pr + BitVec.ofNat 64 (localStart pr)

def stateBytes (mem : Bytes) (p : Buffers) : Bytes := fun i => mem (p.state.toNat+i)

def requestBytes (mem : Bytes) (p : Buffers) : Bytes := fun i => mem (p.request.toNat+i)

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

end Quic.HandshakeComplete.Registered
