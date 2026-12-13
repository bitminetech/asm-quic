import Expected.QuicDerTakeBaseline

namespace Quic.DerTake

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

def prefixSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 4
  | _ => 8

def prefixSites : Profile → List Nat
  | .linuxX86 | .windowsX86 | .macosX86 => [0]
  | _ => [0, 4]

def wholeCode (p : Profile) (k : Public) : Region :=
  region k.entry (prefixSize p + imageExtent p)

def descriptor (k : Public) : Region :=
  region k.countPointer 16

def suffixKey (p : Profile) (k : Public) : Public :=
  { k with entry := address k.entry (prefixSize p) }

def alignedHead (p : Profile) (k : Public) : List Access :=
  (prefixSites p).map fun i =>
    if i = 0 then readAt k.entry i (address k.countPointer 8) 8 else event k.entry i

/-- The caller supplies a readable window independently of the wire lengths.
The first eight descriptor bytes give the DER cursor's bounded byte count.
The next eight locate that cursor inside the aligned borrowed window. -/
structure AlignedGeometry (p : Profile) (k : Public) (base offset : Address)
    (accessible : Nat) : Prop where
  baseAligned : base.toNat % 8 = 0
  descriptorAligned : k.countPointer.toNat % 8 = 0
  cursor : k.span = base + offset
  cursorNoWrap : base.toNat + offset.toNat < 2^64
  extentFits : offset.toNat + k.bytes.length ≤ accessible
  windowValid : (region base accessible).Valid
  descriptorValid : (descriptor k).Valid
  codeValid : (wholeCode p k).Valid
  outputSeparated : (region k.output 24).Disjoint (region base accessible)
  descriptorSeparated : (region k.output 24).Disjoint (descriptor k)
  codeSeparated : (region k.output 24).Disjoint (wholeCode p k)
  resumeOutside : ¬ (wholeCode p k).Contains k.returnPC

def AlignedSafe (p : Profile) (k : Public) (e : Access) : Prop :=
  (wholeCode p k).Contains e.pc ∧
    (match e.read with
     | none => True
     | some (a, w) => Inside (region k.tagPointer 8) a w ∨ Inside (descriptor k) a w ∨ Inside (region k.span k.bytes.length) a w ∨
       Inside (region k.stack p.stack) a w) ∧ AllowsWrite k e.write

def withPrefix {p : Profile} (body : Model p) (image : List UInt8)
    (entry : Load p → body.State → Prop) (key : Load p → body.State → Public)
    (run : Load p → body.State → List Access → body.State → Prop)
    (abi : Load p → body.State → body.State → Prop) : Model p :=
  { body with
    image := image ++ body.image
    entry := entry
    key := key
    run := run
    abi := abi
    trace := fun k => alignedHead p k ++ body.trace (suffixKey p k)
    ordinary := fun base => (prefixSites p).map (address base) ++
      body.ordinary (address base (prefixSize p))
    safe := AlignedSafe p
    bound := fun n => (prefixSites p).length + body.bound n }

end Quic.DerTake
