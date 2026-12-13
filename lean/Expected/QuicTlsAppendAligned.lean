import Expected.QuicTlsAppendBaseline

namespace Quic.TlsAppend

open Quic.Baseline
open Quic.Put24.Contract (Profile Load AllowsConcurrent)

def alignedEntry : Profile → Address
  | .linuxArm => 0x24ce40
  | .macosArm => 0x10000dcf0
  | .windowsArm => 0x140016fa0
  | .linuxX86 => 0x23cca0
  | .macosX86 => 0x10000e620
  | .windowsX86 => 0x140018af0
  | .linuxRV => 0x524b0

def prefixSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 4
  | _ => 8

def prefixSites (p : Profile) : List Nat :=
  if prefixSize p = 4 then [0] else [0, 4]

def wholeCode (p : Profile) (k : Public) : Region :=
  ⟨k.entry, prefixSize p + imageLength p⟩

def descriptor (k : Public) : Region := ⟨k.length, 16⟩

def window (k : Public) : Region := ⟨k.sourceBase.getD k.src, k.extent⟩

def alignedLoans (p : Profile) (k : Public) : List Region :=
  [window k, descriptor k, stackRegion p k, wholeCode p k]

structure AlignedGeometry (p : Profile) (k : Public) : Prop where
  base : ∃ b, k.sourceBase = some b
  aligned : (window k).base.toNat % 8 = 0
  descriptorAligned : k.length.toNat % 8 = 0
  cursor : k.src = atOffset (window k).base k.sourceOffset
  cursorNoWrap : (window k).base.toNat + k.sourceOffset < 2 ^ 64
  extentFits : k.sourceOffset + k.count ≤ k.extent
  validState : (stateRegion k).Valid
  validReads : ∀ r ∈ alignedLoans p k, r.Valid
  separate : ∀ r ∈ alignedLoans p k, (stateRegion k).Disjoint r
  resume : ¬ (wholeCode p k).Contains k.resume

structure AlignedBorrowed (p : Profile) (k : Public) (outside : List (Region × Bool)) : Prop where
  write : ∀ r ∈ outside, AllowsConcurrent (stateRegion k) r.1 true r.2
  read : ∀ r ∈ outside, ∀ a ∈ alignedLoans p k, AllowsConcurrent a r.1 false r.2

def AlignedSafe (p : Profile) (k : Public) (e : Access) : Prop :=
  0 < e.width ∧ Within (wholeCode p k) e.pc e.width ∧
    (∀ a w, e.read = some (a,w) →
      Within (countRegion k) a w ∨ Within (descriptor k) a w ∨
        Within (window k) a w ∨ Within (stackRegion p k) a w) ∧
    (∀ a w, e.write = some (a,w) → fits k.used k.count ∧ Within (stateRegion k) a w ∧
      (Within (countRegion k) a w ∨ Within (destination k) a w))

def suffixKey (p : Profile) (k : Public) : Public :=
  { k with
    entry := atOffset k.entry (prefixSize p), extent := k.extent - k.sourceOffset,
    sourceBase := none, sourceOffset := 0 }

def prefixTrace (p : Profile) (k : Public) : List Access :=
  (prefixSites p).map fun offset =>
    ⟨atOffset k.entry offset, 4,
      if offset = 0 then some (atOffset k.length 8, 8) else none, none⟩

def PrefixOrdinary (p : Profile) (base : Address) (e : Access) : Prop :=
  ∃ i ∈ prefixSites p, e.pc = atOffset base i ∧ e.width = 4

def alignedModel {p : Profile} (body : Model p) (headImage : List UInt8)
    (entry : Load p → body.State → Prop) (key : Load p → body.State → Public)
    (run : Load p → body.State → List Access → body.State → Prop) : Model p :=
  { body with
    image := headImage ++ body.image, entry := entry, key := key, run := run,
    ordinary := fun base e => PrefixOrdinary p base e ∨ body.ordinary (atOffset base (prefixSize p)) e,
    admitsBorrows := AlignedBorrowed p,
    permitsAccess := AlignedSafe p,
    stepsBound := fun n => (prefixSites p).length + workBound p n }

end Quic.TlsAppend
