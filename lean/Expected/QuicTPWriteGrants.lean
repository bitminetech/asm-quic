import Expected.QuicTPIntBaseline
import Expected.QuicTPWriteRegions

namespace Quic.TPWrite.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.TPInt.Linked (sites)
open Quic.TPInt.Registered (Lease)

def target : Profile → TPInt.Linked.Profile
  | .linuxArm => .linuxArm
  | .linuxX86 => .linuxX86
  | .linuxRV => .linuxRV
  | .windowsArm => .windowsArm
  | .windowsX86 => .windowsX86
  | .macosArm => .macosArm
  | .macosX86 => .macosX86

def edgeAt (p : Profile) (i : Fin 6) :=
  (sites (target p)).incoming[i.val]'(by
    have n : (sites (target p)).incoming.length = 6 := by cases p <;> rfl
    rw [n]
    exact i.isLt)

def Relocation {p : Profile} (l : Load p) : Prop :=
  let m := sites (target p)
  ∀ a ∈ [m.entry,m.widthEntry,m.writerEntry] ++
    (m.incoming ++ m.nested).flatMap (fun e => [e.site,e.resume]),
    ((a + l.slide).toNat : Int) = a.toNat + l.slide.toInt

def loan (p : Profile) (b : Buffers) (exec : Address → Prop) : Lease where
  readable := (b.scratch p).Contains
  exclusive := (b.scratch p).Contains
  ordinary := (b.scratch p).Contains
  executable := exec

def offset (p : Profile) : Nat :=
  match p with
  | .linuxArm | .macosArm | .windowsArm => 0
  | .linuxRV => 112
  | _ => 32

end Quic.TPWrite.Registered
