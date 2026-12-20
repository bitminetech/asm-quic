import Expected.QuicFramesOutExecution

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def bodyStart : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 32
  | .linuxRV => 144
  | _ => 64

def localPtr (p : Profile) (b : Buffers) (d : Nat) :=
  b.fp p + BitVec.ofNat 64 (bodyStart p + d)

inductive VarField where
  | error | offset
  deriving DecidableEq

namespace VarField

def site (j : VarField) (p : Profile) : Site p :=
  ⟨match j with
    | .error => 2
    | .offset => 6, by cases j <;> cases p <;> decide⟩

def number (j : VarField) (b : Buffers) : UInt64 :=
  match j with
  | .error => b.error
  | .offset => if b.cryptoSent.toNat ≤ b.cryptoSize then b.cryptoSent else 0

theorem numberOffset {p : Profile} {b : Buffers} (g : Geometry p b) :
    number .offset b = b.cryptoSent := if_pos g.crypto

def input (p : Profile) (b : Buffers) := localPtr p b 0
def cap (p : Profile) (b : Buffers) := localPtr p b 8
def out (p : Profile) (b : Buffers) := localPtr p b 16
def area (p : Profile) (b : Buffers) : Region := ⟨out p b,16⟩

end VarField

def withVarint {S α : Type} (rest : Children S)
    (run : S → S → Prop) (granted : S → S → α → Prop) : Children S where
  Log := Sum α rest.Log
  run k s t := match k with
    | .varint => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .varint,.inl es => granted s t es
    | .varint,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def varintCharge {α β : Type} (charge : β → Nat) : Sum α β → Nat :=
  Sum.elim (fun _ => 62) charge

end Quic.FramesOut.Registered
