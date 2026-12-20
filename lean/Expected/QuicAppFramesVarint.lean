import Expected.QuicAppFramesGateCall

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def tag : Control → UInt8
  | .done => 30
  | .response => 27
  | .retire => 25
  | .data => 16
  | .streams => 18

inductive Field where
  | retire | data | streams
  deriving DecidableEq

namespace Field

def site (j : Field) (p : Profile) : Site p :=
  ⟨match j with
    | .retire => 6
    | .data => 10
    | .streams => 14, by cases j <;> cases p <;> decide⟩

def source : Field → Nat
  | .retire => 224
  | .data => 2128
  | .streams => 2168

def number (j : Field) (q : Request) : UInt64 :=
  match j with
  | .retire => q.sequence
  | .data => q.rxMax
  | .streams => q.peerMax

def input (p : Profile) (b : Buffers) := localPtr p b 0
def cap (p : Profile) (b : Buffers) := localPtr p b 8
def out (p : Profile) (b : Buffers) := localPtr p b 16
def area (p : Profile) (b : Buffers) : Region := ⟨out p b,16⟩

end Field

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

end Quic.AppFrames.Registered
