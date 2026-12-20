import Expected.QuicStreamFrameGateCall

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

inductive Field where
  | streamID
  | streamOffset
  deriving DecidableEq

namespace Field

def site (j : Field) (p : Profile) : Site p :=
  ⟨match j with | .streamID => 1 | .streamOffset => 2, by cases j <;> cases p <;> decide⟩

def input (j : Field) (b : Buffers) : Address :=
  match j with
  | .streamID => b.stream + 32
  | .streamOffset => b.request

def number (j : Field) (q : Request) : UInt64 :=
  match j with
  | .streamID => q.id
  | .streamOffset => q.offset

def index : Field → Nat
  | .streamID => 8
  | .streamOffset => 24

def out (j : Field) (p : Profile) (b : Buffers) := localPtr p b j.index

def area (j : Field) (p : Profile) (b : Buffers) : Region := ⟨j.out p b,16⟩

def cap (p : Profile) (b : Buffers) := localPtr p b 0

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

end Quic.StreamFrame.Registered
