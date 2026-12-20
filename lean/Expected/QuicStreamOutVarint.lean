import Expected.QuicStreamOutGateCall

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def tag : Control → UInt8
  | .reset => 4
  | .stop => 5
  | .credit => 17

inductive Field where
  | resetID | resetCode | resetFinal
  | stopID | stopCode
  | creditID | creditValue
  deriving DecidableEq

namespace Field

def site (j : Field) (p : Profile) : Site p :=
  ⟨match j with
    | .resetID => 2
    | .resetCode => 3
    | .resetFinal => 4
    | .stopID => 8
    | .stopCode => 9
    | .creditID => 13
    | .creditValue => 14, by cases j <;> cases p <;> decide⟩

def source : Field → Nat
  | .resetID | .stopID | .creditID => 32
  | .resetCode | .stopCode => 64
  | .resetFinal => 104
  | .creditValue => 336

def number (j : Field) (q : Source) : UInt64 :=
  match j with
  | .resetID | .stopID | .creditID => q.id
  | .resetCode | .stopCode => q.appCode
  | .resetFinal => q.sent
  | .creditValue => q.rxMax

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

end Quic.StreamOut.Registered
