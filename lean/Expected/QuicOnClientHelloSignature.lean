import Expected.QuicOnClientHelloExecution

namespace Quic.OnClientHello.Registered

def signatureSite (p : Put24.Contract.Profile) : Site p := ⟨16, by cases p <;> decide⟩
def withSignature {S : Type} (rest : Children S) (run : S → S → Prop)
    (witness : S → S → List SigalgsOk.Access → Prop) : Children S where
  Log := Sum (List SigalgsOk.Access) rest.Log
  run k s t := match k with
    | .signature => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .signature,.inl es => witness s t es
    | .signature,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnClientHello.Registered
