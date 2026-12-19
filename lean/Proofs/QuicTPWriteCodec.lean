import Proofs.QuicTPIntBaseline
import Proofs.QuicTPWriteBounds

namespace Quic.TPWrite.Registered
open EthLib.Networking.Quic
open Quic.TPInt.Registered (Model Witness wireSpec wireEncode)

theorem encoded {p} {m : Model p} {a : m.Call} {t : m.State} {o : m.Trace}
    (w : Witness m a t o) (id value : Varint)
    (key : (m.cfg a).id.toNat = id.val) (val : (m.cfg a).value.toNat = value.val)
    (size : (m.cfg a).cap.toNat = 17) :
    m.status t = some 0 ∧ m.published a t (TPInt.encode id value) := by
  have result := w.result
  have fit := (wireSpec (m.cfg a)).1.2
  unfold TPInt.Registered.Matches at result
  dsimp only at result
  rw [if_neg (by omega)] at result
  rw [← wireEncode] at result
  have keyEq : (⟨(m.cfg a).id.toNat,(m.cfg a).idValid⟩ : Varint) = id := Fin.ext key
  have valEq : (⟨(m.cfg a).value.toNat,(m.cfg a).valueValid⟩ : Varint) = value := Fin.ext val
  rw [keyEq,valEq] at result
  exact result

end Quic.TPWrite.Registered
