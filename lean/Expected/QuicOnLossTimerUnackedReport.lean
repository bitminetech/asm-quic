import Expected.QuicOnLossTimerSentRing

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address Equal)
open Quic.Put24.Contract (Profile Load)
open Quic.CryptoUnacked (Model Public Access Committed Borrowed Allowed workBound requirements)

structure UnackedReport {pr : Profile} (m : Model pr) (l : Load pr)
    (key : Public) (s : m.State) (es : List Access) (t : m.State) : Prop where
  entry : m.entry l s
  view : m.key l s = key
  run : m.run l s es t
  bound : es.length ≤ workBound key.layout.count
  borrows : Borrowed pr m.codeSize m.callerSize key (m.outside s)
  accesses : ∀ e ∈ es, Allowed pr m.codeSize key e
  output : Committed m key s t
  abi : m.abi l s t
  effects : m.effects s t

end Quic.OnLossTimer.Registered
