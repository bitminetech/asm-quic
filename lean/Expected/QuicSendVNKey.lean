import Expected.QuicSendVNGeometry

namespace Quic.SendVN
open Quic.Baseline

def actionKey (l : Layout) (entry req out sp ret : Address) : Quic.Action.Registered.Public :=
  ⟨entry,l.actions,l.extent,req,out,sp,ret,l.count,actionSize l.d l.s⟩

end Quic.SendVN
