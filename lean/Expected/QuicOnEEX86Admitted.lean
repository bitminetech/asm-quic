import Expected.QuicOnEEX86Reader

namespace Quic.OnEE.X86_64
open Quic.OnEE.Registered
open Quic.Put24.Contract (Load)
variable {os : OS}

structure Admitted (l : Load os.profile) (a : Invocation os) (r : ReaderPlan os.profile) : Prop where
  loaded : Loaded l a
  decoder : DecoderImage a
  protocol : ProtocolImage a
  reader : ReaderImage a r

end Quic.OnEE.X86_64
