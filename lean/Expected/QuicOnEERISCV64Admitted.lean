import Expected.QuicOnEERISCV64WordImage
import Expected.QuicOnEERISCV64Reader

namespace Quic.OnEE.RISCV64
open Quic.OnEE.Registered
open Quic.Put24.Contract (Load)


structure Admitted (l : Load .linuxRV) (a : Invocation) (r : ReaderPlan .linuxRV) : Prop where
  loaded : Loaded l a
  decoder : DecoderImage a
  protocol : ProtocolImage a
  reader : ReaderImage a r

end Quic.OnEE.RISCV64
