import Expected.QuicOnClientHelloRISCV64OctetWordImage
import Expected.QuicOnClientHelloAddressing
import Expected.QuicOnClientHelloRISCV64WordImage
import Expected.QuicOnClientHelloRISCV64Reader

namespace Quic.OnClientHello.RISCV64
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)


structure Admitted (l : Load .linuxRV) (a : Invocation) (r : ReaderPlan .linuxRV) : Prop where
  loaded : Loaded l a
  room : a.b.lengthRoom
  octet : Octet.DecoderImage a
  signature : SignatureImage a
  decoder : DecoderImage a
  protocol : ProtocolImage a
  reader : ReaderImage a r

end Quic.OnClientHello.RISCV64
