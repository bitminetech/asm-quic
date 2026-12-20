import Expected.QuicOnClientHelloARM64OctetWordImage
import Expected.QuicOnClientHelloAddressing
import Expected.QuicOnClientHelloARM64Reader

namespace Quic.OnClientHello.ARM64
open Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load)
variable {os : OS}

structure Admitted (l : Load os.profile) (a : Invocation os) (r : ReaderPlan os.profile) : Prop where
  loaded : Loaded l a
  room : a.b.lengthRoom
  octet : Octet.DecoderImage a
  signature : SignatureImage a
  decoder : DecoderImage a
  protocol : ProtocolImage a
  reader : ReaderImage a r

end Quic.OnClientHello.ARM64
