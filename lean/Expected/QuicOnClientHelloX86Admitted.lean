import Expected.QuicOnClientHelloX86OctetWordImage
import Expected.QuicOnClientHelloAddressing
import Expected.QuicOnClientHelloX86Reader

namespace Quic.OnClientHello.X86_64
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

end Quic.OnClientHello.X86_64
