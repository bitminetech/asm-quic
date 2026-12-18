import EthLib.Networking.Libp2p.TlsExtensions
import Reference.QuicExtUnderstood

namespace Quic.CertExts

open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls

/-- Byte offsets relative to the first octet of the explicit wrapper's
content. An empty OCTET STRING has equal start and stop offsets. -/
structure Result where
  found : Bool
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def reject : Result := ⟨false,0,0⟩

/-- ETHLIB checks extension syntax, canonical DER, and uniqueness of all
extension identifiers. The local X.509 policy additionally understands
six critical extensions. -/
def allowed (ext : Extension) : Bool :=
  !ext.critical || ext.oid == libp2pOid || ExtUnderstood.understood ext.oid.data.toList

/-- Each extnValue is the last field of its Extension SEQUENCE. Recover
the exact input range even if another field has the same content bytes. -/
def locate (cursor : Nat) : List Der.Value → List Extension → Result
  | item :: rest, ext :: xs =>
    let stop := cursor + item.encoded.size
    if ext.oid == libp2pOid then ⟨true, stop - ext.value.size, stop⟩
    else locate stop rest xs
  | _, _ => reject

def scan (input : ByteArray) : Except TlsCertError Result := do
  let (_, _, xs) ← readTail 2 [⟨0xa3,input,.empty⟩]
  let outer ← der (Der.exact 0x30 input)
  let items ← fields 0x30 outer
  if xs.all allowed then
    return locate (input.size - outer.content.size) items xs
  else return reject

def reference (input : ByteArray) : Result :=
  match scan input with
  | .ok result => result
  | .error _ => reject

def outcome (input : ByteArray) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let r := reference input
  (0, if r.found then 1 else 0, BitVec.ofNat 64 r.start, BitVec.ofNat 64 r.stop)

end Quic.CertExts
