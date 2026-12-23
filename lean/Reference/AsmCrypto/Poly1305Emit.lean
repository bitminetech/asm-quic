import Models.AsmCrypto.EthLib.Cryptography.ChaCha20Poly1305

namespace Crypto.Reference

open CryptoEth.Base.ByteOrder (toLE)
open CryptoEth.Cryptography.ChaCha20Poly1305 (Tag)

/-- RFC 8439 §2.5, finalization from a possibly noncanonical accumulator. -/
def poly1305Emit (accumulator addend : Nat) : Tag :=
  toLE 16 (accumulator % (2 ^ 130 - 5) + addend)

end Crypto.Reference
