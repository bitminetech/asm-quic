module

@[expose] public section

/- The AES block closure uses only xorBytes from this file. Extracted unchanged
   from EthLib/Base/Bytes.lean at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec. -/
namespace EthLib.Base

/-- The exclusive or of two byte strings of one length, byte by byte. -/
@[inline] def xorBytes {n : Nat} (a b : Vector UInt8 n) : Vector UInt8 n :=
  Vector.zipWith (· ^^^ ·) a b

end EthLib.Base
