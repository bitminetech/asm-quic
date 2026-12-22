namespace Crypto.ARM64.Imported

structure DataAccess where
  write : Bool
  address : BitVec 64
  bytes : Nat
  deriving DecidableEq

end Crypto.ARM64.Imported
