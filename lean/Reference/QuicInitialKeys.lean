import Reference.QuicInitialDerive

namespace Quic.InitialKeys

/-- The count is read independently of the capacity of the ID record.
    An invalid count leaves the destination untouched. -/
def reference (n : Nat) (data : List UInt8) : Nat × List UInt8 :=
  if n ≤ 20 then (0,Quic.InitialDerive.reference (data.take n)) else (2,[])

end Quic.InitialKeys
