import Expected.QuicCidIsReference
import Expected.QuicCopyContract
import Expected.QuicStreamFreeView
import Expected.QuicTPReadRegions
import Expected.QuicTPReadWindow

namespace Quic.TPRead.Registered
open Quic.Baseline
def count (wire : Wire) : Address := BitVec.ofNat 64 (window wire).length

variable {wire : Wire}

end Quic.TPRead.Registered
