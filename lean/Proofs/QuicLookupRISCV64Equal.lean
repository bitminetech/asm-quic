import Expected.QuicLookupRISCV64Targets
import Proofs.QuicLookupRISCV64Finish

namespace Quic.Lookup.RVBody

theorem conn_linux_equal : ConnLinuxExpected := equal .connection
theorem stream_linux_equal : StreamLinuxExpected := equal .stream

end Quic.Lookup.RVBody
