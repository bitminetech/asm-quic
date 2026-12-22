import Expected.QuicOnAckRows
import Requirements.QuicOnAck

namespace Quic.OnAck

namespace Receipt

def checked (sp : Word) (rs : List Range) (r : Receipt) :=
  if r.covered sp rs then r.mark else r

end Receipt

namespace Registered
open Quic.Baseline
variable {r : Receipt} {rs : List Range} {sp : Address}

end Registered

end Quic.OnAck
