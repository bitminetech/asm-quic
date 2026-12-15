import Expected.QuicLookupRISCV64

namespace Quic.Lookup.RVBody

def ConnLinuxExpected : Prop := Quic.Baseline.Equal (requirements (model .connection))
def StreamLinuxExpected : Prop := Quic.Baseline.Equal (requirements (model .stream))

end Quic.Lookup.RVBody
