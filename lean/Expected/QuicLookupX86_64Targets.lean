import Expected.QuicLookupX86_64

namespace Quic.Lookup.X86_64

def ConnLinuxExpected : Prop := Quic.Baseline.Equal (requirements (model .linux .connection))
def ConnWindowsExpected : Prop := Quic.Baseline.Equal (requirements (model .windows .connection))
def ConnMacosExpected : Prop := Quic.Baseline.Equal (requirements (model .macos .connection))
def StreamLinuxExpected : Prop := Quic.Baseline.Equal (requirements (model .linux .stream))
def StreamWindowsExpected : Prop := Quic.Baseline.Equal (requirements (model .windows .stream))
def StreamMacosExpected : Prop := Quic.Baseline.Equal (requirements (model .macos .stream))

end Quic.Lookup.X86_64
