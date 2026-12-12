import Models.QuicRangesAddARM64

namespace Quic.RangesAdd.ARM64

open Quic.Baseline Quic.RangesAdd.Registered

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.RangesAdd.ARM64
