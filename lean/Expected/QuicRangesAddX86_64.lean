import Models.QuicRangesAddX86_64

namespace Quic.RangesAdd.X86_64

open Quic.Baseline Quic.RangesAdd.Registered

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.RangesAdd.X86_64
