import Expected.QuicTPIntARM64Trace
import Expected.QuicTPIntLinked

namespace Quic.TPInt.ARM64

inductive Profile where
  | linux | macos | windows

def registered : Profile → Linked.Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

def ARM64LinkedExpected : Prop :=
  ∀ p, let profile := registered p
    let linked := Linked.sites profile
    let base := linked.entry
    widthBase base = linked.widthEntry ∧ writerBase base = linked.writerEntry ∧
    linked.nested.map Linked.Edge.site = [addr base 14, addr base 24, addr base 43, addr base 62] ∧
    linked.nested.map Linked.Edge.resume = [addr base 15, addr base 25, addr base 44, addr base 63] ∧
    linked.nested.map Linked.Edge.dest = [widthBase base, writerBase base, writerBase base, writerBase base] ∧
    linked.incoming.length = 6 ∧ linked.incoming.map Linked.Edge.dest = List.replicate 6 base ∧
    (∀ edge ∈ linked.incoming ++ linked.nested, Linked.edgeMatches profile edge) ∧
    CallAtExpected base ∧ TraceAtExpected base

end Quic.TPInt.ARM64
