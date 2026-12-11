import Expected.QuicTPIntX86_64Call
import Expected.QuicTPIntLinked

namespace Quic.TPInt.X86_64

inductive Profile where
  | linux | macos | windows

def registered : Profile → Linked.Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def X86_64LinkedExpected : Prop :=
  ∀ p, let profile := registered p
    let linked := Linked.sites profile
    let base := linked.entry
    widthBase base = linked.widthEntry ∧ writerBase base = linked.writerEntry ∧
    linked.nested.map Linked.Edge.site = [address base 34, address base 81, address base 157, address base 231] ∧
    linked.nested.map Linked.Edge.resume = [address base 39, address base 86, address base 162, address base 236] ∧
    linked.nested.map Linked.Edge.dest = [widthBase base, writerBase base, writerBase base, writerBase base] ∧
    linked.incoming.length = 6 ∧ linked.incoming.map Linked.Edge.dest = List.replicate 6 base ∧
    (∀ edge ∈ linked.incoming ++ linked.nested, Linked.edgeMatches profile edge) ∧
    CallAtExpected base

end Quic.TPInt.X86_64
