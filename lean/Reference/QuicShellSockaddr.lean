import EthLib.Base.ByteOrder

namespace Quic.ShellSockaddr

/-- OS layouts pinned by trusted/shell-sockaddr-layouts/manifest.json
(SHA-256 16b26055fbfb6deb0b818ae4f3efe0926da76c50b11a3859c808dedc9cedd92e)
and trusted/shell-sources/linux.json. See docs/reference/shell.md and
docs/reference/node.md for the fixed buffers and the portable Address input. -/
inductive OS where
  | linux
  | macos
  | windows
  deriving DecidableEq

inductive Family where
  | ipv4
  | ipv6
  deriving DecidableEq

def Family.portableCode : Family → Nat
  | .ipv4 => 4
  | .ipv6 => 6

def nativeLength : Family → Nat
  | .ipv4 => 16
  | .ipv6 => 28

def nativeFamily (os : OS) : Family → Nat
  | .ipv4 => 2
  | .ipv6 => match os with
    | .linux => 10
    | .macos => 30
    | .windows => 23

def nativeHeader (os : OS) (family : Family) : List UInt8 :=
  match os with
  | .macos => [UInt8.ofNat (nativeLength family), UInt8.ofNat (nativeFamily os family)]
  | .linux | .windows => (EthLib.Base.ByteOrder.toLE 2 (nativeFamily os family)).toArray.toList

/-- IP bytes are supplied in network order, with the IPv4 address in the first four. -/
def nativeAddress (os : OS) (family : Family) (port : BitVec 16)
    (ip : Vector UInt8 16) : List UInt8 :=
  nativeHeader os family ++ (EthLib.Base.ByteOrder.toBE 2 port.toNat).toArray.toList ++
    match family with
    | .ipv4 => ip.toArray.toList.take 4 ++ List.replicate 24 0
    | .ipv6 => List.replicate 4 0 ++ ip.toArray.toList ++ List.replicate 8 0

def lengthOutput (family : Family) : Vector UInt8 8 :=
  EthLib.Base.ByteOrder.toLE 8 (nativeLength family)

def status : BitVec 64 := 0

end Quic.ShellSockaddr
