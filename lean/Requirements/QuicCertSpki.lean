import Reference.QuicCertSpki

namespace Quic.CertSpki

def p256Content : List UInt8 :=
  [0x30, 0x13, 6, 7, 0x2a, 0x86, 0x48, 0xce,
   0x3d, 2, 1, 6, 8, 0x2a, 0x86, 0x48,
   0xce, 0x3d, 3, 1, 7, 3, 0x42, 0, 4]

def edContent : List UInt8 := [0x30, 5, 6, 3, 0x2b, 0x65, 0x70, 3, 0x21, 0]

def requiredKind (bytes : List UInt8) : BitVec 64 :=
  if bytes.length = 89 then
    if bytes.take 25 = p256Content then 1 else 0
  else if bytes.length = 42 then
    if bytes.take 10 = edContent then 2 else 0
  else 0

end Quic.CertSpki
