import EthLib.Networking.Quic.Tls.Transcript

namespace Quic.CvPut

/-- The output size header is supplied by the caller. The byte part starts
immediately after the three-word ByteList header. -/
def partOffset : Nat := 24

def liveCount : Nat := 130

def requiredSize : Nat := partOffset + liveCount

/-- A zero role word selects the client context. A nonzero word selects the
server context. The transcript digest enters in wire byte order. -/
def signedBytes (role : UInt64) (digest : Vector UInt8 32) : List UInt8 :=
  (EthLib.Networking.Quic.Tls.certificateVerifyInput (role != 0) digest).data.toList

/-- Little-endian ByteList metadata after the caller-owned size word. -/
def littleEndianWord (n : Nat) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat (n / 256 ^ i)

/-- Status and the complete output image, including the caller's unused room.
A shortage leaves every byte unchanged. Its size argument is the header
capacity, subject to the independent accessible extent in the entry contract. -/
def reference (role : UInt64) (digest : Vector UInt8 32)
    (size : Nat) (prior : List UInt8) : Nat × List UInt8 :=
  if size < requiredSize then
    (1, prior)
  else
    (0, prior.take 8 ++ littleEndianWord partOffset ++ littleEndianWord liveCount ++
      signedBytes role digest ++ prior.drop requiredSize)

end Quic.CvPut
