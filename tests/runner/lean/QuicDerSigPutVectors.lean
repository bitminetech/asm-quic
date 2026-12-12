import Reference.QuicDerSigPut

namespace Quic.DerSigPut.Vectors

def zero : List UInt8 := List.replicate 32 0
def max : List UInt8 := List.replicate 32 255
def short (byte : UInt8) : List UInt8 := List.replicate 31 0 ++ [byte]
def full (byte : UInt8) : List UInt8 := byte :: List.replicate 31 1

example : reference (zero ++ zero) = [48, 6, 2, 1, 0, 2, 1, 0] := by decide
example : reference (max ++ max) = [48, 70, 2, 33, 0] ++ max ++ [2, 33, 0] ++ max := by decide
example : reference (zero ++ max) = [48, 38, 2, 1, 0, 2, 33, 0] ++ max := by decide
example : reference (max ++ zero) = [48, 38, 2, 33, 0] ++ max ++ [2, 1, 0] := by decide
example : reference (short 127 ++ short 128) = [48, 7, 2, 1, 127, 2, 2, 0, 128] := by decide
example : reference (short 128 ++ short 127) = [48, 7, 2, 2, 0, 128, 2, 1, 127] := by decide
example : reference (full 128 ++ full 127) = [48, 69, 2, 33, 0] ++ full 128 ++ [2, 32] ++ full 127 := by decide
example : reference (full 127 ++ full 128) = [48, 69, 2, 32] ++ full 127 ++ [2, 33, 0] ++ full 128 := by decide

end Quic.DerSigPut.Vectors
