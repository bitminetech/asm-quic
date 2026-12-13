import Reference.QuicCertAlg

open Quic.CertAlg

private def verify (bytes : List UInt8) (kind : BitVec 64) : IO Unit := do
  unless reference bytes == (0, kind) do
    throw <| IO.userError s!"unexpected result for {bytes}: {reference bytes}"

private def variations (canonical : List UInt8) (kind : BitVec 64) : IO Unit := do
  for n in [:17] do
    verify ((canonical ++ List.replicate 16 0).take n) (if n = canonical.length then kind else 0)
  for i in [:canonical.length] do
    for j in [:256] do
      let byte := UInt8.ofNat j
      verify (canonical.set i byte) (if canonical[i]? = some byte then kind else 0)
  verify (canonical ++ [5, 0]) 0

def main : IO Unit := do
  verify [] 0
  verify [6, 0x80, 0x2b, 0x65, 0x70, 0, 0] 0
  verify [6, 0x81, 3, 0x2b, 0x65, 0x70] 0
  verify [0x30, 5, 6, 3, 0x2b, 0x65, 0x70] 0
  variations [6, 8, 0x2a, 0x86, 0x48, 0xce, 0x3d, 4, 3, 2] 1
  variations [6, 3, 0x2b, 0x65, 0x70] 2
  IO.println "PASS 3880 certificate AlgorithmIdentifier reference vectors"
