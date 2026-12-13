import Proofs.QuicCertMessageRISCV64Validate

noncomputable section
namespace Quic.CertMessage.RISCV64
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def headerPrefix (s : Guest) (k : Public) (initial : RAMMachine) (n : Address) : RAMMachine :=
  let put := fun t j (v : Address) => patchRAM t (s.physicalAt (address (output k) j)) (v.truncate 8)
  let t60 := put initial 0 (11)
  let t64 := put t60 1 (0)
  let t72 := put t64 3 (n + 9)
  let t80 := put t72 2 ((n + 9) >>> 8)
  let t84 := put t80 4 (0)
  let t88 := put t84 5 (0)
  t88

def headerSuffix (s : Guest) (k : Public) (initial : RAMMachine) (n : Address) : RAMMachine :=
  let put := fun t j (v : Address) => patchRAM t (s.physicalAt (address (output k) j)) (v.truncate 8)
  let t96 := put initial 7 (n + 5)
  let t104 := put t96 6 ((n + 5) >>> 8)
  let t108 := put t104 8 (0)
  let t112 := put t108 10 (n)
  let t120 := put t112 9 (n >>> 8)
  t120

def headerMemory (s : Guest) (k : Public) (initial : RAMMachine) (n : Address) : RAMMachine :=
  headerSuffix s k (headerPrefix s k initial n) n

theorem headerSuffixMemory {s : Guest} {k : Public} {a b : RAMMachine} (n : Address)
    (eq : a.mem = b.mem) : (headerSuffix s k a n).mem = (headerSuffix s k b n).mem := by
  simp only [headerSuffix, patchRAM, eq]

def tailMemory (s : Guest) (k : Public) (m : RAMMachine) : RAMMachine :=
  patchWord
    (patchRAM (patchRAM m (s.physicalAt (address (output k) (11 + k.count))) 0)
      (s.physicalAt (address (output k) (12 + k.count))) 0)
    (s.physicalAt k.written) (BitVec.ofNat 64 (size k))

end Quic.CertMessage.RISCV64
