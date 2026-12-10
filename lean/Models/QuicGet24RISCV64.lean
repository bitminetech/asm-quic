import LeanRV64D.InstsEnd
import Models.RISCV64LinuxRAM

noncomputable section

namespace Quic.Get24.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

/-- Linux RV64GC instruction bytes, including compressed instructions. The
exact built and loaded image remains a separate artifact obligation. -/
def bytes : List UInt8 :=
  [0x83, 0x42, 0x05, 0x00, 0x03, 0x43, 0x15, 0x00,
   0x83, 0x43, 0x25, 0x00, 0xc2, 0x02, 0x22, 0x03,
   0xb3, 0xe2, 0x62, 0x00, 0xb3, 0xe2, 0x72, 0x00,
   0x23, 0xb0, 0x55, 0x00, 0x01, 0x45, 0x82, 0x80]

def offsets : List Nat := [0, 4, 8, 12, 14, 16, 20, 24, 28, 30]

def instructions : List instruction :=
  [.LOAD (0, .Regidx 10, .Regidx 5, true, 1),
   .LOAD (1, .Regidx 10, .Regidx 6, true, 1),
   .LOAD (2, .Regidx 10, .Regidx 7, true, 1),
   .C_SLLI (16, .Regidx 5), .C_SLLI (8, .Regidx 6),
   .RTYPE (.Regidx 6, .Regidx 5, .Regidx 5, .OR),
   .RTYPE (.Regidx 7, .Regidx 5, .Regidx 5, .OR),
   .STORE (0, .Regidx 5, .Regidx 11, 8),
   .C_LI (0, .Regidx 10), .C_JR (.Regidx 1)]

end Quic.Get24.RISCV64
