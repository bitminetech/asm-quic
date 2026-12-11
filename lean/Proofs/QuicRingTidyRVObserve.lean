import Expected.QuicRingTidyRVTrace
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

theorem fetchedAppend {base : Address} {exec} {es fs : List TraceEvent} {s t u : RAMMachine}
    (first : Fetched base exec es s t) (second : Fetched base exec fs t u) :
    Fetched base exec (es ++ fs) s u := by
  induction first with
  | done _ => exact second
  | next obs step _ ih => exact .next obs step (ih second)

theorem relativePC (base : Address) (i : Nat) (bound : i < 2^64) :
    (scanPC base i - base).toNat = i := by
  rw [scanPC, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem observe_at {base : Address} {s : RAMMachine} {i : Nat}
    (pc : s.regs.get? .PC = some (scanPC base i)) (bound : i < 2^64) :
    observe base s =
      let stage := put s .nextPC (scanPC base i + BitVec.ofNat 64 (eventWidth i))
      let read := match i with
        | 0 => operand stage (r 10) 0
        | 2 => operand stage (r 10) 8
        | 4 => operand stage (r 10) 16
        | 14 => operand stage (r 15) 16
        | _ => none
      let write := match i with
        | 34 => operand stage (r 10) 8
        | 36 => operand stage (r 10) 16
        | _ => none
      some (event base i read write) := by
  unfold observe
  simp only [pc, bind, Option.bind, relativePC base i bound]
  rfl

theorem observe_register {s : RAMMachine} {r : regidx} {v off : Address}
    (read : (rX_bits r).run s = .ok v s) : operand s r off = some (v + off, 8) := by
  simp only [operand, read]

end Quic.RingTidy.RISCV64
