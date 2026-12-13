import Proofs.QuicRecvPNRISCV64Control

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1200000

structure GPR where
  reg : Register
  number : regidx
  encode : Address → RegisterType reg
  reads : ∀ (s : RAMMachine) (a : Address), s.regs.get? reg = some (encode a) →
    (rX_bits number).run s = .ok a s
  writes : ∀ (s : RAMMachine) (a : Address),
    (wX_bits number a).run s = .ok () (put s reg (encode a))

def GPR.has (r : GPR) (s : RAMMachine) (a : Address) : Prop :=
  s.regs.get? r.reg = some (r.encode a)

def GPR.set (r : GPR) (s : RAMMachine) (a : Address) : RAMMachine :=
  put s r.reg (r.encode a)

set_option hygiene false in
macro "register" name:ident index:num : command => `(command|
  def $name : GPR := by
    refine ⟨.$name, .Regidx $index, id, ?_, ?_⟩
    · intro s a hs
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s _ _ hs]
    · intro s a
      rfl)

register x1 1
register x2 2
register x5 5
register x6 6
register x7 7
register x8 8
register x9 9
register x10 10
register x11 11
register x12 12
register x13 13
register x14 14
register x15 15
register x16 16
register x17 17
register x18 18
register x19 19
register x20 20
register x21 21
register x22 22
register x23 23
register x24 24
register x25 25
register x26 26
register x27 27
register x28 28
register x29 29
register x30 30
register x31 31

theorem GPR.stageRead (r : GPR) {s : RAMMachine} {a : Address} {pc : Address} {width : Nat}
    (head : r.has s a) (notPC : r.reg ≠ .nextPC) :
    (rX_bits r.number).run (stage s pc width) = .ok a (stage s pc width) :=
  r.reads _ _ ((read_put_other _ _ _ _ notPC).trans head)

theorem GPR.stageKnown (r : GPR) {s : RAMMachine} {a : Address} {pc : Address} {width : Nat}
    (head : r.has s a) (notPC : r.reg ≠ .nextPC) :
    r.has (stage s pc width) a :=
  (read_put_other _ _ _ _ notPC).trans head

theorem GPR.atSet (r : GPR) (s : RAMMachine) (a : Address) : r.has (r.set s a) a :=
  read_put _ _ _

theorem GPR.otherSet (r q : GPR) (s : RAMMachine) (a value : Address)
    (different : q.reg ≠ r.reg) (known : q.has s a) : q.has (r.set s value) a :=
  (read_put_other _ _ _ _ different).trans known

theorem zeroRead (s : RAMMachine) : (rX_bits (.Regidx 0)).run s = .ok 0 s := rfl
theorem zeroWrite (s : RAMMachine) (value : Address) :
    (wX_bits (.Regidx 0) value).run s = .ok () s := rfl

end Quic.RecvPN.RISCV64
