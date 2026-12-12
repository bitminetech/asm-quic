import Arm64.Trusted.ISA.Semantics
import Expected.QuicSigalgsOkBaseline

namespace Quic.SigalgsOk.ARM64

open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xf9400023, 0xd2800007, 0xf100107f, 0x540002e3, 0xd29fffe4, 0xeb04007f,
   0x54000288, 0x37000263, 0x39400004, 0x39400405,
   0xd378dc84, 0xaa050084, 0xd1000863, 0xeb04007f, 0x54000181, 0x91000800,
   0x39400004, 0x39400405, 0xf100109f, 0x54000061, 0xf1000cbf, 0x54000080,
   0xf1000863, 0x54ffff01, 0x14000002, 0xd2800027, 0xf9000047, 0xd2800000, 0xd65f03c0]

def image : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def site (base : Address) (i : Nat) : Address := address base (4 * i)

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observe (inst : Instr) (s : State) : Access :=
  match inst with
  | .ldr _ size _ _ mode => ⟨s.pc, 4, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, 4, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, 4, none, none⟩

inductive Executes (base : Address) : List Access → State → State → Prop where
  | stop (s : State) : Executes base [] s s
  | next {events : List Access} {s t : State} {inst : Instr}
      (live : s.status = .Running) (loaded : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base events ((program base).evalInst inst s) t) :
      Executes base (observe inst s :: events) s t

end Quic.SigalgsOk.ARM64
