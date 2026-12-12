import Arm64.Trusted.ISA.Semantics
import Expected.QuicLowSBaseline

namespace Quic.LowS.ARM64
open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xa9400c02, 0xa9411404, 0xdac00c42, 0xdac00c63, 0xdac00c84, 0xdac00ca5,
   0xaa030046, 0xaa0400c6, 0xaa0500c6, 0xb4000686, 0xd29fffe6, 0xf2bfffe6,
   0xf2dfffe6, 0xf2efffe6, 0x92800007, 0xd28a03a8, 0xf2aaf488, 0xf2cdce68,
   0xf2ebaae8, 0xd2841409, 0xf2ad0369, 0xf2c5e8c9, 0xf2fbfd29, 0xeb06005f,
   0x54000148, 0x54000443, 0xeb07007f, 0x540000e8, 0x540003e3, 0xeb08009f,
   0x54000088, 0x54000383, 0xeb0900bf, 0x54000349, 0xd2882829, 0xf2ba06c9,
   0xf2cbd189, 0xf2f7fa49, 0xd2940768, 0xf2b5e908, 0xf2db9cc8, 0xf2f755c8,
   0x92800027, 0x92800006, 0xeb050125, 0xfa040104, 0xfa0300e3, 0xfa0200c2,
   0x540001a3, 0xaa030046, 0xaa0400c6, 0xaa0500c6, 0xb4000126, 0xdac00c42,
   0xdac00c63, 0xdac00c84, 0xdac00ca5, 0xa9000c02, 0xa9011404, 0xd2800000,
   0xd65f03c0, 0xd2800040, 0xd65f03c0]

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
  | .ldp _ _ _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 16), none⟩
  | .stp _ _ _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 16)⟩
  | .ldr _ size _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, none, none⟩

inductive Executes (base : Address) : List Access → State → State → Prop where
  | stop (s : State) : Executes base [] s s
  | next {events : List Access} {s t : State} {inst : Instr}
      (live : s.status = .Running) (loaded : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base events ((program base).evalInst inst s) t) :
      Executes base (observe inst s :: events) s t

end Quic.LowS.ARM64
