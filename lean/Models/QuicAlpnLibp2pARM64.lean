import Arm64.Trusted.ISA.Semantics
import Expected.QuicAlpnLibp2pBaseline

namespace Quic.AlpnLibp2p.ARM64

open Arm64
open Quic.Baseline (Address)

def words : List (BitVec 32) :=
  [0xf9400023, 0xd2800007, 0xf100107f, 0x54000563, 0xd29fffe4, 0xeb04007f, 0x54000508,
   0x39400004, 0x39400405, 0xd378dc84, 0xaa050084, 0xd1000863, 0xeb04007f, 0x54000421,
   0x91000800, 0x39400004, 0xb40003c4, 0x91000400, 0xd1000463, 0xeb04007f, 0x54000343,
   0xf100189f, 0x54000281, 0x39400005, 0x7101b0bf, 0x54000221, 0x39400405, 0x7101a4bf,
   0x540001c1, 0x39400805, 0x710188bf, 0x54000161, 0x39400c05, 0x7101c0bf, 0x54000101,
   0x39401005, 0x7100c8bf, 0x540000a1, 0x39401405, 0x7101c0bf, 0x54000041, 0xd2800027,
   0x8b040000, 0xcb040063, 0xb5fffc63, 0x14000002, 0xd2800007, 0xf9000047, 0xd2800000,
   0xd65f03c0]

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

end Quic.AlpnLibp2p.ARM64
