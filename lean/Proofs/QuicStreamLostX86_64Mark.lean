import Proofs.QuicStreamLostX86_64Reset
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

theorem cmpFlag (a b : Val) (f : Flags) : Cc.eval .e (Flags.sub .q a b f) = true ↔ a = b := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,mask]
  <;> bv_omega

def setFlag : Instr := ⟨.bin .or .q (.mem {base := some .rbp,disp := 48}) (.imm 128),8⟩

theorem setEffect (s : Cpu) (live : s.ms = none) :
    let a := s.regs.rbp+48
    let t := step setFlag s
    t.mem = s.mem.writeSize .q a (s.mem.readSize .q a ||| 128) ∧ t.regs = s.regs ∧
      t.ms = none ∧ t.rip = s.rip+8 ∧ HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient s := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [setFlag,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
    Cpu.readMem,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    Cpu.undefBit,Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Flags.logic,
    Flags.fromResult,Size.mask,HeapFree.X86_64.ambient,full]

theorem markBlock (h : At c c.d.m 52 s) (g : Inputs c s) (yes : c.d.key.retry = true) :
    ∃ t, At c c.d.marked 60 t ∧ Inputs c t ∧ Route c s (markEvents c.d.key) t := by
  let a := Offset c.d.b.state 48
  let t := step setFlag s
  have scope : inside c.d.b.ram a 8 :=
    HeapAlloc.Registered.inside_offset c.d.valid.state (by decide : 48+8 ≤ 352) (by decide : 0 < 8)
  have path : Route c s (markEvents c.d.key) t := by
    refine tick (i := 17) (op := setFlag) (e := (Offset c.d.b.entry 52,8,some (a,8),some (a,8)))
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ rfl
    · simp [observe,setFlag,Ea.addr,Ea.offset,Regs.get,g.state,h.2,a,Offset]
    · exact ⟨fun _ hit => by cases hit;exact .inl scope,fun _ hit => by cases hit;exact .inl scope⟩
  obtain ⟨mem,regs,live,pc,env⟩ := setEffect s h.1.live
  have view : View c c.d.marked 6 t := by
    have val : s.mem.readSize .q (c.d.b.state+48) = c.d.s.flags := WordAt.read h.1.view.flagsAt
    unfold View t
    rw [mem,g.state,val]
    change MemoryView _ _ _ _ (bytes (s.mem.writeSize .q a _))
    rw [putView _ _ _ (Nat.le_trans scope.2 c.d.valid.state)]
    exact h.1.view.flags yes
  refine ⟨t,⟨⟨view,view.images,fun v ram stack => view.outside v ram stack,live,?_,
    env.trans h.1.ambient⟩,?_⟩,?_,path⟩
  · unfold t;rw [regs];exact h.1.sp
  · unfold t;rw [pc,h.2];exact offPlus _ 52 8
  · unfold t;constructor <;> rw [regs]
    exact g.state
    exact g.first
    exact g.stop
    exact g.zero

end Quic.StreamLoss.X86_64
