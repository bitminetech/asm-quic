import Proofs.QuicOnCloseX86_64Branch

namespace Quic.OnClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
set_option linter.unusedSimpArgs false
variable (c)

theorem stateFit (yes : c.d.d.v.answer ≠ 0) :
    Within ⟨c.d.conn+8,8⟩ c.d.d.b.ram := by
  have fit := (slotFit c.d yes).1
  simp only [Within,Region.Valid,Data.targetSlot] at fit ⊢
  have loc := disp (base := c.d.conn) (n := 8) (by omega)
  change (c.d.conn+8).toNat = c.d.conn.toNat+8 at loc
  omega

theorem stateValue (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) :
    t.mem.readSize .q (c.d.conn+8) = c.d.selected.state := by
  rw [(after c h).read64 _ (c.loans.quietWord (stateFit c yes))]
  exact (congrArg Fields.state (c.values.2.2 yes)).symm

def found (t : Cpu) : Cpu :=
  {tested c t with regs := {(tested c t).regs with rdi := c.d.conn},rip := c.d.entry+41}
def compared (t : Cpu) : Cpu :=
  {found c t with flags := Flags.sub .q c.d.selected.state 3 (found c t).flags,rip := c.d.entry+46}
def gatePC := if c.d.selected.state.toNat < 3 then c.d.entry+48 else c.d.entry+88
def gated (t : Cpu) : Cpu := {compared c t with rip := gatePC c}
def gateTrace : List Obs := [(c.d.entry+37,none,none),(c.d.entry+41,some (c.d.conn+8,8),none),
    (c.d.entry+46,none,none)]

theorem gateRun (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) :
    Route c (tested c t) (gateTrace c) (gated c t) := by
  have abi : Lookup.X86_64.ABI (invoked c) t := h.run.abi
  have f := Private.kept (after c h)
  have live : (tested c t).ms = none := abi.1
  have pos : (tested c t).rip = c.d.entry+37 := if_neg yes
  have bx : (tested c t).regs.rbx = c.d.d.b.state := abi.2.2.2.2 .rbx (.inl rfl)
  have cx : (tested c t).regs.rcx = c.d.d.v.answer := rfl
  have a : Route c (tested c t) [(c.d.entry+37,none,none)] (found c t) := by
    refine quiet (i := 11) (op := ⟨.lea .q .rdi {base := some .rbx,index := some .rcx},4⟩)
      (by decide) pos live f rfl rfl ?_
    simp [found,step,Cpu.stopped,live,Op.lockIllegal,Cpu.writeOperand,Cpu.setReg,
      Cpu.setRip,Ea.addr,Ea.offset,Scale.toVal,Regs.get,Regs.set,Value.trunc,Value.writeView,
      mask,Size.mask,pos,bx,cx,Data.conn,BitVec.add_assoc]
  have b : Route c (found c t) [(c.d.entry+41,some (c.d.conn+8,8),none)] (compared c t) := by
    refine tick (i := 12) (op := ⟨.bin .cmp .q (.mem {base := some .rdi,disp := 8}) (.imm 3),5⟩)
      (by decide) rfl live f rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · simp [observe,found,Ea.addr,Ea.offset,Regs.get]
    · have got : (tested c t).mem.readSize .q (c.d.conn+8) = c.d.selected.state := stateValue c (t := t) h yes
      simp [compared,found,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.setFlags,Cpu.setRip,Cpu.getReg,Ea.addr,Ea.offset,
        Regs.get,Value.trunc,Size.mask,mask,BitVec.add_assoc]
      exact congrArg (fun x => Flags.sub .q x 3 (tested c t).flags) got
    · intro x n e;cases e;exact .inr ⟨yes,.inr rfl,rfl⟩
  refine .cons a (.cons b (quiet (i := 13) (op := ⟨.jcc .ae 40,2⟩)
    (by decide) rfl live f rfl rfl ?_))
  have cf : Cc.eval .ae (compared c t).flags = !(decide (c.d.selected.state.toNat < 3)) := by
    simp [compared,Cc.eval,Flags.sub,Flags.subCF,Value.uval,Size.bits]
  have canon : canonical (c.d.entry+88#64) = true := callerCanon c
    (member (r := c.d.code) (i := 88) (c.loans.text c.d.code (by simp [Data.texts])).1
      (by rw [width];decide))
  have rip : (compared c t).rip = c.d.entry+46 := rfl
  have ms : (compared c t).ms = none := live
  by_cases e : c.d.selected.state.toNat < 3 <;>
    simp [step,Cpu.stopped,ms,Op.lockIllegal,cf,e,Cpu.setRipChecked,Cpu.setRip,rip,
      BitVec.add_assoc,canon,gated,gatePC]

end Quic.OnClose.X86_64
