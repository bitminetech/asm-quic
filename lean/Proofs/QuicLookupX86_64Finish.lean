import Proofs.QuicLookupX86_64Setup

namespace Quic.Lookup.X86_64
open X86
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Address Region)
open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.HeapAlloc.Registered (inside)
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false
variable {os : OS} {k : TableKind} (c : Call os k) {t : Cpu} {es : List Obs}

def restore (t : Cpu) : Cpu :=
  {t with regs := {t.regs with rsp := t.regs.rsp+8}, flags := Flags.add .q t.regs.rsp 8 t.flags, rip := t.rip+4}
def finish (t : Cpu) : Cpu :=
  {restore t with regs := {(restore t).regs with rsp := (restore t).regs.rsp+8}, rip := c.d.b.ret}
def ending (b : Buffers) : List Obs :=
  [(b.entry+43,none,none),(b.entry+47,some (b.low+16,8),none)]

theorem keptAfter (ran : Ran c (launch c) t es) : Kept c t := by
  unfold Kept
  rw [ran.effects.1]
  exact (kept c).trans (MemoryFrame.word _ _ _ (fun _ hi => .inl (c.d.outputByte hi)))

theorem exitRun (ran : Ran c (launch c) t es) :
    Route c t (ending c.d.b) (finish c t) ∧ ABI c (finish c t) := by
  obtain ⟨_,status,ret,sp,live,saved⟩ := ran.effects
  have pc : t.rip = c.d.b.entry+43 := ret.trans (Slot.X86_64.roundtrip_readSize_writeSize_q _ _ _)
  change t.regs.rsp = c.d.b.low+8 at sp
  have adj : (restore t).regs.rsp = c.d.b.low+16 := by
    simp only [restore,sp,BitVec.add_assoc];rfl
  have f := keptAfter c ran
  have a : Route c t [(c.d.b.entry+43,none,none)] (restore t) := by
    refine tick (i := 9) (op := ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩)
      (by cases k <;> decide) ?_ live f (by cases k <;> rfl) ?_ ?_
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    · cases k <;> exact pc
    · change (t.rip,none,none) = (_ : Obs)
      rw [pc]
    · simp [restore,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
        Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,mask,Flags.addResult]
  have b : Route c (restore t) [(c.d.b.entry+47,some (c.d.b.low+16,8),none)] (finish c t) := by
    have pc' : (restore t).rip = c.d.b.entry+47 := by simp only [restore,pc,BitVec.add_assoc];rfl
    have link : (restore t).mem.readSize .q (restore t).regs.rsp = c.d.b.ret := by
      rw [adj];exact outerLink f
    refine tick (i := 10) (op := ⟨.ret,1⟩) (by cases k <;> decide) ?_ live f
      (by cases k <;> rfl) ?_ ?_ ?_ (fun _ _ h => by cases h)
    · cases k <;> exact pc'
    · change ((restore t).rip,some ((restore t).regs.rsp,8),none) = (_ : Obs)
      rw [adj,pc']
    · have h := Rd8.X86_64.ret (restore t) live (link.symm ▸ c.canonicalReturn)
      rw [link] at h
      exact h
    · intro x w h
      cases h
      have fit := c.d.valid.stack
      simp only [Buffers.stack,Region.Valid,(stackSize os).1,(stackSize os).2] at fit
      change inside (c.d.b.stack os.profile) (atByte c.d.b.low 16) 8
      unfold inside
      rw [disp (by omega)]
      simp only [Buffers.stack,(stackSize os).1,(stackSize os).2]
      omega
  refine ⟨.cons a b,live,rfl,?_,?_,?_⟩
  · change (restore t).regs.rsp+8 = _
    rw [adj,c.sp]
  · exact ran.kept
  · intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    · exact saved .rbx (by decide) (by decide) (by decide) (by decide)
    · exact saved .rbp (by decide) (by decide) (by decide) (by decide)
    · exact saved .r12 (by decide) (by decide) (by decide) (by decide)
    · exact saved .r13 (by decide) (by decide) (by decide) (by decide)
    · exact saved .r14 (by decide) (by decide) (by decide) (by decide)
    · exact saved .r15 (by decide) (by decide) (by decide) (by decide)

theorem total (os : OS) (k : TableKind) : Total (model os k) := by
  intro arg
  let c : Call os k := arg
  obtain ⟨t,xs,h⟩ := invoke (launched c)
  obtain ⟨path,abi⟩ := exitRun c h
  have whole : Route c c.s (trace c.d.b xs) (finish c t) :=
    .append (.append (setupRun c) h.path) path
  refine ⟨finish c t,trace c.d.b xs,⟨whole.first,abi.2.1⟩,whole,⟨xs,h.nested,rfl⟩,
    ?_,abi,?_,congrArg some h.effects.2.1,?_⟩
  · have sz : limit os.profile k = 27 := by cases os <;> cases k <;> rfl
    rw [sz]
    have := h.small
    simp only [trace,List.length_append,List.length_cons,List.length_nil]
    omega
  · exact fun x a b => keptAfter c h x (fun bad => bad.elim a b)
  · intro i hi
    change some (t.mem.read (atByte c.d.b.output i)) = some (((c.d.v.answer) >>> (8*i)).setWidth 8)
    rw [(launched c).agrees.answer]
    exact congrArg some (h.bytes.1 i hi)

theorem equal (os : OS) (k : TableKind) : Quic.Baseline.Equal (requirements (model os k)) :=
  baseline _ (Slot.X86_64.equal os) (total os k)

end Quic.Lookup.X86_64
