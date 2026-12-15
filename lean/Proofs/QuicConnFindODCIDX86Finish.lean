import Proofs.QuicConnFindODCIDX86Prepare

namespace Quic.ConnFindODCID.X86_64

open X86 Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (writeOutput_frame output_preserves_return allOnes carry)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {base target : Word} {m : Mem} {s u : Cpu} {b : Buffers} {i n : Nat}


variable {os : OS} {l : Load os.profile} {x : Invocation}

def returned (s : Cpu) (target : Word) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp + 8},rip := target}

theorem leave {k : Nat} (h : Ready base target k s) (bound : k < 201)
    (op : fetch base s = some ⟨.ret,1⟩)
    (link : s.mem.readSize .q s.regs.rsp = target) (canon : canonical target = true) :
    Prefix base target s (emit base [(k,1)] [⟨.read,s.regs.rsp,8⟩]) (returned s target) := by
  refine one h bound op rfl ?_
  rw [← link]
  exact Quic.Rd8.X86_64.ret _ h.running (by rw [link]; exact canon)

theorem insufficient (e : Entry os l x) (short : reader.capacity x.cpu.mem (buffers x.cpu) < 32) :
    (registered os).Run l x := by
  let base := l.actualEntry
  let target := l.actualCall + 5
  obtain ⟨s,path,h,mem,regs,env⟩ := capacity (readyEntry e)
  rw [if_pos short] at h
  let d := {s with regs := {s.regs with rax := 1}, rip := l.actualEntry + 191}
  have mov : Prefix l.actualEntry (l.actualCall+5) s (emit base [(186,5)] []) d := by
    refine one h (by decide) (ins186 h) rfl ?_
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,h.running,h.pc,BitVec.add_assoc]
  have h191 : Ready l.actualEntry (l.actualCall+5) 191 d := h.next rfl rfl rfl

  have link : d.mem.readSize .q d.regs.rsp = target := by simpa [d,mem,regs] using e.link
  have tail := leave h191 (by decide) (ins191 h191) link e.returnCanonical
  let t := returned d target
  have run : Fetched base target x.cpu (trace os.profile (key l x)) t := by
    have full := (path.append (mov.append tail)).finish rfl
    have hp : reader.path x.cpu.mem (buffers x.cpu) = .tooSmall := by simp [Read.path,short]
    unfold key
    rw [hp]
    have sp : d.regs.rsp = x.cpu.regs.rsp := by simp [d,regs]
    rw [sp] at full
    cases os <;> exact full
  refine ⟨⟨t,x.extents⟩,⟨rfl,run⟩,?_,?_,?_,?_⟩
  · simp only [registered,key,Read.path,if_pos short]; rfl
  · have ans : (registered os).answer x = (1,none) := by
      simp only [registered,Read.answer,ConnFindODCID.result,if_pos short]
    unfold Machine.Output
    rw [ans]; exact mem
  · intro a _
    exact congrArg (fun m : Mem => m.read a) mem
  · refine ⟨rfl,?_,h.running,?_,env⟩ <;> simp [t,returned,d,regs,nonvolatile]

theorem writeResult (e : Entry os l x) {v : Word}
    (p : Publish l.actualEntry (l.actualCall+5) x.cpu v s) :
    ∃ t, Prefix l.actualEntry (l.actualCall+5) s
      (endTrace os.profile l.actualEntry (buffers x.cpu) x.cpu.regs.rsp) t ∧
      t.rip = l.actualCall+5 ∧ t.regs.rax = 0 ∧
      t.mem = x.cpu.mem.writeSize .q x.cpu.regs.r9 v ∧
      (registered os).returned l x ⟨t,x.extents⟩ := by
  obtain ⟨h,f,offset⟩ := p
  let base := l.actualEntry
  let target := l.actualCall+5
  let a := {s with mem := s.mem.writeSize .q s.regs.r9 s.regs.r10, rip := base + 198}
  have store : Prefix base target s (emit base [(195,3)] [⟨.write,s.regs.r9,8⟩]) a := by
    refine one h (by decide) (ins195 h) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,a,base,h.running,h.pc,BitVec.add_assoc]
  have lay := e.layout
  have out := lay.valid (buffers x.cpu).outputRegion (by simp)
  have code := lay.valid ⟨l.actualEntry,(image os.profile).length⟩ (by simp)
  have stack := lay.valid ⟨x.cpu.regs.rsp,8⟩ (by simp)
  have loaded : Loaded base a.mem := by
    apply stableImage h.loaded
    rw [f.output]
    intro i j hi hj eq
    have lim : i < (image os.profile).length := by cases os <;> exact hi
    exact addressApart _ _ out code (lay.separated _ (by simp)) j i hj lim eq.symm
  have ha : Ready base target 198 a := ⟨loaded,h.running,rfl,h.separate,h.code⟩
  let d := Quic.Rd8.X86_64.cleared a
  have clear : Prefix base target a (emit base [(198,2)] []) d :=
    one ha (by decide) (ins198 ha) rfl (Quic.Rd8.X86_64.clearRax _ ha.running)
  have hd : Ready base target 200 d := by
    refine ha.next (t := d) ?_ rfl rfl
    change base + 198 + 2 = _
    simp [BitVec.add_assoc]
  have written : d.mem = x.cpu.mem.writeSize .q x.cpu.regs.r9 v := by
    change s.mem.writeSize .q s.regs.r9 s.regs.r10 = _
    rw [f.memory,f.output,offset]
  have sp : d.regs.rsp = x.cpu.regs.rsp := f.stack
  have link : d.mem.readSize .q d.regs.rsp = target := by
    rw [written,sp,output_preserves_return]
    · exact e.link
    · intro i j hi hj eq
      exact addressApart _ _ out stack (lay.separated _ (by simp)) j i hj hi eq.symm
  have tail := leave hd (by decide) (ins200 hd) link e.returnCanonical
  rw [sp] at tail
  rw [f.output] at store
  refine ⟨returned d target,?_,rfl,rfl,written,rfl,congrArg (· + 8) sp,hd.running,f.saved,f.env⟩
  cases os <;> exact store.append (clear.append tail)

theorem publishResult {v : Word} {tr : Trace} (e : Entry os l x)
    (pre : Prefix l.actualEntry (l.actualCall+5) x.cpu tr s)
    (pub : Publish l.actualEntry (l.actualCall+5) x.cpu v s)
    (val : publicResult (key l x).path = (0,some v))
    (complete : trace os.profile (key l x) =
      join tr (endTrace os.profile l.actualEntry (buffers x.cpu) x.cpu.regs.rsp)) :
    (registered os).Run l x := by
  obtain ⟨t,tail,pc,status,mem,abi⟩ := writeResult e pub
  have path := (pre.append tail).finish pc
  rw [← complete] at path
  have ans : (registered os).answer x = (0,some v) := by
    simp only [registered,key] at val ⊢
    rw [answer_path _ _ _ e.layout.table,val]
  refine ⟨⟨t,x.extents⟩,⟨rfl,path⟩,?_,?_,?_,abi⟩
  · simp only [registered,val,status]
  · unfold Machine.Output
    rw [ans]
    refine ⟨mem,?_⟩
    intro i hi
    change some (t.mem.read (x.cpu.regs.r9 + BitVec.ofNat 64 i)) = _
    rw [mem,wordByte _ _ _ _ hi]
  · intro a away
    change t.mem.read a = x.cpu.mem.read a
    rw [mem]; exact writeOutput_frame _ _ _ _ away

end Quic.ConnFindODCID.X86_64
