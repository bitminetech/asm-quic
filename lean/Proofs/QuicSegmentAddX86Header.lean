import Proofs.QuicSegmentAddX86Record


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem sameFrame (h : Framed a s) (eq : t.mem = s.mem) : Framed a t := by
  unfold Framed
  rw [eq]
  exact h

set_option maxHeartbeats 800000 in
theorem publishHeader (e : Loaded load a) {m : Bytes} {g : Gap} {node : Nat}
    (room : Space a.b a.x.request g node) (c : Reply a s m g node 177) :
    ∃ t, Runs a (headerLog a.b g node) s t ∧ StartCopy a t m g node := by
  have it := c.iter
  have h := it.active
  have p := h.atPC
  have zero : ∀ x : Address, x + 0 = x := fun _ => BitVec.add_zero _
  let u53 := op498d0c07 s
  have r52 := site52 e p
  have p53 : At a u53 181 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr : u53.regs.rcx = recordPtr a.b node := by
    change s.regs.r15 + s.regs.rax = _
    rw [it.state,c.successor];rfl
  let u54 := op488b542410 u53
  have r53 := site53 e p53
  have p54 : At a u54 186 := by
    refine ⟨?_,p53.live,p53.frame⟩
    change u53.rip + 5 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  have cell53 := localCell e (d := 16) (by decide) (by decide)
  have sp53 : u53.regs.rsp = frameBase a.b := h.stack
  have successor : u54.regs.rdx = BitVec.ofNat 64 g.successor := by
    change u53.mem.readSize .q (u53.regs.rsp+16) = _
    rw [sp53,read_word _ (frameBase a.b+16) cell53.fit]
    exact c.locals.successor
  have ptr54 : u54.regs.rcx = recordPtr a.b node := addr
  have val54 : u54.regs.rdx = BitVec.ofNat 64 g.successor := successor
  let u55 := op488911 u54
  have r54 := site54 e p54
  obtain ⟨f54,mem54⟩ := store_at e p54.frame (t := u55) (w := BitVec.ofNat 64 g.successor)
    (.inr (.inl room.head.hit)) (by
      change u54.mem.writeSize .q (u54.regs.rcx+0) (u54.regs.rdx) = _
      rw [ptr54,val54,zero])
  have p55 : At a u55 189 := by
    refine ⟨?_,p.live,f54⟩
    change u54.rip + 3 = _
    rw [p54.pc,BitVec.add_assoc];rfl
  obtain ⟨arena54,stack54⟩ := room.head.store e.geometry it.arena room.successor mem54
  have ptr55 : u55.regs.rcx = recordPtr a.b node := addr
  have val55 : u55.regs.r12 = BitVec.ofNat 64 g.start := it.position
  let u56 := op4c896108 u55
  have r55 := site55 e p55
  obtain ⟨f55,mem55⟩ := store_at e p55.frame (t := u56) (w := BitVec.ofNat 64 g.start)
    (.inr (.inl room.offset.hit)) (by
      change u55.mem.writeSize .q (u55.regs.rcx+8) (u55.regs.r12) = _
      rw [ptr55,val55])
  have p56 : At a u56 193 := by
    refine ⟨?_,p.live,f55⟩
    change u55.rip + 4 = _
    rw [p55.pc,BitVec.add_assoc];rfl
  obtain ⟨arena55,stack55⟩ := room.offset.store e.geometry arena54 room.startFits mem55
  let u57 := op488b542418 u56
  have r56 := site56 e p56
  have p57 : At a u57 198 := by
    refine ⟨?_,p.live,sameFrame (s := u56) (t := u57) p56.frame rfl⟩
    change u56.rip + 5 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have cell56 := localCell e (d := 24) (by decide) (by decide)
  have sp56 : u56.regs.rsp = frameBase a.b := h.stack
  have stop : u57.regs.rdx = BitVec.ofNat 64 g.stop := by
    change u56.mem.readSize .q (u56.regs.rsp+24) = _
    rw [sp56,read_word _ (frameBase a.b+24) cell56.fit]
    exact ((stack54.trans stack55) _ cell56.read).trans c.locals.stop
  let u58 := op4c29e2 u57
  have r57 := site57 e p57
  have p58 : At a u58 201 := by
    refine ⟨?_,p.live,sameFrame (s := u57) (t := u58) p57.frame rfl⟩
    change u57.rip + 3 = _
    rw [p57.pc,BitVec.add_assoc]
    rfl
  have len : u58.regs.rdx = BitVec.ofNat 64 g.length := by
    change u57.regs.rdx - u57.regs.r12 = _
    have high : u57.regs.rdx = BitVec.ofNat 64 g.stop := stop
    have low : u57.regs.r12 = BitVec.ofNat 64 g.start := it.position
    rw [high,low,lengthWord room.next]
  have ptr58 : u58.regs.rcx = recordPtr a.b node := addr
  have val58 : u58.regs.rdx = BitVec.ofNat 64 g.length := len
  let u59 := op48895110 u58
  have r58 := site58 e p58
  obtain ⟨f58,mem58⟩ := store_at e p58.frame (t := u59) (w := BitVec.ofNat 64 g.length)
    (.inr (.inl room.count.hit)) (by
      change u58.mem.writeSize .q (u58.regs.rcx+16) (u58.regs.rdx) = _
      rw [ptr58,val58])
  have p59 : At a u59 205 := by
    refine ⟨?_,p.live,f58⟩
    change u58.rip + 4 = _
    rw [p58.pc,BitVec.add_assoc];rfl
  obtain ⟨arena58,stack58⟩ := room.count.store e.geometry arena55 room.lengthFits mem58
  have ptr59 : u59.regs.rbp = recordPtr a.b g.link := it.link
  have val59 : u59.regs.rax = BitVec.ofNat 64 node := c.successor
  let u60 := op48894500 u59
  have r59 := site59 e p59
  obtain ⟨f59,mem59⟩ := store_at e p59.frame (t := u60) (w := BitVec.ofNat 64 node)
    (.inr (.inl room.link.hit)) (by
      change u59.mem.writeSize .q (u59.regs.rbp+0) (u59.regs.rax) = _
      rw [ptr59,val59,zero])
  have p60 : At a u60 209 := by
    refine ⟨?_,p.live,f59⟩
    change u59.rip + 4 = _
    rw [p59.pc,BitVec.add_assoc];rfl
  obtain ⟨arena59,stack59⟩ := room.link.store e.geometry arena58 room.addr mem59
  let u61 := op4889cd u60
  have r60 := site60 e p60
  have p61 : At a u61 212 := by
    refine ⟨?_,p.live,sameFrame (s := u60) (t := u61) p60.frame rfl⟩
    change u60.rip + 3 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  let u62 := op4883c118 u61
  have r61 := site61 e p61
  have p62 : At a u62 216 := by
    refine ⟨?_,p.live,sameFrame (s := u61) (t := u62) p61.frame rfl⟩
    change u61.rip + 4 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  have run := r52.append (r53.append (r54.append (r55.append (r56.append (r57.append (r58.append (r59.append (r60.append (r61)))))))))
  simp only [observe,List.cons_append,List.nil_append,zero,p.pc,p53.pc,sp53,p54.pc,ptr54,p55.pc,ptr55,p56.pc,sp56,p57.pc,p58.pc,ptr58,p59.pc,ptr59,p60.pc,p61.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false] at run
  have same : StackSame os.profile a.b (bytes s.mem) (bytes u62.mem) := (((stack54.trans stack55).trans stack58).trans stack59)
  have bank := StackBank e h.bank same
  refine ⟨u62,run,⟨⟨p62,h.stack,bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,addr,arena59⟩,
    StackLocals (t := u62) e c.locals same,?_,len⟩
  change u53.regs.rcx + 24 = _
  rw [addr]

end Quic.SegmentAdd.X86_64
