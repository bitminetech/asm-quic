import Proofs.QuicSegmentAddARM64Record


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


set_option maxHeartbeats 800000 in
theorem publishHeader (e : Loaded load a) {m : Bytes} {g : Gap} {node : Nat}
    (room : Space a.b a.x.request g node) (c : Reply a s m g node 184) :
    ∃ t, Runs a (headerLog a.b g node) s t ∧ StartCopy a t m g node := by
  have it := c.iter
  have h := it.active
  have p := h.atPC
  have zero : ∀ x : Address, x + 0 = x := fun _ => BitVec.add_zero _
  let u47 := op8b000369 s
  have r46 := site46 e p
  have p47 : At a u47 188 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr : reg u47 9 = recordPtr a.b node := by
    change reg s 27 + reg s 0 = _
    rw [it.state,c.successor];rfl
  have ptr47 : reg u47 9 = recordPtr a.b node := addr
  have val47 : reg u47 25 = BitVec.ofNat 64 g.successor := c.locals.successor
  let u48 := opf9000139 u47
  have r47 := site47 e p47 (p47.frame.write e _ _ (.inr (.inl (by
    rw [ptr47,zero];exact room.head.hit))))
  obtain ⟨f47,mem47⟩ := store_at e p47.frame (t := u48) (w := BitVec.ofNat 64 g.successor)
    (.inr (.inl room.head.hit)) (by
      change u47.mem.write64 (reg u47 9+0) (reg u47 25) = _
      rw [ptr47,val47,zero])
  have p48 : At a u48 192 := by
    refine ⟨?_,p.live,f47⟩
    change u47.pc + 4 = _
    rw [p47.pc,BitVec.add_assoc];rfl
  obtain ⟨arena47,stack47⟩ := room.head.store e.geometry it.arena room.successor mem47
  have ptr48 : reg u48 9 = recordPtr a.b node := addr
  have val48 : reg u48 21 = BitVec.ofNat 64 g.start := it.position
  let u49 := opf9000535 u48
  have r48 := site48 e p48 (p48.frame.write e _ _ (.inr (.inl (by
    rw [ptr48];exact room.offset.hit))))
  obtain ⟨f48,mem48⟩ := store_at e p48.frame (t := u49) (w := BitVec.ofNat 64 g.start)
    (.inr (.inl room.offset.hit)) (by
      change u48.mem.write64 (reg u48 9+8) (reg u48 21) = _
      rw [ptr48,val48])
  have p49 : At a u49 196 := by
    refine ⟨?_,p.live,f48⟩
    change u48.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc];rfl
  obtain ⟨arena48,stack48⟩ := room.offset.store e.geometry arena47 room.startFits mem48
  let u50 := opcb15034a u49
  have r49 := site49 e p49
  have p50 : At a u50 200 := by
    refine ⟨?_,p49.live,p49.frame⟩
    change u49.pc + 4 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have len : reg u50 10 = BitVec.ofNat 64 g.length := by
    change reg u49 26 - reg u49 21 = _
    have high : reg u49 26 = BitVec.ofNat 64 g.stop := c.locals.stop
    have low : reg u49 21 = BitVec.ofNat 64 g.start := it.position
    rw [high,low,lengthWord room.next]
  have ptr50 : reg u50 9 = recordPtr a.b node := addr
  have val50 : reg u50 10 = BitVec.ofNat 64 g.length := len
  let u51 := opf900092a u50
  have r50 := site50 e p50 (p50.frame.write e _ _ (.inr (.inl (by
    rw [ptr50];exact room.count.hit))))
  obtain ⟨f50,mem50⟩ := store_at e p50.frame (t := u51) (w := BitVec.ofNat 64 g.length)
    (.inr (.inl room.count.hit)) (by
      change u50.mem.write64 (reg u50 9+16) (reg u50 10) = _
      rw [ptr50,val50])
  have p51 : At a u51 204 := by
    refine ⟨?_,p.live,f50⟩
    change u50.pc + 4 = _
    rw [p50.pc,BitVec.add_assoc];rfl
  obtain ⟨arena50,stack50⟩ := room.count.store e.geometry arena48 room.lengthFits mem50
  have ptr51 : reg u51 24 = recordPtr a.b g.link := it.link
  have val51 : reg u51 0 = BitVec.ofNat 64 node := c.successor
  let u52 := opf9000300 u51
  have r51 := site51 e p51 (p51.frame.write e _ _ (.inr (.inl (by
    rw [ptr51,zero];exact room.link.hit))))
  obtain ⟨f51,mem51⟩ := store_at e p51.frame (t := u52) (w := BitVec.ofNat 64 node)
    (.inr (.inl room.link.hit)) (by
      change u51.mem.write64 (reg u51 24+0) (reg u51 0) = _
      rw [ptr51,val51,zero])
  have p52 : At a u52 208 := by
    refine ⟨?_,p.live,f51⟩
    change u51.pc + 4 = _
    rw [p51.pc,BitVec.add_assoc];rfl
  obtain ⟨arena51,stack51⟩ := room.link.store e.geometry arena50 room.addr mem51
  let u53 := opaa0903f8 u52
  have r52 := site52 e p52
  have p53 : At a u53 212 := by
    refine ⟨?_,p52.live,p52.frame⟩
    change u52.pc + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  let u54 := op91006129 u53
  have r53 := site53 e p53
  have p54 : At a u54 216 := by
    refine ⟨?_,p53.live,p53.frame⟩
    change u53.pc + 4 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  have run := r46.append (r47.append (r48.append (r49.append (r50.append (r51.append (r52.append (r53)))))))
  simp only [observe,List.cons_append,List.nil_append,zero,ptr47,ptr48,ptr50,ptr51] at run
  have same : StackSame os.profile a.b (bytes s.mem) (bytes u54.mem) := (((stack47.trans stack48).trans stack50).trans stack51)
  have bank := StackBank e h.bank same
  refine ⟨u54,run,⟨⟨p54,h.stack,bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,addr,arena51⟩,
    ⟨c.locals.successor,c.locals.stop⟩,?_,len⟩
  change reg u47 9 + 24 = _
  rw [addr]

end Quic.SegmentAdd.ARM64
