import Proofs.QuicSegmentAddRISCV64Record


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


set_option maxHeartbeats 800000 in
theorem publishHeader (e : Loaded load a) {m : Bytes} {g : Gap} {node : Nat}
    (room : Space a.b a.x.request g node) (c : Reply a s m g node 140) :
    ∃ t, Runs a (headerLog a.b g node) s t ∧ StartCopy a t m g node := by
  have it := c.iter
  have h := it.active
  have p50 : At (a := a) load s 140 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have zero : ∀ x : Address, x + 0 = x := fun _ => BitVec.add_zero _
  have lhs50 : HasWord s 25 (a.b.state) := it.state
  have rhs50 : HasWord s 10 (BitVec.ofNat 64 node) := c.successor
  obtain ⟨r50,p51⟩ := one_add e p50 (by decide) (lhs := 25) (rhs := 10) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs50 rhs50 rfl
  let u51 := regStep load.actualEntry 140 s 5 (a.b.state + BitVec.ofNat 64 node)
  change At (a := a) load u51 144 at p51
  have set50 : HasWord u51 5 (recordPtr a.b node) := word_set (n := 5) (validReg _ (by decide)) _
  have f51 : Framed a u51 := h.frame.mem p51.frame rfl
  have ptr51 : HasWord u51 5 (recordPtr a.b node) := set50
  have val51 : HasWord u51 23 (BitVec.ofNat 64 g.successor) := (c.locals.successor).regKeep (by decide)
  have wr51 : canWrite a.b (recordPtr a.b node) 8 := ⟨by decide,room.head.aligned,.inr (.inl room.head.hit)⟩
  obtain ⟨r51,p52⟩ := one_store8 e p51 (by decide) (base := 5) (src := 23)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ ptr51 val51 0 rfl (BitVec.add_zero _) wr51 room.head.aligned
  let u52 := storeStep load.actualEntry 144 u51 (a.physical (recordPtr a.b node)) 8 ((BitVec.ofNat 64 g.successor).setWidth 64)
  change At (a := a) load u52 148 at p52
  obtain ⟨f52,mem51⟩ := store_at e (s := u51) f51 p52.frame wr51
    (off := 144) (w := BitVec.ofNat 64 g.successor) rfl
  obtain ⟨arena51,stack51⟩ := room.head.store e.geometry it.arena room.successor mem51
  have see51 : reg u51 .x5 = recordPtr a.b node := by
    have val : u51.regs.get? .x5 = some (recordPtr a.b node) := ptr51
    simp [reg,val]
  have ptr52 : HasWord u52 5 (recordPtr a.b node) := (set50).storeKeep
  have val52 : HasWord u52 19 (BitVec.ofNat 64 g.start) := ((it.position).regKeep (by decide)).storeKeep
  have wr52 : canWrite a.b (recordPtr a.b node + 8) 8 := ⟨by decide,room.offset.aligned,.inr (.inl room.offset.hit)⟩
  obtain ⟨r52,p53⟩ := one_store8 e p52 (by decide) (base := 5) (src := 19)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ ptr52 val52 8 rfl rfl wr52 room.offset.aligned
  let u53 := storeStep load.actualEntry 148 u52 (a.physical (recordPtr a.b node + 8)) 8 ((BitVec.ofNat 64 g.start).setWidth 64)
  change At (a := a) load u53 152 at p53
  obtain ⟨f53,mem52⟩ := store_at e (s := u52) f52 p53.frame wr52
    (off := 148) (w := BitVec.ofNat 64 g.start) rfl
  obtain ⟨arena52,stack52⟩ := room.offset.store e.geometry arena51 room.startFits mem52
  have see52 : reg u52 .x5 = recordPtr a.b node := by
    have val : u52.regs.get? .x5 = some (recordPtr a.b node) := ptr52
    simp [reg,val]
  have lhs53 : HasWord u53 24 (BitVec.ofNat 64 g.stop) := (((c.locals.stop).regKeep (by decide)).storeKeep).storeKeep
  have rhs53 : HasWord u53 19 (BitVec.ofNat 64 g.start) := (((it.position).regKeep (by decide)).storeKeep).storeKeep
  obtain ⟨r53,p54⟩ := one_sub e p53 (by decide) (lhs := 24) (rhs := 19) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs53 rhs53 rfl
  rw [lengthWord room.next] at r53 p54
  let u54 := regStep load.actualEntry 152 u53 6 (BitVec.ofNat 64 g.length)
  change At (a := a) load u54 156 at p54
  have set53 : HasWord u54 6 (BitVec.ofNat 64 g.length) := word_set (n := 6) (validReg _ (by decide)) _
  have f54 : Framed a u54 := f53.mem p54.frame rfl
  have ptr54 : HasWord u54 5 (recordPtr a.b node) := (((set50).storeKeep).storeKeep).regKeep (by decide)
  have val54 : HasWord u54 6 (BitVec.ofNat 64 g.length) := set53
  have wr54 : canWrite a.b (recordPtr a.b node + 16) 8 := ⟨by decide,room.count.aligned,.inr (.inl room.count.hit)⟩
  obtain ⟨r54,p55⟩ := one_store8 e p54 (by decide) (base := 5) (src := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ ptr54 val54 16 rfl rfl wr54 room.count.aligned
  let u55 := storeStep load.actualEntry 156 u54 (a.physical (recordPtr a.b node + 16)) 8 ((BitVec.ofNat 64 g.length).setWidth 64)
  change At (a := a) load u55 160 at p55
  obtain ⟨f55,mem54⟩ := store_at e (s := u54) f54 p55.frame wr54
    (off := 156) (w := BitVec.ofNat 64 g.length) rfl
  obtain ⟨arena54,stack54⟩ := room.count.store e.geometry arena52 room.lengthFits mem54
  have see54 : reg u54 .x5 = recordPtr a.b node := by
    have val : u54.regs.get? .x5 = some (recordPtr a.b node) := ptr54
    simp [reg,val]
  have ptr55 : HasWord u55 22 (recordPtr a.b g.link) := (((((it.link).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).storeKeep
  have val55 : HasWord u55 10 (BitVec.ofNat 64 node) := (((((c.successor).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).storeKeep
  have wr55 : canWrite a.b (recordPtr a.b g.link) 8 := ⟨by decide,room.link.aligned,.inr (.inl room.link.hit)⟩
  obtain ⟨r55,p56⟩ := one_store8 e p55 (by decide) (base := 22) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ ptr55 val55 0 rfl (BitVec.add_zero _) wr55 room.link.aligned
  let u56 := storeStep load.actualEntry 160 u55 (a.physical (recordPtr a.b g.link)) 8 ((BitVec.ofNat 64 node).setWidth 64)
  change At (a := a) load u56 164 at p56
  obtain ⟨f56,mem55⟩ := store_at e (s := u55) f55 p56.frame wr55
    (off := 160) (w := BitVec.ofNat 64 node) rfl
  obtain ⟨arena55,stack55⟩ := room.link.store e.geometry arena54 room.addr mem55
  have see55 : reg u55 .x22 = recordPtr a.b g.link := by
    have val : u55.regs.get? .x22 = some (recordPtr a.b g.link) := ptr55
    simp [reg,val]
  have rhs56 : HasWord u56 5 (recordPtr a.b node) := (((((set50).storeKeep).storeKeep).regKeep (by decide)).storeKeep).storeKeep
  obtain ⟨r56,p57⟩ := one_add e p56 (by decide) (lhs := 0) (rhs := 5) (dst := 22)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs56 rfl
  rw [show (0 : Address) + (recordPtr a.b node) = recordPtr a.b node from BitVec.zero_add _] at r56 p57
  let u57 := regStep load.actualEntry 164 u56 22 (recordPtr a.b node)
  change At (a := a) load u57 166 at p57
  have set56 : HasWord u57 22 (recordPtr a.b node) := word_set (n := 22) (validReg _ (by decide)) _
  have f57 : Framed a u57 := f56.mem p57.frame rfl
  have lhs57 : HasWord u57 5 (recordPtr a.b node) := ((((((set50).storeKeep).storeKeep).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)
  obtain ⟨r57,p58⟩ := one_addi e p57 (by decide) (src := 5) (dst := 5) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs57 24 rfl
  let u58 := regStep load.actualEntry 166 u57 5 (recordPtr a.b node + 24)
  change At (a := a) load u58 168 at p58
  have set57 : HasWord u58 5 (recordPtr a.b node + 24) := word_set (n := 5) (validReg _ (by decide)) _
  have f58 : Framed a u58 := f57.mem p58.frame rfl
  have run := r50.append (r51.append (r52.append (r53.append (r54.append (r55.append (r56.append (r57)))))))
  simp only [observe,e.width,List.cons_append,List.nil_append,see51,see52,see54,see55,zero] at run
  have same : StackSame .linuxRV a.b (bytes a s) (bytes a u58) := (((stack51.trans stack52).trans stack54).trans stack55)
  have bank := StackBank e h.bank same
  refine ⟨u58,?_,⟨⟨?_,f58,?_,bank,?_⟩,?_,?_,?_,?_,?_,arena55⟩,⟨?_,?_⟩,?_,?_⟩
  · unfold headerLog;rw [e.entry];exact run
  · rw [e.entry];exact p58.pc
  · exact ((((((((h.stack).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).regKeep (by decide)
  · exact ((((((((h.out).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).regKeep (by decide)
  · exact ((((((((it.state).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).regKeep (by decide)
  · exact ((((((((it.limit).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).regKeep (by decide)
  · exact ((((((((it.position).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).regKeep (by decide)
  · exact ((((((((it.source).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).regKeep (by decide)
  · exact (set56).regKeep (by decide)
  · exact ((((((((c.locals.successor).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).regKeep (by decide)
  · exact ((((((((c.locals.stop).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).storeKeep).storeKeep).regKeep (by decide)).regKeep (by decide)
  · exact set57
  · exact ((((set53).storeKeep).storeKeep).regKeep (by decide)).regKeep (by decide)

end Quic.SegmentAdd.RISCV64
