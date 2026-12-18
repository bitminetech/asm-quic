import Proofs.QuicDerTimeRISCV64Byte

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.DerTime.Registered
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg patch mappedRead)
open Quic.StreamFree.Registered (submem subvalid)
open Quic.Put24.Contract (Load)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine} {n i : Nat}

theorem stageBase (b : Buffers) : b.stage .linuxRV = frameBase b + 112 := rfl

theorem frameByte (f : Framed a s) (frame : CallFrame a t)
    (v u : Address) (ok : canWrite a.b v 1)
    (eq : bytes a t = transfer (bytes a s) u v 1) : Framed a t := by
  refine ⟨frame,?_⟩
  intro j away
  rw [eq, ← f.2 _ away,transfer,if_neg]
  intro hit
  exact ok.2.2.elim (fun h => away.1 (submem h hit)) (fun h => away.2 (submem h hit))

def copyLog0 (b : Buffers) (n i : Nat) : List Event :=
  [⟨b.entry + 104,4,[(.read,fromField b n i 0,1)]⟩,
   ⟨b.entry + 108,4,[(.write,toStage .linuxRV b 0,1)]⟩]

theorem copy0 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (fit : 0+1 ≤ count n i) (it : Iteration a s n i 104)
    (sofar : Copied .linuxRV a.b (piece a.input n i) 0 (bytes a s)) :
    ∃ t, Runs a (copyLog0 a.b n i) s t ∧ Iteration a t n i 112 ∧
      Copied .linuxRV a.b (piece a.input n i) 1 (bytes a t) := by
  have g := e.geometry
  let src := fromField a.b n i 0
  let dst := toStage .linuxRV a.b 0
  have rd : canRead a.b src 1 := ⟨.inl rfl,Nat.mod_one _,
    .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))⟩
  have room := g.copyArea (k := 0) (w := 1) (by decide)
  have wr : canWrite a.b dst 1 := ⟨.inl rfl,Nat.mod_one _,.inr room⟩
  have p : At (a := a) load s 104 := ⟨by rw [←e.link.current]; exact it.pc,it.frame.1⟩
  obtain ⟨first,m⟩ := one_load1 e p (by decide) (src := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ it.cursor.pos 0 rfl
    src rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let data := (mappedRead a.physical s src).zeroExtend 64
  let u := regStep load.actualEntry 104 s 5 data
  change At (a := a) load u 108 at m
  have sp : HasWord u 2 (frameBase a.b) := it.stack.regKeep (by decide)
  have eq : frameBase a.b + sign_extend (m := 64) (120 : BitVec 12) = dst := by
    unfold dst toStage
    rw [stageBase,BitVec.add_assoc]
    rfl
  obtain ⟨last,out⟩ := one_store1 e m (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ data dst sp
    (word_set (validReg _ (by decide)) _) 120 rfl eq wr (Nat.mod_one _)
  let v := storeStep load.actualEntry 108 u (a.physical dst) 1 (data.setWidth 8)
  change At (a := a) load v 112 at out
  have moveEq : bytes a v = Registered.move .linuxRV a.b n i 0 1 (bytes a s) := by
    have narrow : data.setWidth 8 = mappedRead a.physical s src := by simp [data]
    unfold v
    rw [narrow]
    exact copyByte (s := s) e src dst wr (subvalid g.scratch room)
  have frame := frameByte it.frame out.frame dst src wr moveEq
  have change : Work .linuxRV a.b (bytes a s) (bytes a v) := by
    rw [moveEq]
    exact Work.stage (k := 0) (w := 1) (by decide) (transfer_work g (by decide))
  refine ⟨v,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,?_,frame,sp.storeKeep⟩,?_⟩
  · have path := first.append last
    have val : reg s .x9 = position a.b n i := by
      have val : s.regs.get? .x9 = some (position a.b n i) := it.cursor.pos
      simp [reg,val]
    have dest : frameBase a.b + 120 = dst := eq
    simp only [observe,e.width,List.cons_append,List.nil_append,val,reg2 sp,dest] at path
    unfold copyLog0
    rw [e.link.current]
    unfold fromField
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero]
    exact path
  · constructor
    · exact (it.cursor.pos.regKeep (by decide)).storeKeep
    · exact (it.cursor.width.regKeep (by decide)).storeKeep
    · exact (it.cursor.ptr.regKeep (by decide)).storeKeep
    · exact (it.cursor.stop.regKeep (by decide)).storeKeep
    · exact (it.cursor.tag.regKeep (by decide)).storeKeep
    · exact (it.cursor.out.regKeep (by decide)).storeKeep
  · rw [e.link.current]; exact out.pc
  · rw [moveEq]
    exact sofar.move g e.source it.bank.view sh hi fit (by decide)

def copyLog1 (b : Buffers) (n i : Nat) : List Event :=
  [⟨b.entry + 112,4,[(.read,fromField b n i 1,1)]⟩,
   ⟨b.entry + 116,4,[(.write,toStage .linuxRV b 1,1)]⟩]

theorem copy1 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (fit : 1+1 ≤ count n i) (it : Iteration a s n i 112)
    (sofar : Copied .linuxRV a.b (piece a.input n i) 1 (bytes a s)) :
    ∃ t, Runs a (copyLog1 a.b n i) s t ∧ Iteration a t n i 120 ∧
      Copied .linuxRV a.b (piece a.input n i) 2 (bytes a t) := by
  have g := e.geometry
  let src := fromField a.b n i 1
  let dst := toStage .linuxRV a.b 1
  have rd : canRead a.b src 1 := ⟨.inl rfl,Nat.mod_one _,
    .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))⟩
  have room := g.copyArea (k := 1) (w := 1) (by decide)
  have wr : canWrite a.b dst 1 := ⟨.inl rfl,Nat.mod_one _,.inr room⟩
  have p : At (a := a) load s 112 := ⟨by rw [←e.link.current]; exact it.pc,it.frame.1⟩
  obtain ⟨first,m⟩ := one_load1 e p (by decide) (src := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ it.cursor.pos 1 rfl
    src rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let data := (mappedRead a.physical s src).zeroExtend 64
  let u := regStep load.actualEntry 112 s 5 data
  change At (a := a) load u 116 at m
  have sp : HasWord u 2 (frameBase a.b) := it.stack.regKeep (by decide)
  have eq : frameBase a.b + sign_extend (m := 64) (121 : BitVec 12) = dst := by
    unfold dst toStage
    rw [stageBase,BitVec.add_assoc]
    rfl
  obtain ⟨last,out⟩ := one_store1 e m (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ data dst sp
    (word_set (validReg _ (by decide)) _) 121 rfl eq wr (Nat.mod_one _)
  let v := storeStep load.actualEntry 116 u (a.physical dst) 1 (data.setWidth 8)
  change At (a := a) load v 120 at out
  have moveEq : bytes a v = Registered.move .linuxRV a.b n i 1 1 (bytes a s) := by
    have narrow : data.setWidth 8 = mappedRead a.physical s src := by simp [data]
    unfold v
    rw [narrow]
    exact copyByte (s := s) e src dst wr (subvalid g.scratch room)
  have frame := frameByte it.frame out.frame dst src wr moveEq
  have change : Work .linuxRV a.b (bytes a s) (bytes a v) := by
    rw [moveEq]
    exact Work.stage (k := 1) (w := 1) (by decide) (transfer_work g (by decide))
  refine ⟨v,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,?_,frame,sp.storeKeep⟩,?_⟩
  · have path := first.append last
    have val : reg s .x9 = position a.b n i := by
      have val : s.regs.get? .x9 = some (position a.b n i) := it.cursor.pos
      simp [reg,val]
    have dest : frameBase a.b + 121 = dst := eq
    simp only [observe,e.width,List.cons_append,List.nil_append,val,reg2 sp,dest] at path
    unfold copyLog1
    rw [e.link.current]
    exact path
  · constructor
    · exact (it.cursor.pos.regKeep (by decide)).storeKeep
    · exact (it.cursor.width.regKeep (by decide)).storeKeep
    · exact (it.cursor.ptr.regKeep (by decide)).storeKeep
    · exact (it.cursor.stop.regKeep (by decide)).storeKeep
    · exact (it.cursor.tag.regKeep (by decide)).storeKeep
    · exact (it.cursor.out.regKeep (by decide)).storeKeep
  · rw [e.link.current]; exact out.pc
  · rw [moveEq]
    exact sofar.move g e.source it.bank.view sh hi fit (by decide)

def copyLog2 (b : Buffers) (n i : Nat) : List Event :=
  [⟨b.entry + 126,4,[(.read,fromField b n i 2,1)]⟩,
   ⟨b.entry + 130,4,[(.write,toStage .linuxRV b 2,1)]⟩]

theorem copy2 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (fit : 2+1 ≤ count n i) (it : Iteration a s n i 126)
    (sofar : Copied .linuxRV a.b (piece a.input n i) 2 (bytes a s)) :
    ∃ t, Runs a (copyLog2 a.b n i) s t ∧ Iteration a t n i 134 ∧
      Copied .linuxRV a.b (piece a.input n i) 3 (bytes a t) := by
  have g := e.geometry
  let src := fromField a.b n i 2
  let dst := toStage .linuxRV a.b 2
  have rd : canRead a.b src 1 := ⟨.inl rfl,Nat.mod_one _,
    .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))⟩
  have room := g.copyArea (k := 2) (w := 1) (by decide)
  have wr : canWrite a.b dst 1 := ⟨.inl rfl,Nat.mod_one _,.inr room⟩
  have p : At (a := a) load s 126 := ⟨by rw [←e.link.current]; exact it.pc,it.frame.1⟩
  obtain ⟨first,m⟩ := one_load1 e p (by decide) (src := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ it.cursor.pos 2 rfl
    src rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let data := (mappedRead a.physical s src).zeroExtend 64
  let u := regStep load.actualEntry 126 s 5 data
  change At (a := a) load u 130 at m
  have sp : HasWord u 2 (frameBase a.b) := it.stack.regKeep (by decide)
  have eq : frameBase a.b + sign_extend (m := 64) (122 : BitVec 12) = dst := by
    unfold dst toStage
    rw [stageBase,BitVec.add_assoc]
    rfl
  obtain ⟨last,out⟩ := one_store1 e m (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ data dst sp
    (word_set (validReg _ (by decide)) _) 122 rfl eq wr (Nat.mod_one _)
  let v := storeStep load.actualEntry 130 u (a.physical dst) 1 (data.setWidth 8)
  change At (a := a) load v 134 at out
  have moveEq : bytes a v = Registered.move .linuxRV a.b n i 2 1 (bytes a s) := by
    have narrow : data.setWidth 8 = mappedRead a.physical s src := by simp [data]
    unfold v
    rw [narrow]
    exact copyByte (s := s) e src dst wr (subvalid g.scratch room)
  have frame := frameByte it.frame out.frame dst src wr moveEq
  have change : Work .linuxRV a.b (bytes a s) (bytes a v) := by
    rw [moveEq]
    exact Work.stage (k := 2) (w := 1) (by decide) (transfer_work g (by decide))
  refine ⟨v,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,?_,frame,sp.storeKeep⟩,?_⟩
  · have path := first.append last
    have val : reg s .x9 = position a.b n i := by
      have val : s.regs.get? .x9 = some (position a.b n i) := it.cursor.pos
      simp [reg,val]
    have dest : frameBase a.b + 122 = dst := eq
    simp only [observe,e.width,List.cons_append,List.nil_append,val,reg2 sp,dest] at path
    unfold copyLog2
    rw [e.link.current]
    exact path
  · constructor
    · exact (it.cursor.pos.regKeep (by decide)).storeKeep
    · exact (it.cursor.width.regKeep (by decide)).storeKeep
    · exact (it.cursor.ptr.regKeep (by decide)).storeKeep
    · exact (it.cursor.stop.regKeep (by decide)).storeKeep
    · exact (it.cursor.tag.regKeep (by decide)).storeKeep
    · exact (it.cursor.out.regKeep (by decide)).storeKeep
  · rw [e.link.current]; exact out.pc
  · rw [moveEq]
    exact sofar.move g e.source it.bank.view sh hi fit (by decide)

def copyLog3 (b : Buffers) (n i : Nat) : List Event :=
  [⟨b.entry + 134,4,[(.read,fromField b n i 3,1)]⟩,
   ⟨b.entry + 138,4,[(.write,toStage .linuxRV b 3,1)]⟩]

theorem copy3 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (fit : 3+1 ≤ count n i) (it : Iteration a s n i 134)
    (sofar : Copied .linuxRV a.b (piece a.input n i) 3 (bytes a s)) :
    ∃ t, Runs a (copyLog3 a.b n i) s t ∧ Iteration a t n i 142 ∧
      Copied .linuxRV a.b (piece a.input n i) 4 (bytes a t) := by
  have g := e.geometry
  let src := fromField a.b n i 3
  let dst := toStage .linuxRV a.b 3
  have rd : canRead a.b src 1 := ⟨.inl rfl,Nat.mod_one _,
    .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))⟩
  have room := g.copyArea (k := 3) (w := 1) (by decide)
  have wr : canWrite a.b dst 1 := ⟨.inl rfl,Nat.mod_one _,.inr room⟩
  have p : At (a := a) load s 134 := ⟨by rw [←e.link.current]; exact it.pc,it.frame.1⟩
  obtain ⟨first,m⟩ := one_load1 e p (by decide) (src := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ it.cursor.pos 3 rfl
    src rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  let data := (mappedRead a.physical s src).zeroExtend 64
  let u := regStep load.actualEntry 134 s 5 data
  change At (a := a) load u 138 at m
  have sp : HasWord u 2 (frameBase a.b) := it.stack.regKeep (by decide)
  have eq : frameBase a.b + sign_extend (m := 64) (123 : BitVec 12) = dst := by
    unfold dst toStage
    rw [stageBase,BitVec.add_assoc]
    rfl
  obtain ⟨last,out⟩ := one_store1 e m (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ data dst sp
    (word_set (validReg _ (by decide)) _) 123 rfl eq wr (Nat.mod_one _)
  let v := storeStep load.actualEntry 138 u (a.physical dst) 1 (data.setWidth 8)
  change At (a := a) load v 142 at out
  have moveEq : bytes a v = Registered.move .linuxRV a.b n i 3 1 (bytes a s) := by
    have narrow : data.setWidth 8 = mappedRead a.physical s src := by simp [data]
    unfold v
    rw [narrow]
    exact copyByte (s := s) e src dst wr (subvalid g.scratch room)
  have frame := frameByte it.frame out.frame dst src wr moveEq
  have change : Work .linuxRV a.b (bytes a s) (bytes a v) := by
    rw [moveEq]
    exact Work.stage (k := 3) (w := 1) (by decide) (transfer_work g (by decide))
  refine ⟨v,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,?_,frame,sp.storeKeep⟩,?_⟩
  · have path := first.append last
    have val : reg s .x9 = position a.b n i := by
      have val : s.regs.get? .x9 = some (position a.b n i) := it.cursor.pos
      simp [reg,val]
    have dest : frameBase a.b + 123 = dst := eq
    simp only [observe,e.width,List.cons_append,List.nil_append,val,reg2 sp,dest] at path
    unfold copyLog3
    rw [e.link.current]
    exact path
  · constructor
    · exact (it.cursor.pos.regKeep (by decide)).storeKeep
    · exact (it.cursor.width.regKeep (by decide)).storeKeep
    · exact (it.cursor.ptr.regKeep (by decide)).storeKeep
    · exact (it.cursor.stop.regKeep (by decide)).storeKeep
    · exact (it.cursor.tag.regKeep (by decide)).storeKeep
    · exact (it.cursor.out.regKeep (by decide)).storeKeep
  · rw [e.link.current]; exact out.pc
  · rw [moveEq]
    exact sofar.move g e.source it.bank.view sh hi fit (by decide)

end Quic.DerTime.RISCV64
