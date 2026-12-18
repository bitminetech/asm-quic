import Proofs.QuicOnStreamFrameRISCV64Arithmetic

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Epilogue (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) (e : Loaded load a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) load s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩

def Initialized (s : RAMMachine) := ∀ j ∈ [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
    .x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31], (s.regs.get? j).isSome = true

theorem Initialized.write {base v : Address} {off dst : Nat} (h : Initialized s) :
    Initialized (regStep base off s dst v) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl; contradiction
  have np : j ≠ .nextPC := by rintro rfl; contradiction
  unfold regStep stage
  rw [read_put_other _ _ _ _ pc]
  by_cases w : j = xreg dst
  · subst j
    simp only [read_put,Option.isSome_some]
  rw [read_put_other _ _ _ _ w, read_put_other _ _ _ _ np]
  exact h j hj

structure Prepared (a : Invocation) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  state : HasWord s 9 a.b.state
  output : HasWord s 20 a.b.output
  inputAddr : HasWord s 18 a.b.request
  payload : HasWord s 19 a.b.data
  offset : HasWord s 21 (first a.input)
  stop : HasWord s 22 (Registered.stop a.input)
  arg : HasWord s 10 a.b.state
  req : HasWord s 11 a.b.request
  initialized : Initialized s

def sumLog (p : Buffers) : List Event :=
  [⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 30, 2, []⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 34, 2, []⟩,
   ⟨p.entry + 36, 4, [(.read, p.request + 16, 8)]⟩,
   ⟨p.entry + 40, 4, [(.read, p.request + 24, 8)]⟩,
   ⟨p.entry + 44, 4, []⟩]

theorem sum (e : Loaded load a) (c : Pushed a s 13 28) :
    ∃ t, Runs a (sumLog (buffers a)) s t ∧ Prepared a t ∧ At (a := a) load t 48 ∧
      decide ((stop a.input).toNat < (first a.input).toNat) = decide (2^64 ≤ a.input.size.stop) := by
  obtain ⟨view,spill⟩ := c.saving.done
  have lo := requestCell e.geometry 16 (by decide) (by decide)
  have hi := requestCell e.geometry 24 (by decide) (by decide)
  have p14 : At (a := a) load s 28 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have init : Initialized s := by
    intro j hj
    by_cases sp : j = .x2
    · subst j; rw [show s.regs.get? .x2 = some _ from c.sp]; rfl
    rw [c.kept j (by rintro rfl; contradiction) (by rintro rfl; contradiction) sp]
    exact e.registers j hj
  have state : HasWord s 10 a.b.state :=
    (c.kept .x10 (by decide) (by decide) (by decide)).trans e.state
  have request : HasWord s 11 a.b.request :=
    (c.kept .x11 (by decide) (by decide) (by decide)).trans e.request
  have data : HasWord s 12 a.b.data :=
    (c.kept .x12 (by decide) (by decide) (by decide)).trans e.data
  have output : HasWord s 13 a.b.output :=
    (c.kept .x13 (by decide) (by decide) (by decide)).trans e.output
  have rhs14 : HasWord s 10 (a.b.state) := state
  obtain ⟨r14,p15⟩ := one_add e p14 (by decide) (lhs := 0) (rhs := 10) (dst := 9)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs14 rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r14 p15
  let u15 := regStep load.actualEntry 28 s 9 (a.b.state)
  change At (a := a) load u15 30 at p15
  have rhs15 : HasWord u15 11 (a.b.request) := (request).regKeep (by decide)
  obtain ⟨r15,p16⟩ := one_add e p15 (by decide) (lhs := 0) (rhs := 11) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs15 rfl
  rw [show (0 : Address) + (a.b.request) = a.b.request from BitVec.zero_add _] at r15 p16
  let u16 := regStep load.actualEntry 30 u15 18 (a.b.request)
  change At (a := a) load u16 32 at p16
  have rhs16 : HasWord u16 12 (a.b.data) := ((data).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r16,p17⟩ := one_add e p16 (by decide) (lhs := 0) (rhs := 12) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs16 rfl
  rw [show (0 : Address) + (a.b.data) = a.b.data from BitVec.zero_add _] at r16 p17
  let u17 := regStep load.actualEntry 32 u16 19 (a.b.data)
  change At (a := a) load u17 34 at p17
  have rhs17 : HasWord u17 13 (a.b.output) := (((output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r17,p18⟩ := one_add e p17 (by decide) (lhs := 0) (rhs := 13) (dst := 20)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs17 rfl
  rw [show (0 : Address) + (a.b.output) = a.b.output from BitVec.zero_add _] at r17 p18
  let u18 := regStep load.actualEntry 34 u17 20 (a.b.output)
  change At (a := a) load u18 36 at p18
  have x18 : HasWord u18 18 (a.b.request) := ((word_set (n := 18) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  have val18 : mappedBytes (mapping a u18) (a.b.request+16) 8 = (first a.input) :=
    (mappedWord (m := bytes a s) lo.fit rfl).trans (firstRead a.input view e.geometry)
  obtain ⟨r18,p19⟩ := one_load8 e p18 (by decide) (src := 18) (dst := 21)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x18 16 rfl
    (a.b.request+16) rfl ⟨by decide,lo.align,(.inl lo.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val18] at r18 p19
  have see18 : reg u18 .x18 = a.b.request := by
    have val : u18.regs.get? .x18 = some (a.b.request) := x18
    simp [reg,val]
  let u19 := regStep load.actualEntry 36 u18 21 (first a.input)
  change At (a := a) load u19 40 at p19
  have x19 : HasWord u19 18 (a.b.request) := (((word_set (n := 18) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val19 : mappedBytes (mapping a u19) (a.b.request+24) 8 = (count a.input) :=
    (mappedWord (m := bytes a s) hi.fit rfl).trans (countRead a.input view e.geometry)
  obtain ⟨r19,p20⟩ := one_load8 e p19 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x19 24 rfl
    (a.b.request+24) rfl ⟨by decide,hi.align,(.inl hi.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val19] at r19 p20
  have see19 : reg u19 .x18 = a.b.request := by
    have val : u19.regs.get? .x18 = some (a.b.request) := x19
    simp [reg,val]
  let u20 := regStep load.actualEntry 40 u19 5 (count a.input)
  change At (a := a) load u20 44 at p20
  have lhs20 : HasWord u20 21 (first a.input) := (word_set (n := 21) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs20 : HasWord u20 5 (count a.input) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r20,p21⟩ := one_add e p20 (by decide) (lhs := 21) (rhs := 5) (dst := 22)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs20 rhs20 rfl
  let u21 := regStep load.actualEntry 44 u20 22 (first a.input + count a.input)
  change At (a := a) load u21 48 at p21
  have run := r14.append (r15.append (r16.append (r17.append (r18.append (r19.append (r20))))))
  simp only [observe,see18,see19,e.width,e.entry,List.nil_append,List.cons_append] at run
  have endPos : HasWord u21 22 (stop a.input) := by
    rw [← stopEq]
    exact word_set (validReg _ (by decide)) _
  refine ⟨u21,?_,⟨⟨c.frame.mem p21.frame rfl,view,spill,
    (((((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)⟩,
    ((((((word_set (n := 9) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((word_set (n := 20) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((((word_set (n := 18) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((((word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((word_set (n := 21) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide),
    endPos,
    (((((((state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((((((request).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    init.write.write.write.write.write.write.write⟩,p21,?_⟩
  · simpa only [sumLog,e.entry] using run
  · exact decide_eq_decide.mpr (wrap a.input)

end Quic.OnStreamFrame.RISCV64
